#!/usr/bin/env python3
"""
Horizon Scraper
Skenira oglase nekretnina sa Oglasi.me i Patuljak.me (zadnjih 48h),
filtrira posrednike i šalje email sa vlasnicima.

Instalacija : pip install requests beautifulsoup4 lxml
Pokretanje  : python horizon_scraper.py
"""

import re
import csv
import time
import json
import logging
import os
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from collections import defaultdict
from html import escape
from urllib.parse import urljoin

import requests
from bs4 import BeautifulSoup, NavigableString

# ──────────────────────────────────────────────────────────────
# KONFIGURACIJA
# ──────────────────────────────────────────────────────────────

# Ključ dolazi ISKLJUČIVO iz env varijable (GitHub Secrets) - nikad u kodu.
RESEND_API_KEY = os.environ.get("RESEND_API_KEY", "")
EMAIL_TO       = "officehorizon.nekretnine@gmail.com"
EMAIL_FROM     = os.environ.get("EMAIL_FROM", "onboarding@resend.dev")

# True samo za run u 10:30 UTC (GitHub Actions postavlja ovu varijablu)
# SEND_EMAIL: "true" = mejl iz svakog runa (ručno pokretanje, testovi),
# "false" = nikad, "prozor" = mejl samo u dnevnim prozorima (MAIL_PROZORI),
# a između prozora se vlasnici nakupljaju. Runovi su na svaki sat, pa bar
# jedan upadne u prozor i kad GitHub preskoči pojedine termine.
SEND_MODE   = os.environ.get("SEND_EMAIL", "true").lower()
SEND_EMAIL  = SEND_MODE in ("1", "true", "yes")
MAIL_PROZOR = SEND_MODE == "prozor"
# Mejl sa vlasnicima: ugašen (Okt 2026), vlasnici idu samo u panel. Mejl upozorenja
# (blokada sajta, pokvareni selektori) radi i dalje. LEAD_MAIL=true ga vraća.
LEAD_MAIL   = os.environ.get("LEAD_MAIL", "false").lower() in ("1", "true", "yes")
MAIL_PROZORI = ((7, 30), (15, 30))      # lokalno vrijeme (Podgorica)
TZ_LOKALNO   = ZoneInfo("Europe/Podgorica")

# ── Broker blacklista (učitava se iz brokers.json) ─────────────
_BROKERS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "brokers.json")
try:
    with open(_BROKERS_FILE, encoding="utf-8") as _f:
        _B = json.load(_f)
except FileNotFoundError:
    _B = {}

BROKER_KEYWORDS_STRONG = _B.get("keywords_strong", [
    "nekretnine", "real estate", "realty", "agencija", "agency",
    "property", "agent", "invest", "promet", "d.o.o", "montenegro",
    "proart", "prestige", "millennium", "bestate4me", "bestate",
    "globus", "dm nekretnine", "my place", "prizma s",
])
BROKER_KEYWORDS_WEAK   = _B.get("keywords_weak", ["did", "doo", "toka"])
BROKER_NAMES        = {n.lower() for n in _B.get("names", ["nemanja krstović"])}
BROKER_MIN_LISTINGS = _B.get("min_listings", 3)
PHONE_MIN_LISTINGS  = _B.get("phone_min_listings", 3)   # broj na 3+ oglasa = sumnjiv


def normalize_phone(raw: str) -> str | None:
    """Svodi crnogorski broj na oblik 3826XXXXXXX (samo cifre).
    Prihvata +382..., 382..., 06x..., 6x...; ostalo odbacuje."""
    digits = re.sub(r"\D", "", raw or "")
    if digits.startswith("382"):
        rest = digits[3:]
    elif digits.startswith("0"):
        rest = digits[1:]
    else:
        rest = digits
    # crnogorski mobilni/fiksni: 6-9 na početku, ukupno 8-9 cifara iza 382
    if not (7 <= len(rest) <= 9 and rest[:1] in "23456789"):
        return None
    return "382" + rest


def format_phone(p: str) -> str:
    """3826XXXXXXX -> +382 6X XXX XXX (za mejl)."""
    if p.startswith("382"):
        rest = p[3:]
        return f"+382 {rest[:2]} {rest[2:5]} {rest[5:]}".strip()
    return p


BROKER_PHONES = {np for p in _B.get("phones", []) if (np := normalize_phone(p))}

# Regex za brojeve u slobodnom tekstu opisa (067 123 456, +382 67 123-456...)
_PHONE_IN_TEXT = re.compile(r"(?:\+?\s*382|0)\s*6[0-9](?:[\s./-]?\d){5,7}")

# ── Opšte postavke ─────────────────────────────────────────────
FILTER_CITY      = "Podgorica"   # glavni grad (prodaja i izdavanje)
# Marko 30.12.2026: Podgorica prodaja i izdavanje; ovi gradovi samo prodaja
GRADOVI_PRODAJA  = ("Tivat", "Kotor", "Bar", "Budva", "Kolašin")
_DIAK = str.maketrans("čćšžđČĆŠŽĐ", "ccszdCCSZD")


def _bez_kvacica(t: str) -> str:
    return (t or "").translate(_DIAK).lower()


def grad_iz(tekst: str) -> str | None:
    """Koji od naših gradova je u tekstu (lokacija, adresa, url). None ako nijedan."""
    t = _bez_kvacica(tekst)
    if "podgoric" in t:
        return "Podgorica"
    for g in GRADOVI_PRODAJA:
        if re.search(r"(?<![a-z])" + _bez_kvacica(g) + r"(?![a-z])", t):
            return g
    return None


_NAJAM_RX = re.compile(r"(?i)izdaj|izdavanj|iznajm|kirij|zakup|najam|najm|\brent|mjese[cč]n|mese[cč]n|/\s*mj")


def je_najam(l: dict) -> bool:
    """Gruba procjena da li je oglas izdavanje: rijeci u linku i pocetku opisa, ili mala cijena."""
    if l.get("_namjena") in ("prodaja", "najam"):
        return l["_namjena"] == "najam"
    t = " ".join([str(l.get("oglas_link") or ""), str(l.get("naslov") or ""), str(l.get("_opis") or "")[:220], str(l.get("cijena") or "")])
    if _NAJAM_RX.search(t):
        return True
    m = re.sub(r"[^\d]", "", str(l.get("cijena") or "").split(",")[0])
    return bool(m) and 0 < int(m) < 2500


def grad_dozvoljen(lokacija: str) -> bool:
    return grad_iz(lokacija) is not None


def politika_ok(l: dict) -> bool:
    """Podgorica: sve. Ostali gradovi sa liste: samo prodaja."""
    g = grad_iz(" ".join([str(l.get("lokacija") or ""), str(l.get("oglas_link") or "")]))
    if not g:
        return False
    return g == "Podgorica" or not je_najam(l)
MAX_PAGES        = 15
REALITICA_PAGES  = 2
DELAY_LISTING  = 1.0
DELAY_PROFILE  = 1.0
MAX_OLD_IN_ROW = 5
RETRY_COUNT    = 3    # HTTP retry pokušaji po zahtjevu
RETRY_BACKOFF  = 2    # eksponencijalni backoff (sek)

# Upozorenje ako udio neparsiranih oglasa pređe prag (ili queue prazan)
SELECTOR_FAIL_RATIO = 0.20

# ──────────────────────────────────────────────────────────────
# CUTOFF DATUM  (zadnjih 48 sati)
# ──────────────────────────────────────────────────────────────

CUTOFF = datetime.now() - timedelta(hours=48)

# Osigurač za preskočene runove: GitHub zna danima ne izvršiti raspored
# (8.10.2026: 2 od 24 termina). Pregledan vlasnik koji nije poslat, a sa
# indexa je već ispao (stariji od 48 h), ide u prvi sljedeći mejl.
PENDING_MAX_HOURS = 72

# ──────────────────────────────────────────────────────────────
# LOGGING
# ──────────────────────────────────────────────────────────────

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s  %(levelname)-8s  %(message)s",
    handlers=[
        logging.StreamHandler(),
        logging.FileHandler("scraper.log", encoding="utf-8"),
    ],
)
log = logging.getLogger(__name__)
log.info("Cutoff datum : %s (zadnjih 48h)", CUTOFF.strftime("%d.%m.%Y %H:%M"))
log.info("SEND_EMAIL   : %s", SEND_MODE)

# ──────────────────────────────────────────────────────────────
# AUDIT LOG
# ──────────────────────────────────────────────────────────────

_AUDIT_FILE  = os.path.join(os.path.dirname(os.path.abspath(__file__)), "audit_log.csv")
_AUDIT_COLS  = ["datum_pokretanja", "izvor", "ime", "link", "status", "razlog"]
_RUN_START   = datetime.now().strftime("%Y-%m-%d %H:%M")

_AUDIT_LOCK = threading.Lock()


def _audit_log(izvor: str, ime: str, link: str, status: str, razlog: str = "") -> None:
    with _AUDIT_LOCK:
        write_header = not os.path.exists(_AUDIT_FILE)
        with open(_AUDIT_FILE, "a", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            if write_header:
                w.writerow(_AUDIT_COLS)
            w.writerow([_RUN_START, izvor, ime, link, status, razlog])

# ──────────────────────────────────────────────────────────────
# MEMORIJA POSLATIH OGLASA (sent.json)
# ──────────────────────────────────────────────────────────────

SENT_FILE     = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sent.json")
SENT_MAX_DAYS = 8   # mora biti > 7 (Realitica koristi since-day=p-7day), inače se stari oglasi ponovo šalju


def load_sent() -> dict[str, str]:
    """Čita {link: iso_timestamp poslatog mejla}; prazan dict ako fajl ne postoji ili je neispravan."""
    try:
        with open(SENT_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            return data
        log.warning("sent.json nije dict — krećem sa praznom memorijom.")
    except FileNotFoundError:
        pass
    except (json.JSONDecodeError, OSError) as e:
        log.warning("sent.json neispravan (%s) — krećem sa praznom memorijom.", e)
    return {}


def save_sent(sent: dict[str, str]) -> None:
    tmp = SENT_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(sent, f, ensure_ascii=False, indent=2)
    os.replace(tmp, SENT_FILE)
    log.info("Memorija poslatih sačuvana u sent.json (%d linkova).", len(sent))


def _parse_ts(ts: str) -> datetime | None:
    """ISO vrijeme iz sent.json kao UTC; stari zapisi bez zone su sa GitHub
    runnera, dakle UTC."""
    try:
        d = datetime.fromisoformat(ts)
    except (ValueError, TypeError):
        return None
    if d.tzinfo is None:
        d = d.replace(tzinfo=timezone.utc)
    return d.astimezone(timezone.utc)


def _prozor_granice(now_local: datetime) -> tuple[datetime, datetime]:
    """(početak tekućeg prozora, početak sljedećeg) u lokalnom vremenu.
    Prozor se otvara u zadato vrijeme i traje do sljedećeg prozora."""
    def _na(dan: datetime, h: int, m: int) -> datetime:
        return dan.replace(hour=h, minute=m, second=0, microsecond=0)
    danas  = [_na(now_local, h, m) for h, m in MAIL_PROZORI]
    prosli = [p for p in danas if p <= now_local]
    budu   = [p for p in danas if p > now_local]
    h, m = MAIL_PROZORI[-1]
    start = max(prosli) if prosli else _na(now_local - timedelta(days=1), h, m)
    h0, m0 = MAIL_PROZORI[0]
    kraj = min(budu) if budu else _na(now_local + timedelta(days=1), h0, m0)
    return start, kraj


def prozor_otvoren(sent: dict[str, str]) -> tuple[bool, str]:
    """True ako u tekućem prozoru još nije poslat mejl (zadnje slanje se
    čita iz sent.json, bez posebnog fajla). Inače vrijeme sljedećeg prozora."""
    now_local = datetime.now(TZ_LOKALNO)
    start, kraj = _prozor_granice(now_local)
    zadnji = max((d for d in map(_parse_ts, sent.values()) if d), default=None)
    if zadnji is None or zadnji < start.astimezone(timezone.utc):
        return True, ""
    return False, kraj.strftime("%d.%m. %H:%M")

# ──────────────────────────────────────────────────────────────
# KEŠ OBRAĐENIH OGLASA (seen.json)
# Svaki obrađeni URL se pamti sa statusom, pa se detalj stranica skida
# samo JEDNOM umjesto u sva 4 dnevna runa. Vlasnici i "provjeri" čuvaju
# i lead podatke, da bi ušli u mejl i iz keša (mejl šalje samo 1 run).
# ──────────────────────────────────────────────────────────────

SEEN_FILE     = os.path.join(os.path.dirname(os.path.abspath(__file__)), "seen.json")
SEEN_MAX_DAYS = 8   # isto kao SENT_MAX_DAYS: > 7 zbog Realitice

_SEEN_LOCK = threading.Lock()
SEEN: dict[str, dict] = {}


def load_seen() -> dict[str, dict]:
    try:
        with open(SEEN_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            return data
        log.warning("seen.json nije dict — krećem sa praznim kešom.")
    except FileNotFoundError:
        pass
    except (json.JSONDecodeError, OSError) as e:
        log.warning("seen.json neispravan (%s) — krećem sa praznim kešom.", e)
    return {}


def _save_seen_locked() -> int:
    """Snima keš na disk. Poziva se ISKLJUČIVO sa već držanim _SEEN_LOCK."""
    granica = datetime.now() - timedelta(days=SEEN_MAX_DAYS)

    def _fresh(entry: dict) -> bool:
        try:
            return datetime.fromisoformat(entry.get("ts", "")) >= granica
        except ValueError:
            return False

    pruned = {k: v for k, v in SEEN.items() if _fresh(v)}
    tmp = SEEN_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(pruned, f, ensure_ascii=False, indent=2)
    os.replace(tmp, SEEN_FILE)
    return len(pruned)


def save_seen() -> None:
    with _SEEN_LOCK:
        n = _save_seen_locked()
    log.info("Keš obrađenih sačuvan u seen.json (%d zapisa).", n)


def seen_get(url: str) -> dict | None:
    with _SEEN_LOCK:
        entry = SEEN.get(url)
    # lead keširan starijom verzijom koda (bez polja "telefoni") se tretira
    # kao nekeširan, da jednom bude skinut ponovo sa telefonom i opisom
    if entry and entry.get("lead") is not None and "telefoni" not in entry["lead"]:
        return None
    return entry


# ──────────────────────────────────────────────────────────────
# REGISTAR TELEFONA (phones.json)
# Broj viđen na PHONE_MIN_LISTINGS+ različitih oglasa (kroz sajtove i
# vrijeme) = vrlo vjerovatno posrednik. Lista se sama gradi svakim runom.
# ──────────────────────────────────────────────────────────────

PHONES_FILE     = os.path.join(os.path.dirname(os.path.abspath(__file__)), "phones.json")
PHONES_MAX_DAYS = 30

_PHONES_LOCK = threading.Lock()
PHONES: dict[str, dict] = {}   # {broj: {"urls": {url: iso_ts}, "imena": [..]}}


def load_phones() -> dict[str, dict]:
    try:
        with open(PHONES_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            return data
    except FileNotFoundError:
        pass
    except (json.JSONDecodeError, OSError) as e:
        log.warning("phones.json neispravan (%s) — krećem sa praznim registrom.", e)
    return {}


def save_phones() -> None:
    granica = (datetime.now() - timedelta(days=PHONES_MAX_DAYS)).isoformat()
    with _PHONES_LOCK:
        for entry in PHONES.values():
            entry["urls"] = {u: ts for u, ts in entry["urls"].items() if ts >= granica}
        pruned = {p: e for p, e in PHONES.items() if e["urls"]}
        tmp = PHONES_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(pruned, f, ensure_ascii=False, indent=2)
        os.replace(tmp, PHONES_FILE)
    log.info("Registar telefona sačuvan u phones.json (%d brojeva).", len(pruned))


def phones_record(url: str, ime: str, phones: list[str]) -> None:
    with _PHONES_LOCK:
        for p in phones:
            e = PHONES.setdefault(p, {"urls": {}, "imena": []})
            e["urls"][url] = datetime.now().isoformat()
            if ime and ime not in e["imena"]:
                e["imena"] = (e["imena"] + [ime])[-5:]


def phones_count(phone: str) -> int:
    with _PHONES_LOCK:
        e = PHONES.get(phone)
        return len(e["urls"]) if e else 0


_seen_dirty = 0


def seen_record(url: str, status: str, lead: dict | None = None) -> None:
    """Upis u keš; na svakih 50 novih zapisa snima na disk, da prekinut
    run (timeout, pad runnera) ne izgubi cio napredak."""
    global _seen_dirty
    with _SEEN_LOCK:
        SEEN[url] = {"ts": datetime.now().isoformat(), "status": status, "lead": lead}
        _seen_dirty += 1
        if _seen_dirty >= 50:
            _seen_dirty = 0
            _save_seen_locked()


def dopuni_iz_kesa(leads: list[dict], review: list[dict], sent: dict[str, str]) -> int:
    """Doda u mejl pregledane vlasnike/provjere iz keša koji nisu poslati i
    nisu već u listama (ispali sa indexa jer run dugo nije bio). Vraća broj."""
    u_mejlu = {l["oglas_link"] for l in leads + review}
    granica = (datetime.now() - timedelta(hours=PENDING_MAX_HOURS)).isoformat()
    dodato  = 0
    with _SEEN_LOCK:
        stavke = list(SEEN.items())
    for url, e in stavke:
        lead = e.get("lead")
        if (not lead or url in u_mejlu or url in sent
                or e.get("status") not in ("vlasnik", "provjeri")
                or e.get("ts", "") < granica):
            continue
        lead = dict(lead)
        for k in ("_count", "_uid", "_prodavnica", "_fresh"):
            lead.pop(k, None)
        if e["status"] == "provjeri":
            lead.setdefault("_razlog", "ranije označen za provjeru")
            review.append(lead)
        else:
            leads.append(lead)
        u_mejlu.add(url)
        dodato += 1
    return dodato


def seen_set_ai(url: str, ai: dict) -> None:
    """Dopiše AI presudu u keširani lead, da se isti oglas ne klasifikuje
    (i ne plaća) dvaput."""
    with _SEEN_LOCK:
        e = SEEN.get(url)
        if e and e.get("lead"):
            e["lead"]["_ai"] = ai


# requests.Session nije garantovano thread-safe, pa svaki thread (sajt)
# dobija svoju sesiju preko threading.local().
_TLS = threading.local()


def _session() -> requests.Session:
    s = getattr(_TLS, "session", None)
    if s is None:
        s = requests.Session()
        s.headers.update({
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/124.0.0.0 Safari/537.36"
            ),
            "Accept-Language": "bs,hr,sr;q=0.9,en;q=0.8",
        })
        _TLS.session = s
    return s

# ──────────────────────────────────────────────────────────────
# PARSIRANJE DATUMA
# ──────────────────────────────────────────────────────────────

_RELATIVE = [
    (re.compile(r"prije\s+(\d+)\s+sek"),   lambda n: timedelta(seconds=n)),
    (re.compile(r"prije\s+(\d+)\s+min"),   lambda n: timedelta(minutes=n)),
    (re.compile(r"prije\s+(\d+)\s+h\b"),   lambda n: timedelta(hours=n)),
    (re.compile(r"prije\s+(\d+)\s+dan"),   lambda n: timedelta(days=n)),
    (re.compile(r"prije\s+(\d+)\s+sedmic"), lambda n: timedelta(weeks=n)),
    (re.compile(r"prije\s+(\d+)\s+mjes"),  lambda n: timedelta(days=n * 30)),
    (re.compile(r"prije\s+(\d+)\s+godin"), lambda n: timedelta(days=n * 365)),
]
_ABSOLUTE = re.compile(r"(\d{1,2})\.(\d{1,2})\.(\d{2,4})")


def parse_date(text: str) -> datetime | None:
    text = text.lower().strip()
    now  = datetime.now()
    for pattern, delta_fn in _RELATIVE:
        m = pattern.search(text)
        if m:
            return now - delta_fn(int(m.group(1)))
    m = _ABSOLUTE.search(text)
    if m:
        d, mo, y = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if y < 100:
            y += 2000
        try:
            return datetime(y, mo, d)
        except ValueError:
            return None
    return None


def is_recent(text: str) -> bool | None:
    dt = parse_date(text)
    if dt is None:
        return None
    return dt >= CUTOFF

# ──────────────────────────────────────────────────────────────
# POMOĆNE FUNKCIJE
# ──────────────────────────────────────────────────────────────

def is_broker(name: str, listing_count: int, phones: list[str] | None = None) -> tuple[str, str]:
    name_l = name.lower().strip()
    phones = phones or []
    if name_l in BROKER_NAMES:
        return ("posrednik", "ime na listi")
    strong = next((kw for kw in BROKER_KEYWORDS_STRONG if kw in name_l), None)
    if strong:
        return ("posrednik", f"agencija: {strong}")
    hit = next((p for p in phones if p in BROKER_PHONES), None)
    if hit:
        return ("posrednik", f"telefon na listi ({format_phone(hit)})")
    # broj viđen na više oglasa kroz sajtove/vrijeme -> sumnjiv, ali ne
    # automatski posrednik (vlasnik legalno moze imati 2 oglasa)
    for p in phones:
        n = phones_count(p)
        if n >= PHONE_MIN_LISTINGS:
            return ("provjeri", f"telefon na {n} oglasa ({format_phone(p)})")
    weak = next((kw for kw in BROKER_KEYWORDS_WEAK if kw in name_l), None)
    if weak:
        return ("provjeri", f"možda agencija: {weak}")
    if listing_count >= BROKER_MIN_LISTINGS:
        return ("provjeri", f"{listing_count} oglasa")
    return ("vlasnik", "")


def clean_price(raw: str) -> str:
    return re.sub(r"\s+", " ", raw.replace("\xa0", " ")).strip()


def get(url: str) -> requests.Response | None:
    """HTTP GET sa automatskim retry (eksponencijalni backoff)."""
    for attempt in range(1, RETRY_COUNT + 1):
        try:
            r = _session().get(url, timeout=15)
            r.raise_for_status()
            return r
        except requests.RequestException as e:
            if attempt < RETRY_COUNT:
                wait = RETRY_BACKOFF ** attempt
                log.warning("  GET pokušaj %d/%d nije uspio: %s → %s (retry za %ds)",
                             attempt, RETRY_COUNT, url, e, wait)
                time.sleep(wait)
            else:
                log.warning("  GET nije uspio (%d/%d): %s → %s",
                             attempt, RETRY_COUNT, url, e)
                return None

# ──────────────────────────────────────────────────────────────
# AI ČITANJE OPISA
# Čita opis oglasa kao čovjek i presuđuje vlasnik/agencija/nesigurno.
# Dva provajdera: ANTHROPIC_API_KEY (Claude Haiku, plaćeni) ima prednost;
# inače GEMINI_API_KEY (Google, besplatni nivo); bez ijednog se preskače.
# ──────────────────────────────────────────────────────────────

AI_MODEL     = "claude-haiku-4-5"
GEMINI_DELAY = 6.5   # besplatni nivo: ~10 zahtjeva u minuti

# Google povremeno penzioniše modele (2.5-flash je počeo vraćati 404), pa se
# model bira DINAMIČKI iz liste dostupnih; ovo je redosljed želja + rezerva.
_GEMINI_PREFERRED = ("gemini-3-flash", "gemini-3-flash-preview",
                     "gemini-2.5-flash", "gemini-2.0-flash")
GEMINI_FALLBACK   = "gemini-3-flash-preview"
GEMINI_TIMEOUT    = 45   # preview modeli znaju "visiti": 15 od 28 padova (5-7.10)
                         # bio je istek od 60 s, 13 je bilo 503 Service Unavailable
_gemini_kandidati_cache: list[str] | None = None
_gemini_idx = 0          # tekući model u listi kandidata (raste kad model zaglavi)


def _gemini_kandidati(api_key: str) -> list[str]:
    """Pita Google koje modele ključ smije da koristi; vraća flash modele po
    redu želja, da se na 503/istek pređe na sljedeći bez pada AI kolone."""
    global _gemini_kandidati_cache
    if _gemini_kandidati_cache:
        return _gemini_kandidati_cache
    try:
        r = requests.get(
            "https://generativelanguage.googleapis.com/v1beta/models",
            headers={"x-goog-api-key": api_key},
            params={"pageSize": 500},
            timeout=30,
        )
        r.raise_for_status()
        dostupni = {
            m["name"].removeprefix("models/")
            for m in r.json().get("models", [])
            if "generateContent" in m.get("supportedGenerationMethods", [])
        }
        lista = [k for k in _GEMINI_PREFERRED if k in dostupni]
        # ostali "obični" flash modeli kao dodatna rezerva, najnoviji prvi
        ostali = sorted((d for d in dostupni
                         if "flash" in d and d not in lista and not any(x in d for x in
                            ("lite", "image", "tts", "live", "audio", "exp"))),
                        reverse=True)
        lista += ostali
        if not lista:
            lista = [GEMINI_FALLBACK]
        _gemini_kandidati_cache = lista
        log.info("Gemini model: %s (rezerve: %s)", lista[0], ", ".join(lista[1:4]) or "nema")
    except Exception as e:
        log.warning("Ne mogu izlistati Gemini modele (%s) — koristim %s.",
                    e, GEMINI_FALLBACK)
        _gemini_kandidati_cache = [GEMINI_FALLBACK]
    return _gemini_kandidati_cache

AI_SYSTEM = (
    "Pomažeš agenciji za nekretnine u Podgorici da razdvoji oglase privatnih "
    "vlasnika od oglasa agencija i posrednika. Na osnovu imena oglašivača i "
    "teksta oglasa procijeni ko oglašava.\n"
    "Znakovi agencije: šifra ili ID oglasa, 'u ponudi' / 'u našoj ponudi', "
    "pominjanje provizije, profesionalno formatiran tekst sa mnogo stavki, "
    "pominjanje više različitih nekretnina, poziv na kancelariju ili sajt, "
    "naziv firme umjesto ličnog imena.\n"
    "Znakovi vlasnika: 'bez posrednika', 'agencije isključene', 'prodajem "
    "svoj stan', lični ton, običan neformalan tekst.\n"
    "Ako nema dovoljno signala, presuda je 'nesigurno'. "
    "Razlog napiši u JEDNOJ kratkoj rečenici na crnogorskom."
)

_AI_SCHEMA = {
    "type": "object",
    "properties": {
        "presuda": {"type": "string", "enum": ["vlasnik", "agencija", "nesigurno"]},
        "razlog":  {"type": "string"},
    },
    "required": ["presuda", "razlog"],
    "additionalProperties": False,
}


def _ai_prompt(lead: dict) -> str:
    # brojevi telefona se maskiraju prije slanja AI provajderu (Gemini
    # besplatni nivo koristi poslati tekst za treniranje)
    opis = _PHONE_IN_TEXT.sub("[broj]", lead["_opis"])
    return f"Ime oglašivača: {lead['ime']}\nOpis oglasa:\n{opis}"


def _ai_anthropic(client, lead: dict) -> dict:
    resp = client.messages.create(
        model=AI_MODEL,
        max_tokens=200,
        system=AI_SYSTEM,
        messages=[{"role": "user", "content": _ai_prompt(lead)}],
        output_config={"format": {"type": "json_schema", "schema": _AI_SCHEMA}},
    )
    text = next(b.text for b in resp.content if b.type == "text")
    return json.loads(text)


_GEMINI_PRIVREMENE = (500, 502, 503, 504)   # preopterećenje, pomaže ponavljanje


def _ai_gemini(api_key: str, lead: dict) -> dict:
    global _gemini_idx
    kandidati = _gemini_kandidati(api_key)
    body = {
        "systemInstruction": {"parts": [{"text": AI_SYSTEM}]},
        "contents": [{"parts": [{"text": _ai_prompt(lead)}]}],
        "generationConfig": {
            "responseMimeType": "application/json",
            "responseSchema": {
                "type": "OBJECT",
                "properties": {
                    "presuda": {"type": "STRING",
                                "enum": ["vlasnik", "agencija", "nesigurno"]},
                    "razlog":  {"type": "STRING"},
                },
                "required": ["presuda", "razlog"],
            },
            # bez thinkingConfig: parametri "razmišljanja" se razlikuju po
            # generaciji modela; velikodušan limit pokriva i thinking tokene
            "maxOutputTokens": 2048,
        },
    }
    # ključ ide u header, NIKAD u URL (URL završava u logovima)
    headers = {"x-goog-api-key": api_key}
    greska: Exception | None = None
    for pokusaj in range(3):
        model = kandidati[min(_gemini_idx, len(kandidati) - 1)]
        url = (f"https://generativelanguage.googleapis.com/v1beta/models/"
               f"{model}:generateContent")
        try:
            r = requests.post(url, headers=headers, json=body, timeout=GEMINI_TIMEOUT)
            if r.status_code == 429:
                time.sleep(30)
                r = requests.post(url, headers=headers, json=body, timeout=GEMINI_TIMEOUT)
            if r.status_code in _GEMINI_PRIVREMENE:
                raise requests.HTTPError(f"{r.status_code} {r.reason}", response=r)
            r.raise_for_status()
            parts = r.json()["candidates"][0]["content"]["parts"]
            text  = "".join(p.get("text", "") for p in parts)
            return json.loads(text)
        except (requests.Timeout, requests.ConnectionError, requests.HTTPError) as e:
            kod = getattr(getattr(e, "response", None), "status_code", None)
            if kod is not None and kod not in _GEMINI_PRIVREMENE:
                raise          # 400/403/404/429: ponavljanje ne pomaže
            greska = e
            kratko = f"{kod}" if kod else "istek/veza"
            if pokusaj >= 1 and _gemini_idx < len(kandidati) - 1:
                # dva puta zaredom ne odgovara: do kraja runa rezervni model
                _gemini_idx += 1
                log.warning("Gemini %s ne odgovara (%s) — prelazim na %s.",
                            model, kratko, kandidati[_gemini_idx])
            else:
                log.info("Gemini %s: %s, ponavljam za 5 s.", model, kratko)
                time.sleep(5)
    assert greska is not None
    raise greska


OPIS_SYSTEM = """Ti si agent agencije za nekretnine Horizon Real Estate iz Podgorice. Od teksta oglasa vlasnika napiši opis za naš oglas.
Jezik: crnogorski, latinica, ijekavica. Ako je original na ćirilici, prebaci u latinicu.
Format (tačno ovim redom, prazan red između dijelova):
1. Naslov u jednom redu: struktura i vrsta, kvadratura, ulica ili naselje i orijentir ako postoji. Npr: Jednosoban stan 40m², ul. 4. jula, kod Tehnomaksa
2. Uvodna rečenica: "Na ponudi ..." za prodaju, "Izdaje se ..." za izdavanje, sa površinom, lokacijom i zgradom ako je navedena.
3. Jedan do tri kratka pasusa sa činjenicama iz oglasa: sprat i spratnost, lift, opremljenost, grijanje, terasa, ostava, parking, stanje, papiri, uslovi zakupa.
4. Red sa cijenom: "Cijena: 137.000 €" za prodaju ili "Cijena: 450 € mjesečno" za izdavanje. Ako cijene nema, izostavi taj red.
5. Zadnji red: Za više informacija i razgledanje kontaktirajte nas.
Pravila: samo činjenice koje stoje u oglasu, ništa ne izmišljaj i ne uljepšavaj. Bez telefona, imena, linkova, emotikona, uzvičnika i velikih slova. Bez crtica (—). Piši kratko i jasno. Vrati samo tekst opisa.

Primjer izlaza:
Jednosoban stan 40m², ul. 4. jula, kod Tehnomaksa

Na ponudi jednosoban stan površine 40m² u ulici 4. jula, u zgradi Zetagradnje.

Stan se nalazi na petom spratu zgrade od sedam spratova. Zgrada ima dva lifta.

Uz stan ide ostava od 4m² i zajednički parking pod rampom.

Cijena: 105.000 €

Za više informacija i razgledanje kontaktirajte nas."""


def ai_opis(lead: dict) -> str:
    """Naš opis oglasa (za copy-paste u panelu). Prazan string ako AI nije dostupan ili ne uspije."""
    src = (lead.get("_opis") or "").strip()
    if len(src) < 20:
        return ""
    user = (f"Lokacija: {lead.get('lokacija') or ''}\nCijena: {lead.get('cijena') or ''}\n"
            f"Link (samo za vrstu ponude): {lead.get('oglas_link') or ''}\n\nTekst oglasa:\n{src[:3000]}")
    try:
        if os.environ.get("ANTHROPIC_API_KEY"):
            import anthropic
            resp = anthropic.Anthropic().messages.create(model=AI_MODEL, max_tokens=700, system=OPIS_SYSTEM,
                                                          messages=[{"role": "user", "content": user}])
            return next(b.text for b in resp.content if b.type == "text").strip()
        key = os.environ.get("GEMINI_API_KEY", "")
        if not key:
            return ""
        model = _gemini_kandidati(key)[0]
        for pokusaj in range(4):
            r = requests.post(f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent",
                              headers={"x-goog-api-key": key}, timeout=GEMINI_TIMEOUT,
                              json={"systemInstruction": {"parts": [{"text": OPIS_SYSTEM}]},
                                    "contents": [{"parts": [{"text": user}]}], "generationConfig": {"maxOutputTokens": 2048}})
            if r.status_code not in (429, 503) or pokusaj == 3:
                break
            # besplatni nivo: previse zahtjeva u minuti, sacekaj pa ponovi (20, 40, 60 s)
            log.info("AI opis: Gemini %s, ponavljam za %d s.", r.status_code, 20 * (pokusaj + 1))
            time.sleep(20 * (pokusaj + 1))
        r.raise_for_status()
        return "".join(p.get("text", "") for p in r.json()["candidates"][0]["content"]["parts"]).strip()
    except Exception as e:
        log.warning("AI opis nije uspio za %s: %s", lead.get("oglas_link"), e)
        return ""


def ai_classify(leads: list[dict]) -> None:
    """Dopiše lead["_ai"] leadovima koji imaju opis, a još nemaju presudu.
    Svaka greška se samo loguje — mejl ide i bez AI kolone."""
    kandidati = [l for l in leads if l.get("_opis") and not l.get("_ai")]
    if not kandidati:
        return

    anth_key = os.environ.get("ANTHROPIC_API_KEY", "")
    gem_key  = os.environ.get("GEMINI_API_KEY", "")

    client = None
    if anth_key:
        try:
            import anthropic
            client = anthropic.Anthropic()
            provider = "Claude Haiku"
        except ImportError:
            log.warning("Paket 'anthropic' nije instaliran — probam Gemini.")
            anth_key = ""
    if not anth_key:
        if gem_key:
            provider = "Gemini (besplatni)"
        else:
            log.info("AI čitač preskočen: ni ANTHROPIC_API_KEY ni GEMINI_API_KEY nisu postavljeni.")
            return

    log.info("AI čitač (%s): %d oglasa za klasifikaciju.", provider, len(kandidati))
    uspjelo = 0
    uzastopno_429 = 0
    for i, lead in enumerate(kandidati):
        try:
            if anth_key:
                lead["_ai"] = _ai_anthropic(client, lead)
            else:
                if i:
                    time.sleep(GEMINI_DELAY)   # poštuj limit besplatnog nivoa
                lead["_ai"] = _ai_gemini(gem_key, lead)
            uspjelo += 1
            uzastopno_429 = 0
        except Exception as e:
            log.warning("AI klasifikacija nije uspjela za %s: %s", lead["oglas_link"], e)
            # dnevna kvota potrošena: ne troši vrijeme na preostale oglase,
            # neklasifikovani ostaju bez _ai pa ih sljedeći run pokupi
            if "429" in str(e):
                uzastopno_429 += 1
                if uzastopno_429 >= 3:
                    log.warning("AI čitač: 3x uzastopno 429 — kvota potrošena, prekidam za ovaj run.")
                    break
            else:
                uzastopno_429 = 0
    log.info("AI čitač: klasifikovano %d/%d oglasa.", uspjelo, len(kandidati))

# ──────────────────────────────────────────────────────────────
# SLANJE EMAILA (Resend API)
# ──────────────────────────────────────────────────────────────

def _resend_post(subject: str, html: str, text: str) -> bool:
    if not RESEND_API_KEY:
        log.error("RESEND_API_KEY nije postavljen - email se ne šalje.")
        return False
    resp = requests.post(
        "https://api.resend.com/emails",
        headers={
            "Authorization": f"Bearer {RESEND_API_KEY}",
            "Content-Type": "application/json",
        },
        json={
            "from":    EMAIL_FROM,
            "to":      [EMAIL_TO],
            "subject": subject,
            "html":    html,
            "text":    text,
        },
        timeout=30,
    )
    return resp.ok


def _tel_cell(lead: dict) -> str:
    return ", ".join(format_phone(p) for p in lead.get("telefoni") or [])


def _ai_cell(lead: dict) -> str:
    ai = lead.get("_ai") or {}
    if not ai.get("presuda"):
        return ""
    return f"{ai['presuda']}: {ai.get('razlog', '')}".rstrip(": ")


def send_email(leads: list[dict], review_leads: list[dict] = []) -> bool:
    """Vraća True samo ako je email stvarno poslan (Resend potvrdio uspjeh)."""
    if not (SEND_EMAIL or MAIL_PROZOR):
        log.info("SEND_EMAIL=false — email se preskače (artifact sačuvan).")
        return False

    datum = datetime.now().strftime("%d.%m.%Y")

    if not leads and not review_leads:
        log.info("Nema novih vlasnika — email se ne šalje.")
        return False

    rows = "\n".join(
        f"""        <tr>
          <td style="padding:8px;border:1px solid #ddd">{escape(lead['ime'])}</td>
          <td style="padding:8px;border:1px solid #ddd;white-space:nowrap">{escape(_tel_cell(lead))}</td>
          <td style="padding:8px;border:1px solid #ddd">{escape(lead['cijena'])}</td>
          <td style="padding:8px;border:1px solid #ddd">{escape(lead['lokacija'])}</td>
          <td style="padding:8px;border:1px solid #ddd">
            <a href="{escape(lead['oglas_link'])}">{escape(lead['oglas_link'])}</a>
          </td>
          <td style="padding:8px;border:1px solid #ddd">{escape(_ai_cell(lead))}</td>
        </tr>"""
        for lead in leads
    )

    review_block = ""
    if review_leads:
        review_rows = "\n".join(
            f"""        <tr>
          <td style="padding:8px;border:1px solid #ddd">{escape(lead['ime'])}</td>
          <td style="padding:8px;border:1px solid #ddd;white-space:nowrap">{escape(_tel_cell(lead))}</td>
          <td style="padding:8px;border:1px solid #ddd">{escape(lead['cijena'])}</td>
          <td style="padding:8px;border:1px solid #ddd">{escape(lead['lokacija'])}</td>
          <td style="padding:8px;border:1px solid #ddd">
            <a href="{escape(lead['oglas_link'])}">{escape(lead['oglas_link'])}</a>
          </td>
          <td style="padding:8px;border:1px solid #ddd">{escape(lead.get('_razlog',''))}</td>
          <td style="padding:8px;border:1px solid #ddd">{escape(_ai_cell(lead))}</td>
        </tr>"""
            for lead in review_leads
        )
        review_block = f"""
<h3 style="color:#b8860b;margin-top:32px">Za ručnu provjeru ({len(review_leads)})</h3>
<table style="border-collapse:collapse;width:100%;font-size:14px">
  <thead>
    <tr style="background:#fff3cd">
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Ime</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Telefon</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Cijena</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Lokacija</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Link oglasa</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Razlog</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">AI</th>
    </tr>
  </thead>
  <tbody>
{review_rows}
  </tbody>
</table>"""

    html = f"""<!DOCTYPE html>
<html lang="bs"><body style="font-family:Arial,sans-serif;color:#333">
<h2 style="color:#1a1a1a">Horizon Scraper — {datum}</h2>
<p>Pronađeno <strong>{len(leads)}</strong> vlasnik(a) u zadnjih 48 sati (od {CUTOFF.strftime('%d.%m.%Y %H:%M')}):</p>
<table style="border-collapse:collapse;width:100%;font-size:14px">
  <thead>
    <tr style="background:#f4f4f4">
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Ime vlasnika</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Telefon</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Cijena</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Lokacija</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">Link oglasa</th>
      <th style="padding:10px;border:1px solid #ddd;text-align:left">AI</th>
    </tr>
  </thead>
  <tbody>
{rows}
  </tbody>
</table>
{review_block}
<p style="color:#888;font-size:12px;margin-top:24px">
  Izvor: Oglasi.me + Patuljak.me + Pazar3.me + OglasiCG.me + Vijesti &nbsp;|&nbsp; Horizon Scraper
</p>
</body></html>"""

    text_lines = [f"Horizon Scraper — {datum}",
                  f"Vlasnici ({len(leads)}):", ""]
    for lead in leads:
        text_lines += [
            f"Ime:      {lead['ime']}",
            f"Telefon:  {_tel_cell(lead)}",
            f"Cijena:   {lead['cijena']}",
            f"Lokacija: {lead['lokacija']}",
            f"Oglas:    {lead['oglas_link']}",
            f"AI:       {_ai_cell(lead)}",
            "",
        ]
    if review_leads:
        text_lines += [f"--- Za ručnu provjeru ({len(review_leads)}) ---", ""]
        for lead in review_leads:
            text_lines += [
                f"Ime:      {lead['ime']}",
                f"Telefon:  {_tel_cell(lead)}",
                f"Cijena:   {lead['cijena']}",
                f"Lokacija: {lead['lokacija']}",
                f"Oglas:    {lead['oglas_link']}",
                f"Razlog:   {lead.get('_razlog','')}",
                f"AI:       {_ai_cell(lead)}",
                "",
            ]

    subject = f"Horizon Scraper — {len(leads)} vlasnik(a)"
    if review_leads:
        subject += f" + {len(review_leads)} provjera"
    subject += f" — {datum}"

    ok = _resend_post(subject=subject, html=html, text="\n".join(text_lines))
    if ok:
        log.info("✓  Email poslan na %s  (%d vlasnika, %d provjera).",
                 EMAIL_TO, len(leads), len(review_leads))
    else:
        log.error("✗  Greška pri slanju emaila.")
    return ok


UPOZORENJE_PAUZA_H = 24   # isto upozorenje najviše jednom dnevno (runovi su satni)
BLOKADA_STRPLJENJE_H = 72 # HTTP blokada se prijavljuje tek kad traje duže od ovoga:
                          # Pazar3 povremeno odbija GitHub 1-2 dana pa se sam vrati
                          # (15-16.10 ~30 h, 19-20.10), nema smisla uzbunjivati odmah


def _blokada_reset(sajt: str) -> None:
    """Sajt opet odgovara: zaboravi početak blokade."""
    with _SEEN_LOCK:
        if SEEN.pop(f"__blokada__{sajt}", None):
            log.info("ℹ  %s opet odgovara, blokada prošla.", sajt)
        SEEN.pop(f"__nula__{sajt}", None)


def send_warning_email(sajt: str, fail_count: int, total: int, detalj: str = "",
                       vrsta: str = "selektori") -> None:
    """vrsta: "selektori" (sajt odgovara, ali markup ne prepoznajemo) ili
    "http" (sajt ne odgovara / odbija GitHub; 15-16.10 Pazar3 je 30 h vraćao
    403 pa se vratio sam). Isto upozorenje ide najviše jednom u 24 h, inače
    ista uzbuna stigne iz svakog satnog runa (6x dnevno)."""
    if not (SEND_EMAIL or MAIL_PROZOR):
        log.info("Upozorenje za %s se ne šalje (SEND_EMAIL=false).", sajt)
        return
    if vrsta == "selektori" and total == 0:
        # sajt zna jednom vratiti praznu stranicu (12.12 Patuljak, vec sljedeci run 353 oglasa):
        # mejl tek kad se 0 oglasa ponovi u dva runa zaredom
        k_nula = f"__nula__{sajt}"
        with _SEEN_LOCK:
            prije = (SEEN.get(k_nula) or {}).get("ts")
        if not prije:
            seen_record(k_nula, "nula")
            log.warning("⚠  %s: 0 oglasa u ovom runu; mejl tek ako se ponovi i u sljedećem.", sajt)
            return
    od = ""
    if vrsta == "http":
        k_blok = f"__blokada__{sajt}"
        with _SEEN_LOCK:
            start = (SEEN.get(k_blok) or {}).get("ts")
        if not start:
            seen_record(k_blok, "blokada")
            start = datetime.now().isoformat()
        try:
            traje = datetime.now() - datetime.fromisoformat(start)
        except ValueError:
            traje = timedelta(0)
        if traje < timedelta(hours=BLOKADA_STRPLJENJE_H):
            log.warning("⚠  %s ne odgovara od %s (%.0f h); mejl tek poslije %d h bez odgovora.",
                        sajt, start[:16].replace("T", " "), traje.total_seconds() / 3600,
                        BLOKADA_STRPLJENJE_H)
            return
        od = start[:16].replace("T", " ")
    kljuc   = f"__upozorenje__{sajt}__{vrsta}"
    granica = (datetime.now() - timedelta(hours=UPOZORENJE_PAUZA_H)).isoformat()
    with _SEEN_LOCK:
        zadnje = (SEEN.get(kljuc) or {}).get("ts", "")
    if zadnje >= granica:
        log.warning("⚠  Upozorenje %s/%s već poslato u zadnja %d h, ne ponavljam.",
                    sajt, vrsta, UPOZORENJE_PAUZA_H)
        return
    datum = datetime.now().strftime("%d.%m.%Y %H:%M")
    detalj_html = (f"<p>Početak odgovora servera:</p><pre>{escape(detalj)}</pre>"
                   if detalj else "")
    if vrsta == "http":
        subject = f"⚠️ Horizon Scraper — {sajt} ne odgovara"
        poruka  = (f"{sajt} ne odgovara ili odbija zahtjeve sa GitHub servera "
                   f"(HTTP greška ili blokada) bez prekida od {od}, dakle duže od "
                   f"{BLOKADA_STRPLJENJE_H} h. Ostali sajtovi rade normalno. "
                   f"Kraće blokade prolaze same i ne prijavljuju se.")
    else:
        subject = f"⚠️ Horizon Scraper — selektori pokvareni na {sajt}"
        poruka  = (f"{fail_count} od {total} oglasa nije moglo biti parsirano jer "
                   f"selektori više ne pronalaze elemente na stranici. "
                   f"HTML struktura sajta je vjerovatno promijenjena, treba "
                   f"provjeriti skriptu.")
    body = (
        f"<h3>Upozorenje — {sajt}</h3>"
        f"<p>Datum: {datum}</p>"
        f"<p>{escape(poruka)}</p>"
        f"<p>Sljedeće isto upozorenje najranije za {UPOZORENJE_PAUZA_H} h.</p>"
        f"{detalj_html}"
    )
    text = (
        f"UPOZORENJE — {sajt}\n"
        f"Datum: {datum}\n"
        f"{poruka}\n"
        + (f"Početak odgovora servera:\n{detalj}\n" if detalj else "")
    )
    ok = _resend_post(subject=subject, html=body, text=text)
    if ok:
        seen_record(kljuc, "upozorenje")
        log.warning("⚠  Upozorenje email poslan: %s (%s, %d/%d).",
                    sajt, vrsta, fail_count, total)
    else:
        log.error("✗  Greška pri slanju upozorenja za %s.", sajt)


def load_panel_blacklist() -> None:
    """Brojevi telefona sa oglasa koje je Marko u panelu označio "Agencija / pogrešno" idu na crnu listu
    (samo za ovaj run; kad vrati status, broj sam izlazi). Imena se ne uzimaju: "Marko" bi blokirao pola grada."""
    sa = os.environ.get("FIREBASE_SA", "").strip()
    if not sa:
        return
    try:
        import firebase_admin
        from firebase_admin import credentials, firestore
        if not firebase_admin._apps:
            firebase_admin.initialize_app(credentials.Certificate(json.loads(sa)))
        db = firestore.client()
        novih = 0
        for d in db.collection("scraper_leads").where("status", "==", "posrednik").stream():
            for t in (d.to_dict() or {}).get("telefoni") or []:
                n = normalize_phone(str(t))
                if n and n not in BROKER_PHONES:
                    BROKER_PHONES.add(n)
                    novih += 1
        log.info("Crna lista iz panela: +%d brojeva (ukupno %d).", novih, len(BROKER_PHONES))
    except Exception as e:
        log.warning("Crna lista iz panela nije učitana: %s", e)


def push_panel(leads: list[dict], review: list[dict]) -> bool:
    """Upisuje vlasnike u Horizon panel (Firestore, kolekcija scraper_leads).
    Pored vlasnika iz ovog runa dopunjava i vlasnike iz keša (zadnjih 7 dana) koji
    još nisu potvrđeno upisani, pa nijedan ne propada. Postojeći dokument se ne
    dira (status koji je Marko postavio, npr. "odbacen", ostaje), samo lastSeen.
    Treba GitHub tajnu FIREBASE_SA. Vraća True ako su svi upisi prošli."""
    sa = os.environ.get("FIREBASE_SA", "").strip()
    if not sa:
        log.warning("Panel: FIREBASE_SA nije postavljena, upis preskočen.")
        return False
    try:
        import hashlib
        import firebase_admin
        from firebase_admin import credentials, firestore
        if not firebase_admin._apps:
            firebase_admin.initialize_app(credentials.Certificate(json.loads(sa)))
        db = firestore.client()
    except Exception as e:
        log.error("Panel: povezivanje nije uspjelo: %s", e)
        return False

    cand = [("vlasnik", l) for l in leads] + [("provjeri", l) for l in review]
    have = {l.get("oglas_link") for _, l in cand}
    granica = (datetime.now() - timedelta(days=7)).isoformat()
    with _SEEN_LOCK:
        stavke = list(SEEN.items())
    dopuna = 0
    for url, e in stavke:
        if ((e.get("p") and e.get("o")) or url in have or not e.get("lead")
                or e.get("status") not in ("vlasnik", "provjeri") or e.get("ts", "") < granica):
            continue
        cand.append((e["status"], e["lead"]))
        have.add(url)
        dopuna += 1

    novih, ok, n_run, opisa = 0, True, len(leads) + len(review), 0
    for i, (vrsta, l) in enumerate(cand):
        link = l.get("oglas_link") or ""
        if not link:
            continue
        if not politika_ok(l):
            log.info("  [preskačem] %s: van gradova ili izdavanje van Podgorice", link)
            continue
        try:
            ref = db.collection("scraper_leads").document(hashlib.sha1(link.encode()).hexdigest()[:20])
            snap = ref.get()
            if snap.exists:
                upd = {"lastSeen": firestore.SERVER_TIMESTAMP}
                o = (snap.to_dict() or {}).get("nasOpis") or ""
                if not o and opisa < 30:
                    o = ai_opis(l)
                    if o:
                        upd["nasOpis"] = o[:3000]
                        opisa += 1
                ref.update(upd)
            else:
                o = ai_opis(l)
                if o:
                    opisa += 1
                ref.set({
                    "ime": str(l.get("ime") or "")[:120],
                    "link": link,
                    "lokacija": str(l.get("lokacija") or "")[:160],
                    "grad": grad_iz(" ".join([str(l.get("lokacija") or ""), link])) or "",
                    "namjena": "izdavanje" if je_najam(l) else "prodaja",
                    "cijena": str(l.get("cijena") or "")[:60],
                    "izvor": str(l.get("izvor") or ""),
                    "telefoni": [str(t) for t in (l.get("telefoni") or [])][:4],
                    "opis": str(l.get("_opis") or "")[:900],
                    "nasOpis": o[:3000],
                    "vrsta": vrsta,
                    "status": "novo",
                    "createdAt": firestore.SERVER_TIMESTAMP,
                    "lastSeen": firestore.SERVER_TIMESTAMP,
                })
                novih += 1
            with _SEEN_LOCK:
                if link in SEEN:
                    SEEN[link]["p"] = 1
                    if o or len((l.get("_opis") or "").strip()) < 20:
                        SEEN[link]["o"] = 1
        except Exception as e:  # jedan los oglas ne rusi ostale
            if i < n_run:
                ok = False
            log.error("Panel: %s nije upisan: %s", link, e)
    log.info("Panel: upisano %d novih vlasnika (provjereno %d, iz keša %d, naših opisa %d).", novih, len(cand), dopuna, opisa)
    save_seen()
    return ok


def save_leads_json(leads: list[dict]) -> None:
    path = "leads_today.json"
    with open(path, "w", encoding="utf-8") as f:
        json.dump(leads, f, ensure_ascii=False, indent=2)
    log.info("Leads sačuvani u %s (%d stavki).", path, len(leads))

# ──────────────────────────────────────────────────────────────
# OGLASI.ME
# ──────────────────────────────────────────────────────────────

OGLASI_BASE = "https://www.oglasi.me"


def _oglasi_cards(soup: BeautifulSoup) -> list[tuple[str, str, str]]:
    seen: set[str] = set()
    out:  list[tuple[str, str, str]] = []

    for card in soup.find_all("div", class_=re.compile(r"\boglasi-item-tekst\b")):
        link = card.find("a", class_="oglasi-item-heading", href=True)
        if not link:
            continue
        url = urljoin(OGLASI_BASE, link["href"].split("?")[0])
        if url in seen:
            continue
        seen.add(url)

        vreme     = card.find("div", class_="oglasi-vreme")
        date_text = vreme.get_text(strip=True) if vreme else ""

        mesto_tag = card.find("div", class_="oglasi-mesto")
        grad      = mesto_tag.get_text(strip=True) if mesto_tag else ""

        out.append((url, date_text, grad))

    return out


def _oglasi_user_count(user_id: str) -> int:
    r = get(f"{OGLASI_BASE}/korisnik/{user_id}")
    if r is None:
        return 1
    text = BeautifulSoup(r.text, "lxml").get_text()
    m    = re.search(r"(\d+)\s*oglas", text, re.I)
    return int(m.group(1)) if m else 1


def _parse_oglasi_listing(url: str) -> dict | str | None:
    """
    Vraća:
      dict            — uspješno parsirani oglas
      "old"           — oglas je stariji od cutoff datuma
      None            — HTTP greška (stranica nedostupna)
      "selector_fail" — selektori više ne rade (HTML se promijenio)
    """
    r = get(url)
    if r is None:
        return None

    soup = BeautifulSoup(r.text, "lxml")

    # ── Datum objave — ciljani element div.oglasi-datum, ne cijeli tekst
    #    stranice (u opisu može stajati bilo koji datum i lažno oboriti oglas).
    #    Oglasi.me daje samo datum bez sata — poredimo po datumu.
    date_tag = soup.select_one("div.oglasi-datum p") or soup.select_one("div.oglasi-datum")
    if date_tag:
        date_m = _ABSOLUTE.search(date_tag.get_text(" ", strip=True))
        if date_m:
            listing_dt = parse_date(date_m.group(0))
            if listing_dt is not None and listing_dt.date() < CUTOFF.date():
                log.debug("  [star oglas] %s  datum: %s", url, date_m.group(0))
                return "old"

    # ── Ime oglašivača — probaj više selektora ──────────────────
    name_tag = (
        soup.select_one("p.sidebar-user-status-name") or
        soup.select_one("div.korisnik span") or
        soup.select_one("div.korisnik")
    )
    if not name_tag:
        log.debug("  [selector_fail/oglasi] %s", url)
        return "selector_fail"

    raw_name = name_tag.get_text(" ", strip=True)
    name     = re.sub(r"\s*\(.*?\)", "", raw_name).strip()
    uid_m    = re.search(r"\((\w+)\)", raw_name)
    user_id  = uid_m.group(1) if uid_m else None

    # ID korisnika stoji u posebnom elementu (npr. "(HE7477)"), ne u imenu
    if user_id is None:
        uname_tag = soup.select_one("p.sidebar-user-status-username")
        if uname_tag:
            um = re.search(r"\((\w+)\)", uname_tag.get_text("", strip=True))
            user_id = um.group(1) if um else None

    # ── Lokacija ────────────────────────────────────────────────
    loc_tag  = (
        soup.select_one("a.ad-breadcrumbs__link[href*='grad-']") or
        soup.select_one("a[href*='/grad-']")
    )
    lokacija = loc_tag.get_text(strip=True) if loc_tag else ""

    # ── Cijena ──────────────────────────────────────────────────
    price_tag = soup.select_one("div.cena p") or soup.select_one("div.cena")
    cijena    = clean_price(price_tag.get_text()) if price_tag else ""

    # ── Telefon(i) — stranica nosi ugrađeni JSON oglašivača:
    #    "phones":[{"phone":"38267015777","viber":true,...}]
    telefoni: list[str] = []
    pm = re.search(r'"phones"\s*:\s*\[(.*?)\]', r.text)
    if pm:
        for m in re.finditer(r'"phone"\s*:\s*"([^"]+)"', pm.group(1)):
            np_ = normalize_phone(m.group(1))
            if np_ and np_ not in telefoni:
                telefoni.append(np_)

    # ── Opis oglasa (za AI klasifikaciju + brojevi upisani u tekst) ──
    opis_tag = soup.select_one("div.oglasi-opis-text") or soup.select_one("div.oglasi-opis")
    opis = opis_tag.get_text(" ", strip=True)[:1500] if opis_tag else ""
    for m in _PHONE_IN_TEXT.finditer(opis):
        np_ = normalize_phone(m.group(0))
        if np_ and np_ not in telefoni:
            telefoni.append(np_)

    return {
        "ime":        name,
        "oglas_link": url,
        "lokacija":   lokacija,
        "cijena":     cijena,
        "izvor":      "Oglasi.me",
        "telefoni":   telefoni,
        "_opis":      opis,
        "_uid":       user_id,
    }


def run_oglasi() -> tuple[list[dict], list[dict]]:
    log.info("═" * 60)
    log.info("  OGLASI.ME  (od %s)", CUTOFF.strftime("%d.%m.%Y %H:%M"))
    log.info("═" * 60)

    queue:       list[str]      = []
    old_in_row:  int            = 0
    total_cards: int            = 0
    uid_count:   dict[str, int] = defaultdict(int)
    http_fail:   bool           = False

    for page in range(1, MAX_PAGES + 1):
        r = get(f"{OGLASI_BASE}/nekretnine/all/{page}")
        if r is None:
            http_fail = True
            break

        soup  = BeautifulSoup(r.text, "lxml")
        cards = _oglasi_cards(soup)
        if not cards:
            log.info("  str. %d: prazno, zaustavljam.", page)
            break
        total_cards += len(cards)

        page_new = 0
        for url, date_text, grad in cards:
            if not grad_dozvoljen(grad):
                continue

            recent = is_recent(date_text)
            if recent is False:
                old_in_row += 1
            else:
                old_in_row = 0
                queue.append(url)
                page_new += 1

        log.info("  str. %d: %d novih/%s od %d kartica",
                 page, page_new, FILTER_CITY or "svi gradovi", len(cards))

        if old_in_row >= MAX_OLD_IN_ROW:
            log.info("  %d uzastopnih starih oglasa, završavam paginaciju.", old_in_row)
            break

        time.sleep(DELAY_LISTING)

    log.info("URLs za obraditi: %d", len(queue))

    raw:            list[dict] = []
    selector_fails: int        = 0
    fetched:        int        = 0
    cache_hits:     int        = 0

    for i, url in enumerate(queue, 1):
        cached = seen_get(url)
        if cached is not None:
            # već obrađen u ranijem runu — bez skidanja i bez pauze
            cache_hits += 1
            if cached["status"] in ("vlasnik", "provjeri") and cached.get("lead"):
                lead = dict(cached["lead"])
                lead["_fresh"] = False
                uid = lead.get("_uid") or lead["ime"]
                uid_count[uid] += 1
                raw.append(lead)
            continue

        log.info("  [%4d/%d] %s", i, len(queue), url)
        result = _parse_oglasi_listing(url)
        fetched += 1
        if result == "selector_fail":
            selector_fails += 1
            # keširaj i neuspjeh: obrisani oglasi vraćaju 200 sa generičkom
            # stranicom i inače bi se skidali iznova svaki run
            seen_record(url, "neparsiran")
            _audit_log("Oglasi.me", "", url, "neparsiran", "selector_fail")
        elif result == "old":
            seen_record(url, "star")
            _audit_log("Oglasi.me", "", url, "star", "van cutoffa")
        elif result is None:
            _audit_log("Oglasi.me", "", url, "skip", "HTTP greška")
        else:
            result["_fresh"] = True
            uid = result["_uid"] or result["ime"]
            uid_count[uid] += 1
            raw.append(result)
        time.sleep(DELAY_LISTING)

    if cache_hits:
        log.info("  keš: %d/%d oglasa preskočeno (već obrađeni).", cache_hits, len(queue))

    # Upozorenje samo kad index NE DAJE NIJEDNU karticu (markup promijenjen).
    # Prazan queue je normalan kad prosto nema novih oglasa iz Podgorice.
    if total_cards > 0:
        _blokada_reset("Oglasi.me")
    if total_cards == 0 and http_fail:
        log.warning("⚠  Oglasi.me: index ne odgovara (HTTP greška/blokada).")
        send_warning_email("Oglasi.me", 0, 0, vrsta="http")
    elif total_cards == 0:
        log.warning("⚠  Oglasi.me: 0 kartica na indexu — stranica vjerovatno promijenjena!")
        send_warning_email("Oglasi.me", 0, 0)
    elif fetched and selector_fails / fetched > SELECTOR_FAIL_RATIO:
        log.warning("⚠  Oglasi.me: %d/%d oglasa nije moglo biti parsirano — selektori pokvareni!",
                    selector_fails, fetched)
        send_warning_email("Oglasi.me", selector_fails, fetched)
    elif selector_fails > 0:
        log.info("ℹ  Oglasi.me: %d/%d oglasa nije parsirano (ispod praga, bez mejla).",
                 selector_fails, fetched)

    for uid, cnt in list(uid_count.items()):
        if BROKER_MIN_LISTINGS - 1 <= cnt <= BROKER_MIN_LISTINGS + 1:
            if uid and re.match(r"^[A-Z]{2}\d+$", uid):
                uid_count[uid] = max(cnt, _oglasi_user_count(uid))
                time.sleep(DELAY_PROFILE)

    leads:        list[dict] = []
    review_leads: list[dict] = []
    for lead in raw:
        fresh = lead.pop("_fresh", False)
        uid   = lead.get("_uid") or lead["ime"]
        count = uid_count[uid]
        if fresh:
            phones_record(lead["oglas_link"], lead["ime"], lead.get("telefoni") or [])
        status, razlog = is_broker(lead["ime"], count, lead.get("telefoni"))

        # svježe skinut oglas ide u keš sa presudom; lead se čuva samo za
        # vlasnika/provjeru (posrednik se ubuduće preskače bez skidanja)
        if fresh:
            stored = dict(lead) if status in ("vlasnik", "provjeri") else None
            seen_record(lead["oglas_link"], status, stored)

        lead.pop("_uid", None)
        if status == "posrednik":
            log.info("  [posrednik] %-28s (%s)", lead["ime"], razlog)
            _audit_log("Oglasi.me", lead["ime"], lead["oglas_link"], "posrednik", razlog)
        elif status == "provjeri":
            lead["_razlog"] = razlog
            review_leads.append(lead)
            log.info("  [provjeri]  %-28s (%s)", lead["ime"], razlog)
            _audit_log("Oglasi.me", lead["ime"], lead["oglas_link"], "provjeri", razlog)
        else:
            leads.append(lead)
            _audit_log("Oglasi.me", lead["ime"], lead["oglas_link"], "poslat", "")

    log.info("Oglasi.me → %d vlasnika, %d za provjeru", len(leads), len(review_leads))
    return leads, review_leads

# ──────────────────────────────────────────────────────────────
# PATULJAK.ME
# ──────────────────────────────────────────────────────────────

PATULJAK_BASE = "https://www.patuljak.me"


def _patuljak_index_urls(page: int) -> list[str] | None:
    """None = HTTP greška (razlikuje se od prazne strane)."""
    r = get(f"{PATULJAK_BASE}/c/nekretnine/namjena-sve/strana-{page}")
    if r is None:
        return None
    soup = BeautifulSoup(r.text, "lxml")
    # dict.fromkeys: deduplikacija koja ČUVA redosljed sa stranice.
    # Regex traži bar jedno slovo/broj u slugu: index sadrži i mrtav link
    # "/oglas/--" koji bi inače trošio 3 HTTP pokušaja svakog runa.
    return list(dict.fromkeys(
        urljoin(PATULJAK_BASE, a["href"].split("?")[0])
        for a in soup.find_all("a", href=re.compile(r"^/oglas/[^\"]*[a-z0-9]", re.I))
    ))


def _patuljak_count_from_href(href: str) -> int:
    m = re.search(r"/profil/\d+/[^/]+/(\d+)/", href)
    return int(m.group(1)) if m else 1


def _parse_patuljak_listing(url: str) -> dict | str | None:
    """
    Vraća:
      dict            — uspješno parsirani oglas
      "old"           — oglas je stariji od CUTOFF
      "drugi_grad"    — oglas nije iz FILTER_CITY (keširati, ne skidati opet)
      None            — HTTP greška (pokušati opet u sljedećem runu)
      "selector_fail" — selektori više ne rade (HTML se promijenio)
    """
    r = get(url)
    if r is None:
        return None
    return _parse_patuljak_html(url, r.text)


def _parse_patuljak_html(url: str, html: str) -> dict | str:
    soup      = BeautifulSoup(html, "lxml")
    page_text = soup.get_text(" ")

    # ── Datum + sat (npr. "datum: 05.05.2026 20:31") ────────────
    dm = re.search(
        r"datum[:\s]+(\d{1,2}\.\d{1,2}\.\d{4})(?:\s+(\d{1,2}:\d{2}))?",
        page_text, re.I,
    )
    if dm:
        date_str = dm.group(1)
        time_str = dm.group(2)
        if time_str:
            try:
                listing_dt = datetime.strptime(f"{date_str} {time_str}", "%d.%m.%Y %H:%M")
            except ValueError:
                listing_dt = parse_date(date_str)
        else:
            listing_dt = parse_date(date_str)
        if listing_dt is not None and listing_dt < CUTOFF:
            log.debug("  [star oglas] %s  datum: %s", url, date_str)
            return "old"

    # ── Seller div — probaj više selektora ─────────────────────
    seller_div = (
        soup.select_one("div.product_full--opis---seller") or
        soup.select_one("div.product_full__broj_tel")
    )
    if not seller_div:
        log.debug("  [selector_fail/patuljak] %s", url)
        return "selector_fail"

    # ── Ime oglašivača ──────────────────────────────────────────
    name_tag = (
        seller_div.select_one("h6 a") or
        seller_div.select_one("h2[itemprop='name']")
    )
    name = name_tag.get_text(strip=True) if name_tag else "Nepoznat"

    profile_a     = seller_div.find("a", href=re.compile(r"/profil/"))
    listing_count = _patuljak_count_from_href(profile_a["href"]) if profile_a else 1

    # ── Lokacija ────────────────────────────────────────────────
    lokacija = ""
    for li in soup.select("ul.product_full__info li, ul[itemprop='additionalProperty'] li"):
        spans = li.find_all("span")
        if len(spans) == 2 and spans[0].get_text(strip=True).lower() == "grad":
            lokacija = spans[1].get_text(strip=True)
            break

    if not grad_dozvoljen(lokacija):
        log.debug("  [drugi grad] %s  →  %s", url, lokacija)
        return "drugi_grad"

    # ── Cijena ──────────────────────────────────────────────────
    price_tag = soup.select_one("div.product_full__cijena")
    if price_tag:
        raw_price = re.sub(r"(?i)cijena\s*:\s*", "", price_tag.get_text(strip=True))
        cijena    = clean_price(raw_price)
    else:
        cijena = ""

    # ── Opis ("Detaljan opis:") — SAMO taj blok, ne cijela stranica:
    #    u HTML-u postoji zakomentarisan stari popup sa tuđim brojem telefona
    #    koji bi regex preko cijele stranice pokupio za svaki oglas.
    opis = ""
    h2 = soup.find("h2", string=re.compile(r"Detaljan opis", re.I))
    if h2 is not None and h2.parent is not None:
        opis = h2.parent.get_text(" ", strip=True)
        opis = re.sub(r"^\s*Detaljan opis:\s*", "", opis)[:1500]

    # Telefon prodavca je iza logina; hvatamo samo brojeve koje oglašivač
    # sam napiše u tekstu opisa.
    telefoni: list[str] = []
    for m in _PHONE_IN_TEXT.finditer(opis):
        np_ = normalize_phone(m.group(0))
        if np_ and np_ not in telefoni:
            telefoni.append(np_)

    return {
        "ime":        name,
        "oglas_link": url,
        "lokacija":   lokacija,
        "cijena":     cijena,
        "izvor":      "Patuljak.me",
        "telefoni":   telefoni,
        "_opis":      opis,
        "_count":     listing_count,
    }


# Od 15.12.2026 Patuljak na stranicama sa oglasima traži provjeru browsera
# (JS), pa ih server ne može čitati. Marko ih šalje dugmetom iz svog browsera
# (admin panel, Vlasnici): oglasi stižu u Firestore kolekciju patuljak_inbox.

def _fs_db():
    sa = os.environ.get("FIREBASE_SA", "").strip()
    if not sa:
        return None
    try:
        import firebase_admin
        from firebase_admin import credentials, firestore
        if not firebase_admin._apps:
            firebase_admin.initialize_app(credentials.Certificate(json.loads(sa)))
        return firestore.client()
    except Exception as e:
        log.warning("Firestore nije dostupan: %s", e)
        return None


def patuljak_inbox() -> list[tuple[str, str, object]]:
    """(url, html, ref) za oglase koje je Marko poslao dugmetom; ključ za dugme pravi se sam."""
    db = _fs_db()
    if db is None:
        return []
    try:
        cfg = db.collection("scraper_cfg").document("patuljak")
        if not cfg.get().exists:
            import secrets
            cfg.set({"k": secrets.token_urlsafe(24)})
            log.info("Patuljak: napravljen ključ za dugme.")
        out = []
        for d in db.collection("patuljak_inbox").limit(200).stream():
            x = d.to_dict() or {}
            u, h = x.get("url") or "", x.get("html") or ""
            if u.startswith(PATULJAK_BASE + "/oglas/") and h:
                out.append((u, h, d.reference))
            else:
                d.reference.delete()
        return out
    except Exception as e:
        log.warning("Patuljak inbox nije učitan: %s", e)
        return []


def patuljak_objavi_vidjene() -> None:
    """Lista već obrađenih Patuljak oglasa, da dugme ne otvara iste oglase ponovo."""
    db = _fs_db()
    if db is None:
        return
    try:
        with _SEEN_LOCK:
            us = sorted(u for u in SEEN if u.startswith(PATULJAK_BASE + "/oglas/"))
        db.collection("scraper_pub").document("patuljak_seen").set({"u": us[-3000:]})
    except Exception as e:
        log.warning("Patuljak lista viđenih nije objavljena: %s", e)


def run_patuljak() -> tuple[list[dict], list[dict]]:
    log.info("═" * 60)
    log.info("  PATULJAK.ME  (od %s)", CUTOFF.strftime("%d.%m.%Y %H:%M"))
    log.info("═" * 60)

    queue:     list[str] = []
    u_queue:   set[str]  = set()
    http_fail: bool      = False

    for page in range(1, MAX_PAGES + 1):
        urls = _patuljak_index_urls(page)
        if urls is None:
            http_fail = True
            break
        if not urls:
            log.info("  str. %d: prazno, zaustavljam.", page)
            break
        novi = sum(1 for u in urls if seen_get(u) is None)
        log.info("  str. %d: %d oglasa u listi (%d novih)", page, len(urls), novi)
        # dedup KROZ strane: izdvojeni (plaćeni) oglasi stoje na svakoj strani
        # pa bi bez ovoga isti URL ušao u queue i po 15 puta
        for u in urls:
            if u not in u_queue:
                u_queue.add(u)
                queue.append(u)
        # stranica bez ijednog novog oglasa: sve dalje je sigurno već viđeno
        if novi == 0:
            log.info("  str. %d: sve već obrađeno, prekidam paginaciju.", page)
            break
        time.sleep(DELAY_LISTING)

    inbox = patuljak_inbox()
    inbox_html: dict[str, str] = {}
    for u, h, ref in inbox:
        inbox_html[u] = h
        if u not in u_queue:
            u_queue.add(u)
            queue.append(u)
    if inbox:
        log.info("  dugme: %d oglasa iz browsera", len(inbox))

    log.info("URLs za obraditi: %d", len(queue))

    leads:          list[dict] = []
    review_leads:   list[dict] = []
    selector_fails: int        = 0
    fetched:        int        = 0
    cache_hits:     int        = 0

    def _klasifikuj(lead: dict, count: int, fresh: bool) -> None:
        if fresh:
            phones_record(lead["oglas_link"], lead["ime"], lead.get("telefoni") or [])
        status, razlog = is_broker(lead["ime"], count, lead.get("telefoni"))
        if fresh:
            stored = None
            if status in ("vlasnik", "provjeri"):
                stored = dict(lead)
                stored["_count"] = count
            seen_record(lead["oglas_link"], status, stored)
        if status == "posrednik":
            log.info("  [posrednik] %-28s (%s)", lead["ime"], razlog)
            _audit_log("Patuljak.me", lead["ime"], lead["oglas_link"], "posrednik", razlog)
        elif status == "provjeri":
            lead["_razlog"] = razlog
            review_leads.append(lead)
            log.info("  [provjeri]  %-28s (%s)", lead["ime"], razlog)
            _audit_log("Patuljak.me", lead["ime"], lead["oglas_link"], "provjeri", razlog)
        else:
            leads.append(lead)
            _audit_log("Patuljak.me", lead["ime"], lead["oglas_link"], "poslat", "")

    for i, url in enumerate(queue, 1):
        cached = seen_get(url)
        if cached is not None:
            # već obrađen — bez skidanja i bez pauze
            cache_hits += 1
            if cached["status"] in ("vlasnik", "provjeri") and cached.get("lead"):
                lead = dict(cached["lead"])
                _klasifikuj(lead, lead.pop("_count", 1), fresh=False)
            continue

        log.info("  [%4d/%d] %s", i, len(queue), url)
        if url in inbox_html:
            result = _parse_patuljak_html(url, inbox_html[url])
        else:
            result = _parse_patuljak_listing(url)
        fetched += 1

        if result == "old":
            seen_record(url, "star")
            _audit_log("Patuljak.me", "", url, "star", "van cutoffa")
        elif result == "selector_fail":
            selector_fails += 1
            # keširaj i neuspjeh (obrisani oglasi: 200 + generička stranica)
            seen_record(url, "neparsiran")
            _audit_log("Patuljak.me", "", url, "neparsiran", "selector_fail")
        elif result == "drugi_grad":
            seen_record(url, "drugi_grad")
            _audit_log("Patuljak.me", "", url, "skip", "drugi grad")
        elif result is None:
            _audit_log("Patuljak.me", "", url, "skip", "HTTP greška")
        else:
            count = result.pop("_count", 1)
            _klasifikuj(result, count, fresh=True)

        # NEMA prekida na "N uzastopnih starih": na vrhu indexa stoje stari
        # IZDVOJENI (plaćeni) oglasi pa bi prekid preskočio svježe ispod njih.
        # Keš garantuje da se svaki oglas ionako skida samo jednom.
        if url not in inbox_html:
            time.sleep(DELAY_LISTING)

    for u, h, ref in inbox:
        try:
            ref.delete()
        except Exception:
            pass
    patuljak_objavi_vidjene()

    if cache_hits:
        log.info("  keš: %d/%d oglasa preskočeno (već obrađeni).", cache_hits, len(queue))

    if queue:
        _blokada_reset("Patuljak.me")
    if len(queue) == 0 and http_fail:
        # poznato: provjera browsera od 15.12.2026; oglasi stižu dugmetom, bez mejla
        log.info("Patuljak.me: index traži provjeru browsera, čekam oglase sa dugmeta.")
    elif len(queue) == 0:
        log.warning("⚠  Patuljak.me: 0 oglasa pronađeno — stranica vjerovatno promijenjena!")
        send_warning_email("Patuljak.me", 0, 0)
    elif fetched and selector_fails / fetched > SELECTOR_FAIL_RATIO:
        log.warning("⚠  Patuljak.me: %d/%d oglasa nije moglo biti parsirano — selektori pokvareni!",
                    selector_fails, fetched)
        send_warning_email("Patuljak.me", selector_fails, fetched)
    elif selector_fails > 0:
        log.info("ℹ  Patuljak.me: %d/%d oglasa nije parsirano (ispod praga, bez mejla).",
                 selector_fails, fetched)

    log.info("Patuljak.me → %d vlasnika, %d za provjeru", len(leads), len(review_leads))
    return leads, review_leads

# ──────────────────────────────────────────────────────────────
# PAZAR3.ME
# Index ima filter Private=True (fizička lica), datum i oznaku
# "Prodavnica" na kartici; detalj nosi Tip oglasa / Oglašivač / telefon.
# Marko: samo mjesečna renta i prodaja, bez "stan na dan".
# ──────────────────────────────────────────────────────────────

PAZAR3_BASE        = "https://www.pazar3.me"
PAZAR3_KATEGORIJE  = ("stanovi", "kuce-vile", "placevi-njive-farme")
PAZAR3_GRADOVI     = ("podgorica", "tivat", "kotor", "bar", "budva", "kolasin")
PAZAR3_TIPOVI_OK   = ("iznajmljuje se", "prodaje se")

_P3_MJESECI = {"jan": 1, "feb": 2, "mar": 3, "mart": 3, "apr": 4, "maj": 5,
               "jun": 6, "jul": 7, "avg": 8, "aug": 8, "sep": 9, "sept": 9,
               "okt": 10, "nov": 11, "dec": 12}
# u naslovu: sve što miriše na turistički/dnevni najam
_P3_NA_DAN_NASLOV = re.compile(r"(?i)na\s+dan\b|dnevn|po\s+danu|no[cć]enj|kratkoro[cč]n|turist")
# u opisu: samo jasni signali (opis dugoročnog najma zna pomenuti turiste)
_P3_NA_DAN_OPIS   = re.compile(r"(?i)\bna\s+dan\b|po\s+danu|no[cć]enj|dnevni\s+najam|dnevno\s+izdavanje")


def _p3_parse_date(text: str) -> datetime | None:
    """Index: 'Danas 10:05', 'Juče 15:01', '04 okt 18:13'. Detalj: 'okt 04 2026'."""
    t = text.strip().lower()
    now = datetime.now()
    if t.startswith("danas"):
        return now.replace(hour=0, minute=0, second=0, microsecond=0)
    if t.startswith("ju"):
        return (now - timedelta(days=1)).replace(hour=0, minute=0, second=0, microsecond=0)
    m = re.match(r"(\d{1,2})\s+([a-zčć]+)\s+(\d{1,2}):(\d{2})", t)
    if m:
        d, mon = int(m.group(1)), _P3_MJESECI.get(m.group(2))
        if mon:
            # bez godine na indexu: mjesec/dan u budućnosti = prošla godina
            y = now.year if (mon, d) <= (now.month, now.day) else now.year - 1
            try:
                return datetime(y, mon, d, int(m.group(3)), int(m.group(4)))
            except ValueError:
                return None
    m = re.match(r"([a-zčć]+)\s+(\d{1,2})\s+(\d{4})", t)
    if m:
        mon = _P3_MJESECI.get(m.group(1))
        if mon:
            try:
                return datetime(int(m.group(3)), mon, int(m.group(2)))
            except ValueError:
                return None
    return None


def _p3_index_cards(kategorija: str, page: int, grad: str = "podgorica") -> list[tuple[str, str, str, bool]] | None:
    """Vraća [(link, naslov, datum_tekst, prodavnica)] ili None na HTTP grešku."""
    url = (f"{PAZAR3_BASE}/oglasi/nekretnine/{kategorija}/{grad}"
           f"?Private=True&Page={page}")
    r = get(url)
    if r is None:
        return None
    soup = BeautifulSoup(r.text, "lxml")
    out: list[tuple[str, str, str, bool]] = []
    for card in soup.select("div.row-listing[data-product-id]"):
        a = card.select_one("a.Link_vis[href]")
        if not a:
            continue
        link   = urljoin(PAZAR3_BASE, a["href"].split("?")[0])
        naslov = (a.get("title") or a.get_text(" ", strip=True)).strip()
        dt_tag = card.select_one("span.pull-right.ci-text-right")
        datum  = dt_tag.get_text(" ", strip=True) if dt_tag else ""
        store  = card.select_one("span.label.isstore") is not None
        out.append((link, naslov, datum, store))
    return out


def _parse_pazar3_listing(url: str) -> dict | str | None:
    """
    Vraća:
      dict            — uspješno parsirani oglas (polje _prodavnica ako nije fizičko lice)
      "old"           — stariji od CUTOFF
      "drugi_grad"    — lokacija nije FILTER_CITY
      "drugi_tip"     — nije prodaja ni mjesečni najam (kupujem, traži se, zamjena)
      "na_dan"        — dnevni/turistički najam
      None            — HTTP greška
      "selector_fail" — selektori ne rade
    """
    r = get(url)
    if r is None:
        return None
    soup = BeautifulSoup(r.text, "lxml")

    h1 = soup.find("h1")
    naslov = h1.get_text(" ", strip=True) if h1 else ""

    tags: dict[str, str] = {}
    for a in soup.select("a.tag-item"):
        sp, bd = a.find("span"), a.find("bdi")
        if sp and bd:
            tags[sp.get_text(strip=True).rstrip(":").lower()] = bd.get_text(" ", strip=True)

    d_tag = soup.select_one(".ad-publish-info-area .published-date")
    if not naslov or (not tags and not d_tag):
        log.debug("  [selector_fail/pazar3] %s", url)
        return "selector_fail"

    if d_tag:
        listing_dt = _p3_parse_date(d_tag.get_text(" ", strip=True))
        if listing_dt is not None and listing_dt.date() < CUTOFF.date():
            return "old"

    tip = tags.get("tip oglasa", "").lower()
    if tip and tip not in PAZAR3_TIPOVI_OK:
        return "drugi_tip"

    lokacija = tags.get("lokacija", "")
    if not grad_dozvoljen(lokacija):
        return "drugi_grad"

    opis_tag = soup.select_one("div.description-area")
    opis = opis_tag.get_text(" ", strip=True) if opis_tag else ""
    if not opis:
        meta = soup.find("meta", attrs={"name": "description"})
        opis = meta["content"] if meta and meta.get("content") else ""
    opis = opis[:1500]

    if _P3_NA_DAN_NASLOV.search(naslov) or _P3_NA_DAN_OPIS.search(opis):
        return "na_dan"

    oglasivac = tags.get("oglašivač", "") or tags.get("oglasivac", "")
    name_tag  = soup.select_one("div.user-name")
    name      = name_tag.get_text(" ", strip=True) if name_tag else (oglasivac or "Nepoznat")

    # cijena: .ad-price se puni JS-om (prazan u HTML-u), pa čitamo JSON-LD
    # Offer blok ONOG oglasa čiji url nosi ovaj id (stranica ima i slične oglase)
    price_tag = soup.select_one(".ad-price")
    cijena    = clean_price(price_tag.get_text(" ", strip=True)) if price_tag else ""
    if not cijena:
        pid = url.rstrip("/").rsplit("/", 1)[-1]
        for sc in soup.find_all("script", type="application/ld+json"):
            try:
                data = json.loads(sc.string or "")
            except (json.JSONDecodeError, TypeError):
                continue
            stack = [data]
            while stack and not cijena:
                node = stack.pop()
                if isinstance(node, dict):
                    if str(node.get("url", "")).endswith("/" + pid) and isinstance(node.get("offers"), dict):
                        try:
                            iznos = float(node["offers"].get("price", 0))
                        except (TypeError, ValueError):
                            iznos = 0
                        if iznos > 1:
                            cijena = f"{int(iznos)} €"
                    stack.extend(node.values())
                elif isinstance(node, list):
                    stack.extend(node)
            if cijena:
                break

    # telefon je javan na stranici (samo oglašivačev, sajt nema svoje brojeve u tijelu)
    telefoni: list[str] = []
    info = soup.select_one("div.info-area")
    for izvor_txt in ((info.get_text(" ", strip=True) if info else ""), opis, soup.get_text(" ")):
        for m in _PHONE_IN_TEXT.finditer(izvor_txt):
            np_ = normalize_phone(m.group(0))
            if np_ and np_ not in telefoni:
                telefoni.append(np_)
        if telefoni:
            break

    return {
        "ime":         name,
        "oglas_link":  url,
        "lokacija":    lokacija,
        "cijena":      cijena,
        "_namjena":    "najam" if "iznajm" in tip else ("prodaja" if "prodaje" in tip else ""),
        "izvor":       "Pazar3.me",
        "telefoni":    telefoni,
        "_opis":       opis,
        "_prodavnica": bool(oglasivac) and "fizi" not in oglasivac.lower(),
    }


def run_pazar3() -> tuple[list[dict], list[dict]]:
    log.info("═" * 60)
    log.info("  PAZAR3.ME  (od %s)", CUTOFF.strftime("%d.%m.%Y %H:%M"))
    log.info("═" * 60)

    queue:       list[str] = []
    u_queue:     set[str]  = set()
    total_cards: int       = 0
    http_fail:   bool      = False

    for grad, kat in [(g, k) for g in PAZAR3_GRADOVI for k in PAZAR3_KATEGORIJE]:
        old_in_row = 0
        for page in range(1, MAX_PAGES + 1):
            cards = _p3_index_cards(kat, page, grad)
            if cards is None:
                http_fail = True
                break
            if not cards:
                log.info("  %s str. %d: prazno, zaustavljam.", kat, page)
                break
            total_cards += len(cards)
            page_new = 0
            for link, naslov, datum, store in cards:
                if store:
                    continue                     # agencijski/promo nalozi, i na Private=True
                if link in u_queue:
                    continue
                if _P3_NA_DAN_NASLOV.search(naslov):
                    _audit_log("Pazar3.me", "", link, "skip", "na dan (naslov)")
                    continue
                dt = _p3_parse_date(datum)
                if dt is not None and dt < CUTOFF:
                    old_in_row += 1
                    continue
                old_in_row = 0
                u_queue.add(link)
                queue.append(link)
                page_new += 1
            log.info("  %s/%s str. %d: %d novih od %d kartica", grad, kat, page, page_new, len(cards))
            # lista je po datumu opadajuća (poslije promo kartica na vrhu)
            if old_in_row >= MAX_OLD_IN_ROW:
                break
            time.sleep(DELAY_LISTING)

    log.info("URLs za obraditi: %d", len(queue))

    leads:          list[dict] = []
    review_leads:   list[dict] = []
    selector_fails: int        = 0
    fetched:        int        = 0
    cache_hits:     int        = 0

    def _klasifikuj(lead: dict, fresh: bool) -> None:
        if fresh:
            phones_record(lead["oglas_link"], lead["ime"], lead.get("telefoni") or [])
        if lead.pop("_prodavnica", False):
            status, razlog = "posrednik", "prodavnica/agencijski nalog"
        else:
            status, razlog = is_broker(lead["ime"], 1, lead.get("telefoni"))
        if fresh:
            stored = dict(lead) if status in ("vlasnik", "provjeri") else None
            seen_record(lead["oglas_link"], status, stored)
        if status == "posrednik":
            log.info("  [posrednik] %-28s (%s)", lead["ime"], razlog)
            _audit_log("Pazar3.me", lead["ime"], lead["oglas_link"], "posrednik", razlog)
        elif status == "provjeri":
            lead["_razlog"] = razlog
            review_leads.append(lead)
            log.info("  [provjeri]  %-28s (%s)", lead["ime"], razlog)
            _audit_log("Pazar3.me", lead["ime"], lead["oglas_link"], "provjeri", razlog)
        else:
            leads.append(lead)
            _audit_log("Pazar3.me", lead["ime"], lead["oglas_link"], "poslat", "")

    for i, url in enumerate(queue, 1):
        cached = seen_get(url)
        if cached is not None:
            cache_hits += 1
            if cached["status"] in ("vlasnik", "provjeri") and cached.get("lead"):
                _klasifikuj(dict(cached["lead"]), fresh=False)
            continue

        log.info("  [%4d/%d] %s", i, len(queue), url)
        result = _parse_pazar3_listing(url)
        fetched += 1

        if result == "old":
            seen_record(url, "star")
            _audit_log("Pazar3.me", "", url, "star", "van cutoffa")
        elif result == "selector_fail":
            selector_fails += 1
            seen_record(url, "neparsiran")
            _audit_log("Pazar3.me", "", url, "neparsiran", "selector_fail")
        elif result in ("drugi_grad", "drugi_tip", "na_dan"):
            seen_record(url, result)
            _audit_log("Pazar3.me", "", url, "skip", result.replace("_", " "))
        elif result is None:
            _audit_log("Pazar3.me", "", url, "skip", "HTTP greška")
        else:
            _klasifikuj(result, fresh=True)
        time.sleep(DELAY_LISTING)

    if cache_hits:
        log.info("  keš: %d/%d oglasa preskočeno (već obrađeni).", cache_hits, len(queue))

    if total_cards > 0:
        _blokada_reset("Pazar3.me")
    if total_cards == 0 and http_fail:
        log.warning("⚠  Pazar3.me: index ne odgovara (HTTP greška/blokada).")
        send_warning_email("Pazar3.me", 0, 0, vrsta="http")
    elif total_cards == 0:
        log.warning("⚠  Pazar3.me: 0 kartica na indexu — stranica vjerovatno promijenjena!")
        send_warning_email("Pazar3.me", 0, 0)
    elif fetched and selector_fails / fetched > SELECTOR_FAIL_RATIO:
        log.warning("⚠  Pazar3.me: %d/%d oglasa nije moglo biti parsirano — selektori pokvareni!",
                    selector_fails, fetched)
        send_warning_email("Pazar3.me", selector_fails, fetched)
    elif selector_fails > 0:
        log.info("ℹ  Pazar3.me: %d/%d oglasa nije parsirano (ispod praga, bez mejla).",
                 selector_fails, fetched)

    log.info("Pazar3.me → %d vlasnika, %d za provjeru", len(leads), len(review_leads))
    return leads, review_leads

# ──────────────────────────────────────────────────────────────
# OGLASICG.ME
# ──────────────────────────────────────────────────────────────
OGLASICG_BASE       = "https://www.oglasicg.me"
OGLASICG_KATEGORIJE = ("nekretnine-kupovina-i-prodaja-30", "nekretnine-iznajmljivanje-29")
_OCG_TIP_LOS        = re.compile(r"(?i)kupujem|kupovina|tra[zž]im|potra[zž]|zamjen|zamen")


def _ocg_index_cards(kat: str, page: int) -> list[tuple[str, str, str, str]] | None:
    """Vraća [(link, naslov, grad, datum)] ili None na HTTP grešku."""
    url = f"{OGLASICG_BASE}/{kat}/" + (f"{page}/" if page > 1 else "")
    r = get(url)
    if r is None:
        return None
    soup = BeautifulSoup(r.text, "lxml")
    out: list[tuple[str, str, str, str]] = []
    for card in soup.select("div.ad-card"):
        a = card.select_one("a[href$='.html']")
        if not a:
            continue
        link   = urljoin(OGLASICG_BASE, a["href"].split("?")[0])
        t      = card.select_one(".ad-title")
        naslov = (t.get_text(" ", strip=True) if t else a.get("title", "")).strip()
        tag    = card.select_one(".ad-cat-tag")
        grad   = tag.get_text(" ", strip=True).split("·")[-1].strip() if tag else ""
        d      = card.select_one(".ad-footer-left")
        out.append((link, naslov, grad, d.get_text(" ", strip=True) if d else ""))
    return out


def _parse_oglasicg_listing(url: str) -> dict | str | None:
    r = get(url)
    if r is None:
        return None
    soup = BeautifulSoup(r.text, "lxml")
    h1 = soup.find("h1")
    naslov = h1.get_text(" ", strip=True) if h1 else ""
    det: dict[str, str] = {}
    for it in soup.select(".details-grid .detail-item"):
        lb, vl = it.select_one(".detail-label"), it.select_one(".detail-value")
        if lb and vl:
            det[lb.get_text(strip=True).lower()] = vl.get_text(" ", strip=True)
    if not naslov or not det:
        log.debug("  [selector_fail/oglasicg] %s", url)
        return "selector_fail"

    m = re.search(r"Objavljeno:\s*(\d{1,2}\.\d{1,2}\.\d{4})", soup.get_text(" "))
    if m:
        dt = parse_date(m.group(1))
        if dt is not None and dt.date() < CUTOFF.date():
            return "old"

    lokacija = det.get("lokacija", "")
    if not grad_dozvoljen(lokacija):
        return "drugi_grad"
    if _OCG_TIP_LOS.search(naslov) or _OCG_TIP_LOS.search(det.get("tip oglasa", "")):
        return "drugi_tip"

    opis_tag = soup.select_one("#adDesc, .ad-description")
    opis = (opis_tag.get_text(" ", strip=True) if opis_tag else "")[:1500]
    if _P3_NA_DAN_NASLOV.search(naslov) or _P3_NA_DAN_OPIS.search(opis):
        return "na_dan"

    s = soup.select_one(".seller-name a")
    name = s.get_text(" ", strip=True) if s else "Nepoznat"
    p = soup.select_one(".ad-price-main")
    cijena = clean_price(p.get_text(" ", strip=True)) if p else ""

    telefoni: list[str] = []
    for el in soup.select(".phone-number[data-tel]"):
        np_ = normalize_phone(el.get("data-tel", ""))
        if np_ and np_ not in telefoni:
            telefoni.append(np_)
    for mm in _PHONE_IN_TEXT.finditer(opis):
        np_ = normalize_phone(mm.group(0))
        if np_ and np_ not in telefoni:
            telefoni.append(np_)

    return {
        "ime":        name,
        "oglas_link": url,
        "lokacija":   lokacija + (f", {det['površina']}" if det.get("površina") else ""),
        "cijena":     cijena,
        "izvor":      "OglasiCG.me",
        "telefoni":   telefoni,
        "_opis":      f"{naslov}. {opis}",
    }


def run_oglasicg() -> tuple[list[dict], list[dict]]:
    log.info("═" * 60)
    log.info("  OGLASICG.ME  (od %s)", CUTOFF.strftime("%d.%m.%Y %H:%M"))
    log.info("═" * 60)
    IZ = "OglasiCG.me"
    queue: list[str] = []
    total_cards, http_fail = 0, False
    for kat in OGLASICG_KATEGORIJE:
        old_in_row = 0
        for page in range(1, MAX_PAGES + 1):
            cards = _ocg_index_cards(kat, page)
            if cards is None:
                http_fail = True
                break
            if not cards:
                break
            total_cards += len(cards)
            page_new = 0
            for link, naslov, grad, datum in cards:
                dt = parse_date(datum)
                if dt is not None and dt.date() < CUTOFF.date():
                    old_in_row += 1
                    continue
                old_in_row = 0
                if grad and not grad_dozvoljen(grad):
                    continue
                if link not in queue:
                    queue.append(link)
                    page_new += 1
            log.info("  %s str. %d: %d novih od %d kartica", kat, page, page_new, len(cards))
            if old_in_row >= MAX_OLD_IN_ROW:
                break
            time.sleep(DELAY_LISTING)

    leads: list[dict] = []
    review: list[dict] = []
    fails = fetched = 0

    def _klasifikuj(lead: dict, fresh: bool) -> None:
        if fresh:
            phones_record(lead["oglas_link"], lead["ime"], lead.get("telefoni") or [])
        status, razlog = is_broker(lead["ime"], 1, lead.get("telefoni"))
        if fresh:
            seen_record(lead["oglas_link"], status, dict(lead) if status in ("vlasnik", "provjeri") else None)
        _audit_log(IZ, lead["ime"], lead["oglas_link"], "poslat" if status == "vlasnik" else status, razlog)
        if status == "provjeri":
            lead["_razlog"] = razlog
            review.append(lead)
        elif status == "vlasnik":
            leads.append(lead)

    for i, url in enumerate(queue, 1):
        cached = seen_get(url)
        if cached is not None:
            if cached["status"] in ("vlasnik", "provjeri") and cached.get("lead"):
                _klasifikuj(dict(cached["lead"]), fresh=False)
            continue
        log.info("  [%4d/%d] %s", i, len(queue), url)
        res = _parse_oglasicg_listing(url)
        fetched += 1
        if res == "old":
            seen_record(url, "star")
        elif res == "selector_fail":
            fails += 1
            seen_record(url, "neparsiran")
        elif res in ("drugi_grad", "drugi_tip", "na_dan"):
            seen_record(url, res)
        elif isinstance(res, dict):
            _klasifikuj(res, fresh=True)
        time.sleep(DELAY_LISTING)

    if total_cards > 0:
        _blokada_reset(IZ)
    if total_cards == 0 and http_fail:
        send_warning_email(IZ, 0, 0, vrsta="http")
    elif total_cards == 0:
        send_warning_email(IZ, 0, 0)
    elif fetched >= 5 and fails / fetched > SELECTOR_FAIL_RATIO:
        send_warning_email(IZ, fails, fetched)
    log.info("OglasiCG.me → %d vlasnika, %d za provjeru", len(leads), len(review))
    return leads, review

# ──────────────────────────────────────────────────────────────
# OGLASI.VIJESTI.ME  (Listivo; svaki oglas ima "Privatni korisnik" / "Poslovni korisnik")
# ──────────────────────────────────────────────────────────────
VIJESTI_BASE  = "https://oglasi.vijesti.me"
VIJESTI_INDEX = VIJESTI_BASE + "/ponude/nekretnine-real-estate/?lokacija={grad}"
VIJESTI_GRADOVI = ("podgorica", "tivat", "kotor", "bar", "budva", "kolasin")
VIJESTI_SAJT_TEL = {"38220404604"}   # broj Vijesti (oglasi predati preko njihovog marketinga)
_VIJ_REL = re.compile(r"(\d+)\s*(sek|min|sat|h\b|dan|sedm|mjes|god)")
_VIJ_JED = {"sek": 1 / 3600, "min": 1 / 60, "sat": 1, "h": 1, "dan": 24, "sedm": 168, "mjes": 720, "god": 8760}


def _vij_date(t: str) -> datetime | None:
    t = (t or "").lower()
    m = _VIJ_REL.search(t)
    if m:
        jed = m.group(2)
        return datetime.now() - timedelta(hours=int(m.group(1)) * _VIJ_JED.get(jed, 24))
    return parse_date(t)


def _vij_index() -> list[tuple[str, str, str, str, str]] | None:
    """Vraća [(link, naslov, cijena, adresa, vrijeme)] ili None na HTTP grešku."""
    out, ok = [], False
    for grad in VIJESTI_GRADOVI:
        r = get(VIJESTI_INDEX.format(grad=grad))
        if r is None:
            continue
        ok = True
        _vij_kartice(BeautifulSoup(r.text, "lxml"), out)
        time.sleep(DELAY_LISTING)
    if not ok:
        return None
    seen_l, uniq = set(), []
    for x in out:
        if x[0] not in seen_l:
            seen_l.add(x[0]); uniq.append(x)
    return uniq


def _vij_kartice(soup, out: list) -> None:
    for c in soup.select("a.listivo-listing-card-v4[href]"):
        g = lambda s: (c.select_one(s).get_text(" ", strip=True) if c.select_one(s) else "")
        info = c.select_one(".location-time-info")
        out.append((c["href"].split("?")[0], g(".listivo-listing-card-v4__name"), g(".listivo-listing-card-v4__value"),
                    g(".listivo-listing-card-v4__address"), info.get_text(" ", strip=True) if info else ""))


def _parse_vijesti_listing(url: str, naslov: str, cijena: str, adresa: str) -> dict | str | None:
    r = get(url)
    if r is None:
        return None
    soup = BeautifulSoup(r.text, "lxml")
    txt = soup.get_text(" ", strip=True)
    if "Poslovni korisnik" in txt and "Privatni korisnik" not in txt:
        return "posrednik"
    if "Privatni korisnik" not in txt:
        return "selector_fail"
    if not grad_dozvoljen(naslov + " " + adresa + " " + url):
        return "drugi_grad"
    if re.search(r"(?i)\bkupujem|\btra[zž]im", naslov):
        return "drugi_tip"
    opis_tag = soup.select_one(".listivo-listing-section__text")
    opis = (opis_tag.get_text(" ", strip=True) if opis_tag else "")[:1500]
    if _P3_NA_DAN_NASLOV.search(naslov) or _P3_NA_DAN_OPIS.search(opis):
        return "na_dan"
    m = re.search(r"Oglas objavio:\s*(.+?)\s+Član od", txt)
    name = m.group(1).strip() if m else "Nepoznat"

    telefoni: list[str] = []
    ph = soup.select_one(".listivo-phone-v3")
    for izvor_txt in (opis, ph.get_text(" ", strip=True) if ph else ""):
        for mm in _PHONE_IN_TEXT.finditer(izvor_txt):
            np_ = normalize_phone(mm.group(0))
            if np_ and np_ not in telefoni and np_ not in VIJESTI_SAJT_TEL:
                telefoni.append(np_)
        if telefoni:
            break   # broj iz opisa je pravi vlasnikov; broj naloga samo ako opis nema broj
    return {
        "ime":        name,
        "oglas_link": url,
        "lokacija":   adresa or grad_iz(naslov + " " + url) or "",
        "cijena":     clean_price(cijena),
        "izvor":      "Vijesti oglasi",
        "telefoni":   telefoni,
        "_opis":      f"{naslov}. {opis}",
    }


def run_vijesti() -> tuple[list[dict], list[dict]]:
    log.info("═" * 60)
    log.info("  OGLASI.VIJESTI.ME  (od %s)", CUTOFF.strftime("%d.%m.%Y %H:%M"))
    log.info("═" * 60)
    IZ = "Vijesti oglasi"
    cards = _vij_index()
    leads: list[dict] = []
    review: list[dict] = []
    if cards is None:
        send_warning_email(IZ, 0, 0, vrsta="http")
        return leads, review
    if not cards:
        send_warning_email(IZ, 0, 0)
        return leads, review
    _blokada_reset(IZ)
    fails = fetched = 0

    def _klasifikuj(lead: dict, fresh: bool) -> None:
        if fresh:
            phones_record(lead["oglas_link"], lead["ime"], lead.get("telefoni") or [])
        status, razlog = is_broker(lead["ime"], 1, lead.get("telefoni"))
        if fresh:
            seen_record(lead["oglas_link"], status, dict(lead) if status in ("vlasnik", "provjeri") else None)
        _audit_log(IZ, lead["ime"], lead["oglas_link"], "poslat" if status == "vlasnik" else status, razlog)
        if status == "provjeri":
            lead["_razlog"] = razlog
            review.append(lead)
        elif status == "vlasnik":
            leads.append(lead)

    for link, naslov, cijena, adresa, vrijeme in cards:
        dt = _vij_date(vrijeme)
        if dt is not None and dt < CUTOFF:
            continue
        cached = seen_get(link)
        if cached is not None:
            if cached["status"] in ("vlasnik", "provjeri") and cached.get("lead"):
                _klasifikuj(dict(cached["lead"]), fresh=False)
            continue
        res = _parse_vijesti_listing(link, naslov, cijena, adresa)
        fetched += 1
        if res == "selector_fail":
            fails += 1
            seen_record(link, "neparsiran")
        elif isinstance(res, str):
            seen_record(link, res)
        elif isinstance(res, dict):
            _klasifikuj(res, fresh=True)
        time.sleep(DELAY_LISTING)

    if fetched >= 5 and fails / fetched > SELECTOR_FAIL_RATIO:
        send_warning_email(IZ, fails, fetched)
    log.info("Vijesti oglasi → %d kartica, %d otvoreno, %d vlasnika, %d za provjeru",
             len(cards), fetched, len(leads), len(review))
    return leads, review

# ──────────────────────────────────────────────────────────────
# REALITICA.COM
# ──────────────────────────────────────────────────────────────

REALITICA_BASE = "https://www.realitica.com"


def _realitica_parse_card(thumb) -> dict | None:
    info_div = thumb.find_next_sibling("div")
    if not info_div:
        return None

    a = thumb.find("a", href=True)
    if not a:
        return None
    link = a["href"]
    if not link.startswith("http"):
        link = REALITICA_BASE + link

    name = ""
    for child in info_div.children:
        if isinstance(child, NavigableString) and child.strip():
            name = child.strip()
            break

    cijena = ""
    for strong in info_div.find_all("strong"):
        if "€" in strong.text:
            cijena = strong.text.strip()
            break

    lines, current = [], []
    for child in info_div.children:
        if getattr(child, "name", None) == "br":
            lines.append("".join(current).strip())
            current = []
        elif hasattr(child, "get_text"):
            current.append(child.get_text(strip=True))
        else:
            current.append(str(child).strip())
    lines.append("".join(current).strip())
    lines = [l for l in lines if l]
    lokacija = next((l for l in lines if "Podgorica" in l or "Crna Gora" in l), "")

    if not name:
        return None
    return {"ime": name, "oglas_link": link, "lokacija": lokacija,
            "cijena": cijena, "izvor": "Realitica.com"}


def run_realitica() -> tuple[list[dict], list[dict]]:
    log.info("═" * 60)
    log.info("  REALITICA.COM")
    log.info("═" * 60)

    leads:        list[dict]     = []
    review_leads: list[dict]     = []
    raw:          list[dict]     = []
    name_count:   dict[str, int] = {}
    total_thumbs: int            = 0
    zadnji_html:  str            = ""

    for for_param, label in [("Prodaja", "prodaja"), ("DuziNajam", "najam")]:
        try:
            for page in range(1, REALITICA_PAGES + 1):
                if page == 1:
                    url = (
                        f"{REALITICA_BASE}/index.php?for={for_param}"
                        f"&lng=hr&opa=Podgorica&qob=p-new&since-day=p-7day"
                    )
                else:
                    url = (
                        f"{REALITICA_BASE}/?cur_page={page - 1}&for={for_param}"
                        f"&lng=hr&opa=Podgorica&qob=p-new&since-day=p-7day"
                    )
                r = get(url)
                if r is None:
                    log.warning("  Realitica [%s] str. %d: HTTP greška, preskačem.",
                                label, page)
                    continue

                zadnji_html = r.text
                soup   = BeautifulSoup(r.text, "lxml")
                thumbs = soup.select("div.thumb_div")
                total_thumbs += len(thumbs)
                log.info("  [%s] str. %d: %d kartica", label, page, len(thumbs))

                for thumb in thumbs:
                    card = _realitica_parse_card(thumb)
                    if card:
                        card["izvor"] = f"Realitica.com ({label})"
                        raw.append(card)
                        name_count[card["ime"]] = name_count.get(card["ime"], 0) + 1

                time.sleep(DELAY_LISTING)

        except Exception as e:
            log.error("Realitica.com [%s] greška — preskačem: %s", label, e)

    if total_thumbs == 0:
        if not zadnji_html:
            # nijedna stranica nije ni stigla (Realitica 403-blokira serverske
            # IP adrese, npr. GitHub Actions) — poznato stanje, bez mejla
            log.warning("⚠  Realitica.com: HTTP blokada (vjerovatno serverski IP) — preskačem bez upozorenja.")
        else:
            log.warning("⚠  Realitica.com: 0 kartica na indexu — stranica vjerovatno promijenjena!")
            log.warning("Realitica odgovor (prvih 300): %r", zadnji_html[:300])
            send_warning_email("Realitica.com", 0, 0, detalj=zadnji_html[:600])

    for lead in raw:
        log.debug("  [raw] %-30s | %s | %s",
                  lead["ime"], lead["cijena"], lead["lokacija"])

    for lead in raw:
        count = name_count[lead["ime"]]
        status, razlog = is_broker(lead["ime"], count)
        if status == "posrednik":
            log.info("  [posrednik] %-28s (%s)", lead["ime"], razlog)
            _audit_log(lead["izvor"], lead["ime"], lead["oglas_link"], "posrednik", razlog)
        elif status == "provjeri":
            lead["_razlog"] = razlog
            review_leads.append(lead)
            log.info("  [provjeri]  %-28s (%s)", lead["ime"], razlog)
            _audit_log(lead["izvor"], lead["ime"], lead["oglas_link"], "provjeri", razlog)
        else:
            leads.append(lead)
            log.info("  [vlasnik]   %-28s (%s)", lead["ime"], lead["izvor"])
            _audit_log(lead["izvor"], lead["ime"], lead["oglas_link"], "poslat", "")

    log.info("Realitica.com → %d vlasnika, %d za provjeru", len(leads), len(review_leads))
    return leads, review_leads


# ──────────────────────────────────────────────────────────────
# MAIN
# ──────────────────────────────────────────────────────────────


# ── ESTITOR.COM ────────────────────────────────────────────────
# Liste su server-renderovane (Astro): u props atributu svake liste stoje svi
# oglasi sa opisom, cijenom, lokacijom, datumom i oglašivačem (isAgency).
# Server čita samo liste, ne otvara oglase i ne otkriva brojeve telefona.
ESTITOR_BASE = "https://estitor.com"
ESTITOR_LISTE = [("prodaja", "podgorica"), ("izdavanje", "podgorica")] + [
    ("prodaja", g) for g in ("tivat", "kotor", "bar", "budva", "kolasin")]
ESTITOR_MAX_STRANA = 8


def _astro(v):
    """Astro serijalizacija props-a: [0, x] je vrijednost, [1, [...]] niz."""
    if isinstance(v, list) and len(v) == 2 and isinstance(v[0], int):
        t, x = v
        if t == 1 and isinstance(x, list):
            return [_astro(i) for i in x]
        return _astro(x)
    if isinstance(v, dict):
        return {k: _astro(x) for k, x in v.items()}
    return v


def _est_strana(namjena: str, grad: str, strana: int) -> list[dict] | None:
    put = f"/me/nekretnine/namjena-{namjena}/grad-{grad}" + (f"/strana-{strana}" if strana > 1 else "")
    r = get(ESTITOR_BASE + put + "?sort=latest")
    if r is None:
        return None
    soup = BeautifulSoup(r.text, "lxml")
    linkovi = {}
    for a in soup.select('a[href*="/id-"]'):
        m = re.search(r"/id-(\d+)", a.get("href", ""))
        if m:
            linkovi.setdefault(m.group(1), ESTITOR_BASE + a["href"].split("?")[0])
    out = []
    for isl in soup.find_all("astro-island"):
        pr = isl.get("props") or ""
        if '"ads"' not in pr or "isAgency" not in pr:
            continue
        try:
            ads = _astro(json.loads(pr)).get("ads") or []
        except Exception:
            continue
        for ad in ads:
            if not isinstance(ad, dict) or not ad.get("id"):
                continue
            ad["_link"] = linkovi.get(str(ad["id"])) or f"{ESTITOR_BASE}/me/nekretnine/namjena-{namjena}/grad-{grad}/id-{ad['id']}"
            out.append(ad)
        break
    return out


def run_estitor() -> tuple[list[dict], list[dict]]:
    log.info("═" * 60)
    log.info("  ESTITOR.COM  (od %s)", CUTOFF.strftime("%d.%m.%Y %H:%M"))
    log.info("═" * 60)
    IZ = "Estitor"
    leads: list[dict] = []
    review: list[dict] = []
    kandidati: list[tuple[str, dict]] = []
    po_oglasivacu: dict[str, int] = {}
    http_fail = False
    for namjena, grad in ESTITOR_LISTE:
        for strana in range(1, ESTITOR_MAX_STRANA + 1):
            ads = _est_strana(namjena, grad, strana)
            if ads is None:
                http_fail = True
                break
            if not ads:
                break
            stari = 0
            for ad in ads:
                u = ad.get("createdByUser") or {}
                uid = str(u.get("id") or "")
                po_oglasivacu[uid] = po_oglasivacu.get(uid, 0) + 1
                dt = None
                try:
                    dt = datetime.fromisoformat(str(ad.get("createdAt") or "").replace("Z", "+00:00")).astimezone(TZ_LOKALNO).replace(tzinfo=None)
                except Exception:
                    pass
                if dt is not None and dt < CUTOFF:
                    stari += 1
                    continue
                if u.get("isAgency") or u.get("investor"):
                    continue
                kandidati.append((namjena, ad))
            log.info("  %s/%s str. %d: %d oglasa, %d starih", namjena, grad, strana, len(ads), stari)
            if stari >= len(ads) - 2:     # izdvojeni (premium) mogu biti stari i na vrhu
                break
            time.sleep(DELAY_LISTING)
    if http_fail and not kandidati:
        send_warning_email(IZ, 0, 0, vrsta="http")
        return leads, review
    _blokada_reset(IZ)
    vidjeni = set()
    for namjena, ad in kandidati:
        link = ad["_link"]
        if link in vidjeni:
            continue
        vidjeni.add(link)
        u = ad.get("createdByUser") or {}
        ime = (str(u.get("firstName") or "") + " " + str(u.get("lastName") or "")).strip() or "Estitor oglašivač"
        loc = ad.get("location") or {}
        dijelovi = []
        while isinstance(loc, dict) and loc.get("name") and loc.get("locationType") != "COUNTRY":
            dijelovi.append(str(loc["name"]))
            loc = loc.get("parent")
        lokacija = ", ".join(reversed(dijelovi))
        opis = str(ad.get("description") or "")
        tel: list[str] = []
        for m in _PHONE_IN_TEXT.finditer(opis + " " + str(ad.get("phoneNumber") or "")):
            np_ = normalize_phone(m.group(0))
            if np_ and np_ not in tel:
                tel.append(np_)
        cij = ad.get("price")
        lead = {
            "ime": ime, "oglas_link": link, "lokacija": lokacija,
            "cijena": (f"{int(cij):,} €".replace(",", ".") + (" mjesečno" if namjena == "izdavanje" else "")) if cij else str(ad.get("priceText") or "Na upit"),
            "izvor": "Estitor", "telefoni": tel, "_opis": opis, "_namjena": "najam" if namjena == "izdavanje" else "prodaja",
        }
        cached = seen_get(link)
        if cached is None:
            phones_record(link, ime, tel)
        status, razlog = is_broker(ime, po_oglasivacu.get(str(u.get("id") or ""), 1), tel)
        if cached is None:
            seen_record(link, status, dict(lead) if status in ("vlasnik", "provjeri") else None)
            _audit_log(IZ, ime, link, "poslat" if status == "vlasnik" else status, razlog)
        if status == "provjeri":
            lead["_razlog"] = razlog
            review.append(lead)
        elif status == "vlasnik":
            leads.append(lead)
    log.info("Estitor: %d vlasnika, %d za provjeru (od %d privatnih oglasa)", len(leads), len(review), len(vidjeni))
    return leads, review

def main() -> None:
    # pokrenuto Patuljak dugmetom: kljuc mora odgovarati onom u Firestoreu, inace odmah izlazimo
    kl = os.environ.get("PATULJAK_KLJUC", "").strip()
    if kl:
        db = _fs_db()
        try:
            ok = db is not None and (db.collection("scraper_cfg").document("patuljak").get().to_dict() or {}).get("k") == kl
        except Exception:
            ok = False
        if not ok:
            log.warning("Pokretanje sa Patuljak dugmeta: pogrešan ključ, prekidam.")
            return
        log.info("Pokrenuto Patuljak dugmetom.")
    log.info("▶  Horizon Scraper  %s", datetime.now().strftime("%Y-%m-%d %H:%M"))
    try:
        log.info("Javna adresa runnera: %s",
                 requests.get("https://api.ipify.org", timeout=10).text.strip())
    except Exception as e:
        log.info("Javna adresa runnera: nepoznata (%s)", e)

    global SEEN, PHONES
    load_panel_blacklist()
    SEEN = load_seen()
    PHONES = load_phones()
    log.info("Keš obrađenih: %d zapisa | registar telefona: %d brojeva.",
             len(SEEN), len(PHONES))

    # Svi sajtovi paralelno — svaki u svom threadu sa svojom HTTP sesijom.
    # Pad jednog sajta ne obara ostale.
    rezultati: dict[str, tuple[list[dict], list[dict]]] = {}
    poslovi = {"Oglasi.me": run_oglasi, "Patuljak.me": run_patuljak,
               "Pazar3.me": run_pazar3, "Realitica.com": run_realitica,
               "OglasiCG.me": run_oglasicg, "Vijesti oglasi": run_vijesti,
               "Estitor": run_estitor}
    with ThreadPoolExecutor(max_workers=len(poslovi)) as ex:
        futures = {ex.submit(fn): ime for ime, fn in poslovi.items()}
        for fut in as_completed(futures):
            ime = futures[fut]
            try:
                rezultati[ime] = fut.result()
            except Exception as e:
                log.error("✗  %s: neočekivana greška — sajt preskočen: %s", ime, e)
                rezultati[ime] = ([], [])

    save_seen()
    save_phones()

    leads_o, review_o = rezultati["Oglasi.me"]
    leads_p, review_p = rezultati["Patuljak.me"]
    leads_r, review_r = rezultati["Realitica.com"]
    leads_z, review_z = rezultati["Pazar3.me"]
    leads_c, review_c = rezultati["OglasiCG.me"]
    leads_v, review_v = rezultati["Vijesti oglasi"]
    all_leads    = leads_o + leads_p + leads_z + leads_r + leads_c + leads_v
    all_review   = review_o + review_p + review_z + review_r + review_c + review_v

    # Deduplikacija po linku oglasa
    seen:         set[str]   = set()
    unique_leads: list[dict] = []
    for lead in all_leads:
        link = lead.get("oglas_link", "")
        if link not in seen:
            seen.add(link)
            unique_leads.append(lead)

    seen_r:        set[str]   = set()
    unique_review: list[dict] = []
    for lead in all_review:
        link = lead.get("oglas_link", "")
        if link not in seen_r:
            seen_r.add(link)
            unique_review.append(lead)

    dupes = len(all_leads) - len(unique_leads)
    if dupes:
        log.info("Deduplikacija: uklonjeno %d duplikata.", dupes)

    # ── Crna lista telefona (i iz panela): i keširani oglasi tih brojeva ispadaju ──
    def _crna(l: dict) -> bool:
        return any((normalize_phone(str(t)) or "") in BROKER_PHONES for t in (l.get("telefoni") or []))
    prije = len(unique_leads) + len(unique_review)
    unique_leads = [l for l in unique_leads if not _crna(l)]
    unique_review = [l for l in unique_review if not _crna(l)]
    if prije - len(unique_leads) - len(unique_review):
        log.info("Crna lista: izbačeno %d oglasa agencija.", prije - len(unique_leads) - len(unique_review))

    # ── Memorija poslatih: izbaci oglase koji su već bili u mejlu ──
    sent    = load_sent()
    pre_len = len(unique_leads) + len(unique_review)

    def _u_memoriji(lead: dict) -> bool:
        ts = sent.get(lead["oglas_link"])
        if ts is None:
            return False
        _audit_log(lead["izvor"], lead["ime"], lead["oglas_link"],
                   "preskocen_memorija", f"u sent.json od {ts[:16].replace('T', ' ')}")
        return True

    unique_leads  = [l for l in unique_leads  if not _u_memoriji(l)]
    unique_review = [l for l in unique_review if not _u_memoriji(l)]
    skipped = pre_len - len(unique_leads) - len(unique_review)
    if skipped:
        log.info("Memorija: preskočeno %d već poslatih oglasa.", skipped)

    dodato = dopuni_iz_kesa(unique_leads, unique_review, sent)
    if dodato:
        log.info("Osigurač: %d pregledanih a neposlatih oglasa iz keša dodato u mejl.", dodato)

    # ── AI čitanje opisa: samo oglasi koji stvarno idu u mejl ──────
    ai_classify(unique_leads + unique_review)

    # AI presuda "agencija" seli vlasnika u rubriku za ručnu provjeru
    # (ne odbacuje se: AI može pogriješiti, Marko presuđuje).
    jos_vlasnici: list[dict] = []
    for l in unique_leads:
        ai = l.get("_ai") or {}
        if ai.get("presuda") == "agencija":
            l["_razlog"] = "AI kaže agencija"
            unique_review.append(l)
        else:
            jos_vlasnici.append(l)
    unique_leads = jos_vlasnici

    # presude u keš, da se isti oglas ne klasifikuje dvaput
    for l in unique_leads + unique_review:
        if l.get("_ai"):
            seen_set_ai(l["oglas_link"], l["_ai"])
    save_seen()

    log.info("═" * 60)
    log.info("  Ukupno vlasnika: %d  |  Za provjeru: %d", len(unique_leads), len(unique_review))
    log.info("═" * 60)

    save_leads_json(unique_leads)
    panel_ok = push_panel(unique_leads, unique_review)

    email_sent = False
    otvoren, sljedeci = (prozor_otvoren(sent) if MAIL_PROZOR else (True, ""))
    if not LEAD_MAIL:
        # bez mejla: "poslato" znači upisano u panel (memorija se puni samo ako je upis prošao)
        email_sent = panel_ok and bool(unique_leads or unique_review)
        log.info("Mejl sa vlasnicima je isključen, vlasnici su u panelu.")
    elif not otvoren and (unique_leads or unique_review):
        log.info("Mejl prozor zatvoren: nakupljeno %d vlasnika + %d za provjeru, "
                 "šalju se u prozoru %s.", len(unique_leads), len(unique_review), sljedeci)
    elif otvoren:
        email_sent = send_email(unique_leads, unique_review)

    # Memorija se upisuje SAMO nakon uspješno poslatog mejla — i samo
    # ono što je stvarno bilo u mejlu. Pad slanja → memorija netaknuta.
    if email_sent:
        now_iso = datetime.now(timezone.utc).isoformat()
        for lead in unique_leads + unique_review:
            sent[lead["oglas_link"]] = now_iso

        granica = datetime.now(timezone.utc) - timedelta(days=SENT_MAX_DAYS)

        def _fresh(ts: str) -> bool:
            d = _parse_ts(ts)
            return d is not None and d >= granica

        sent = {k: v for k, v in sent.items() if _fresh(v)}
        save_sent(sent)

    log.info("■  Gotovo.")


if __name__ == "__main__":
    main()
