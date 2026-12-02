#!/usr/bin/env python3
"""
live_tiktok_scraper_nucery_v2.py

Fast targeted TikTok lead scraper for beauty/jewelry/GRWM nano- & micro-influencers (10 - 5,000 followers).
- Strict non-shipping / excluded region filtering (Primary criteria).
- Follower range: 10 to 4,999 (JSON rehydration + DOM fallback; unreadable profiles are retried later, not blacklisted).
- Strict email extraction: TLD allowlist, social-handle rejection ("insta@test.test"),
  label-prefix stripping ("pr-test@x.com" -> "test@x.com"), obfuscation support ("name (at) gmail (dot) com").
- Linktree / bio-link fallback resolution (non-blocking, runs in a worker thread).
- Saved profile queue with one delayed recheck when a business email is missing.
- Local lead backup file to prevent data loss if the n8n webhook drops.
- Resource route blocking (images/videos/fonts) for faster scraping and lower RAM/CPU.
- Instant dispatch to n8n upon meeting criteria with explicit skip logging.
"""

import asyncio
import json
import os
import random
import re
import signal
import sqlite3
import time
from time import monotonic
from datetime import datetime, timezone
from enum import Enum, auto
from typing import Optional
from urllib.parse import urlparse, parse_qs, unquote, quote_plus

import requests
from dotenv import load_dotenv
from playwright.async_api import TimeoutError as PlaywrightTimeoutError, async_playwright

# ---------------- CONFIG ----------------
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
load_dotenv(os.path.join(BASE_DIR, ".env"))

STATE_DIR = os.path.expanduser(os.getenv("SCRAPER_STATE_DIR", "~/tiktok-scraper"))
N8N_PRODUCTION_WEBHOOK = os.getenv(
    "N8N_WEBHOOK_URL", "http://localhost:5678/webhook/tiktok-leads"
)
SEEN_FILE = os.path.expanduser(
    os.getenv("SCRAPER_SEEN_FILE", os.path.join(STATE_DIR, "seen_creators.txt"))
)
CANDIDATE_QUEUE_FILE = os.path.join(os.path.dirname(SEEN_FILE), "candidate_queue.sqlite3")
BACKUP_LEADS_FILE = os.path.expanduser(
    os.getenv("SCRAPER_BACKUP_FILE", os.path.join(STATE_DIR, "leads_backup.jsonl"))
)
USER_DATA_DIR = os.path.expanduser(
    os.getenv("SCRAPER_BROWSER_PROFILE", os.path.join(STATE_DIR, "browser_profile"))
)

# Follower boundaries
MIN_FOLLOWERS = 10
FOLLOWER_LIMIT = 5000  # Exclusive upper limit.

# Batch / pacing controls
BATCH_LEAD_LIMIT = 50
DELAY_BETWEEN_LEADS = 15.0
BATCH_REST_DURATION = 10 * 60.0
DELAY_BETWEEN_SEARCHES = (0.6, 1.2)
PROFILE_NAV_DELAY = (0.8, 1.5)
CAPTCHA_POST_SOLVE_DELAY = (4.0, 6.0)
SEARCH_RETRY_LIMIT = 3
SEARCH_READY_TIMEOUT_MS = 8000

# Deep search collection: keep scrolling each query until we have a large pool
# or TikTok stops adding new creator links.
TARGET_PROFILES_PER_SEARCH = 120
MAX_SCROLLS_PER_SEARCH = 28
LOW_YIELD_SCROLL_LIMIT = 8
LOW_YIELD_MIN_SEARCHES = 3
MAX_STAGNANT_SCROLLS = 5
SEARCH_SCROLL_DELAY = (0.65, 1.05)

# Email behavior
NO_EMAIL_RETRY_DELAY = 24 * 60 * 60
STRIP_LABEL_PREFIX = True   # "pr-test@x.com" -> "test@x.com". Set False to REJECT such emails instead.
BIO_LINK_TIMEOUT = 10       # Increased for slower link-in-bio services
BIO_LINK_MAX_BYTES = 400_000

# ---------------- REGION FILTERING (PRIMARY CRITERIA) ----------------
EXCLUDED_REGION_TERMS = [
    # Excluded South America
    "brazil", "brasil", "rio", "são paulo", ".com.br", "🇧🇷",
    "venezuela", "bolivia", "argentina", "buenos aires", "🇦🇷", ".ar",

    # Africa (All non-shipping destinations)
    "africa", "nigeria", "lagos", "kenya", "nairobi", "south africa", "ghana",
    "egypt", "morocco", "algeria", "tunisia", "🇿🇦", "🇳🇬", "🇰🇪", "🇲🇦", "🇪🇬",

    # War, Conflict Zones, & Sanctions
    "russia", "moscow", ".ru", "🇷🇺",
    "ukraine", "kyiv", ".ua", "🇺🇦",
    "israel", "tel aviv", "🇮🇱",
    "palestine", "gaza", "🇵🇸",
    "syria", "yemen", "sudan", "lebanon", "iraq",

    # All "Stan" Countries & South Asia
    "pakistan", "islamabad", "karachi", "lahore", "🇵🇰", ".pk",
    "kazakhstan", ".kz", "uzbekistan", ".uz", "turkmenistan", ".tm",
    "tajikistan", ".tj", "kyrgyzstan", ".kg", "afghanistan", ".af",
    "india", "delhi", "mumbai", "bangalore", ".in", "🇮🇳", "bangladesh"
]

# Precompiled. Words/emoji: not glued to other word chars (the old \b never matched emoji flags).
# TLD terms (".in", ".ar", ...): must END the token, so ".in" no longer matches ".info" / ".instagram".
_REGION_WORD_PATTERNS = [
    re.compile(rf"(?<!\w){re.escape(t)}(?!\w)")
    for t in EXCLUDED_REGION_TERMS if not t.startswith(".")
]
_REGION_TLD_PATTERNS = [
    re.compile(rf"{re.escape(t)}(?![a-z0-9])")
    for t in EXCLUDED_REGION_TERMS if t.startswith(".")
]

# ---------------- SEARCH MATRIX ----------------
# Short phrases that describe the videos creators post.
TOPIC_SEARCHES = [
    "ear stack",
    "ear piercing stack",
    "jewelry stack",
    "jewelry try on",
    "jewelry collection",
    "gold jewelry haul",
    "silver jewelry haul",
    "jewelry pr unboxing",
    "jewelry of the day",
    "grwm jewelry",
    "everyday jewelry",
    "necklace layering",
    "ring stack",
    "bracelet stack",
    "small creator pr unboxing",
    "my first pr package",
    "small creator grwm",
    "small creator vlog",
    "makeup pr unboxing",
    "drugstore makeup haul",
    "skincare empties",
    "everyday makeup routine",
]

NICHES = [
    # PR, Gifting & Brand Deals
    "first pr package unboxing",
    "pr unboxing small creator",
    "open for gifting grwm",
    "pr haul small creator",
    "small influencer pr unboxing",
    "brands that send pr to small creators",
    "micro influencer pr packages",
    "pr package haul unboxing",
    "gifted product review grwm",
    "reach out to brands with me",
    "pitching to brands small creator",
    "first brand deal grwm",
    "pr list small creator",
    "brands i work with micro creator",
    "brand package unboxing",
    "gifting collab haul",

    # Small & Nano Community Tags
    "small creator grwm",
    "nano beauty creator",
    "micro beauty creator",
    "small beauty creator",
    "under 1k beauty creator",
    "under 5k grwm",
    "under 2k makeup creator",
    "aspiring beauty creator grwm",
    "growing creator grwm",
    "support small beauty creators",
    "day in the life small creator",
    "small creator diary grwm",
    "content creator starter kit grwm",

    # Routine & Aesthetic
    "everyday grwm routine",
    "affordable grwm skincare routine",
    "clean girl grwm micro creator",
    "everyday makeup routine",
    "glowy base makeup tutorial",
    "morning skincare routine grwm",
    "night skincare routine aesthetic",
    "no makeup makeup routine",
    "get unready with me skincare",
    "skincare shelfie products review",
    "lip combo of the day grwm",
    "current skincare favorites",
    "glass skin routine grwm",

    # Casual Hauls & Reviews
    "ulta haul small creator",
    "sephora haul under 5k",
    "drugstore makeup finds haul",
    "skincare empties review",
    "honest beauty product review",
    "products i regret buying beauty",
    "skincare holy grails routine",
    "trying new beauty products grwm",
    "what is in my makeup bag",
    "affordable beauty dupes grwm",

    # Student / Relatable Lifestyle
    "college morning grwm routine",
    "get ready with me for uni",
    "high school grwm makeup",
    "quick 10 minute makeup grwm",
    "realistic morning routine grwm",

    # Jewelry PR & Gifting (Nano & Micro Focus)
    "jewelry pr package unboxing",
    "jewelry pr unboxing small creator",
    "jewelry brands that send pr to small creators",
    "small creator jewelry pr haul",
    "jewelry pr list small creator",
    "open for jewelry gifting grwm",
    "micro influencer jewelry pr",
    "first jewelry brand deal grwm",
    "pitching to jewelry brands small creator",
    "gifted jewelry review grwm",

    # Jewelry Stacking, Styling & Everyday Wear
    "everyday jewelry routine grwm",
    "jewelry stack of the day",
    "clean girl jewelry aesthetic",
    "how i style my gold jewelry",
    "ear stack styling aesthetic",
    "ring stack of the day",
    "waterproof jewelry review grwm",
    "affordable tarnish free jewelry",
    "everyday gold jewelry pieces",
    "minimalist jewelry styling grwm",
    "grwm putting on my jewelry",
    "silver and gold jewelry styling",

    # Jewelry Hauls & Collections (Nano Creators)
    "affordable jewelry haul under 5k",
    "jewelry haul small creator",
    "everyday jewelry collection tour",
    "unboxing jewelry package grwm",
    "favorite jewelry pieces aesthetic",
    "jewelry collection small creator",
    "top jewelry holy grails grwm",

    # Extra creator-intent searches
    "open to brand collabs small creator",
    "open to gifted collabs small creator",
    "small creator looking for brands",
    "nano influencer brand collab",
    "micro influencer gifted collab",
    "small creator pr friendly",
    "business email in bio creator",
    "beauty creator email in bio",
    "fashion creator email in bio",
    "jewelry creator email in bio",
    "small fashion creator grwm",
    "fashion creator under 5k",
    "outfit details jewelry grwm",
    "date night grwm jewelry",
    "college outfit jewelry grwm",
    "accessories haul small creator",
    "jewelry try on haul small creator",
    "silver jewelry styling grwm",
    "gold necklace layering grwm",
    "necklace stack of the day",
    "bracelet stack of the day",
    "earrings collection small creator",
    "rings collection small creator",
    "daily accessories routine",
    "minimal accessories outfit",
    "affordable accessories haul",
    "tarnish free jewelry review",
    "water resistant jewelry review",
    "jewelry unboxing honest review",
    "small creator unboxing gifted package",
    "first gifted collaboration",
    "first pr package small creator",
    "brand ambassador small creator",
    "small creator beauty haul",
    "makeup creator under 5k",
    "skincare creator under 5k",
    "lifestyle creator under 5k",
    "daily vlog small creator",
    "week in my life small creator",
    "creator mail unboxing"
]

# High-intent hashtag searches for Nucery-style jewelry/beauty outreach.
HASHTAG_SEARCHES = [
    "#smallcreator", "#nanoinfluencer", "#microinfluencer", "#smallcreatortiktok",
    "#prunboxing", "#prpackage", "#giftedcollab", "#brandcollab",
    "#jewelrytok", "#jewelrytiktok", "#jewelryhaul", "#jewelryunboxing",
    "#everydayjewelry", "#waterproofjewelry", "#tarnishfreejewelry",
    "#grwm", "#beautytok", "#makeuptok", "#skincaretok", "#fashiontok",
    "#contentcreator", "#creatorsoftiktok", "#smallinfluencer"
]

# Match topic words in phrases and in hashtags such as #jewelrytok.
SEARCH_FALLBACKS = (
    (re.compile(r"jewelry|jewellery|earrings?|necklaces?|bracelets?|ear stack|ring stack|rings\b"), "jewelry"),
    (re.compile(r"skincare|skin care"), "skincare routine"),
    (re.compile(r"makeup|beauty|sephora|ulta|lip combo"), "makeup routine"),
    (re.compile(r"outfit|fashion|accessories"), "outfit ideas"),
    (re.compile(r"\bpr\b|#pr|unboxing|gift(?:ed|ing)|collab|brand deal"), "pr unboxing"),
    (re.compile(r"grwm|get ready with me"), "grwm"),
    (re.compile(r"vlog|day in the life|week in my life"), "daily vlog"),
    (re.compile(r"creator|influencer"), "small creator"),
)
SEARCH_EMPTY_TEXT = re.compile(
    r"check your spelling|^no (?:search )?(?:results|videos) found(?: for\b|[.!]?$)",
    re.IGNORECASE,
)

# ---------------- COMMERCIAL & AGENT EXCLUSIONS ----------------
MANAGEMENT_KEYWORDS = [
    "agency", "mgmt", "management", "represented by", "talent group", "talent manager"
]

SHOP_AND_BRAND_KEYWORDS = [
    "shop", "store", "boutique", "handmade",
    "orders", "worldwide shipping", "free shipping",
    "order via", "link in bio to buy", "etsy", "shopify", "ceo", "founder",
    "wholesale", "b2b", "dropship", "catalog", "clothing brand", "cosmetics brand",
    "skincare brand", "jewelry brand", "brand owner", "our brand", "my brand",
    "dm to order", "dm for orders", "shop here", "shop our", "new collection", "restock",
    "magazine", "editorial", "publication", "media group", "journal",
    "gazette", "news", "daily news", "curated by", "feature page",
    "fan page", "repost page", "dm for credit",
    "salon", "clinic", "spa", "lash tech", "nail tech",
    "appointments", "book now", "booking link", "dm to book", "hair salon"
]

UGC_KEYWORDS = ["ugc", "user generated content", "content creator for brands", "ugc creator"]
EXCLUDE_KEYWORDS = list(dict.fromkeys(SHOP_AND_BRAND_KEYWORDS + MANAGEMENT_KEYWORDS + UGC_KEYWORDS))

# Whole-word match on bio + username + email.
_EXCLUDE_PATTERN = re.compile(
    r"(?<!\w)(?:" + "|".join(re.escape(k) for k in EXCLUDE_KEYWORDS) + r")(?!\w)"
)
# Substring match on the username only for longer keywords (avoids "spa" in "spaghetti", "ceo" in "ceolia").
_USERNAME_SUBSTRINGS = [k for k in EXCLUDE_KEYWORDS if len(k) >= 4 and " " not in k and ":" not in k]

EXCLUDE_EMAIL_PREFIXES = (
    "support@", "orders@", "order@", "sales@", "service@", "help@",
    "wholesale@", "billing@", "press@", "media@", "admin@", "shop@", "info@"
)

AGENCY_DOMAIN_FRAGMENTS = ("agency", "mgmt", "management", "influencer", "ugc")

IGNORED_EMAIL_DOMAINS = [
    "linktr.ee", "linktree.com", "beacons.ai", "sentry.io",
    "w3.org", "tiktok.com", "google.com", "schema.org", "example.com"
]

# ---------------- EMAIL EXTRACTION ----------------
EMAIL_CANDIDATE = re.compile(
    r'(?<![A-Za-z0-9._%+])'                                   # don't start mid-token
    r'([A-Za-z0-9][A-Za-z0-9._%+\-]*)'                        # local part (must start alnum)
    r'@'
    r'([A-Za-z0-9\-]+(?:\.[A-Za-z0-9\-]+)*\.([A-Za-z]{2,}))'  # domain + tld
)

PROVIDERS = r"(?:gmail|googlemail|outlook|hotmail|yahoo|ymail|icloud|live|aol|proton|protonmail|gmx|zoho)"

VALID_TLDS = {
    "com", "net", "org", "edu", "gov", "co", "io", "me", "info", "biz", "app",
    "xyz", "online", "studio", "shop", "store", "tv", "ai", "us", "uk", "ca",
    "au", "nz", "de", "fr", "es", "it", "nl", "be", "se", "no", "dk", "fi",
    "at", "ch", "cz", "pl", "pt", "ie", "mx", "cl", "pe", "uy", "ec", "ae",
    "sa", "jo", "kw", "bh", "om", "qa", "gr", "ro", "hu", "sk", "si", "hr",
    "lt", "lv", "ee", "is", "lu", "mt", "cy",
}

SOCIAL_LABELS = {
    "ig", "insta", "instagram", "snap", "snapchat", "sc", "tt", "tiktok",
    "twitter", "x", "yt", "youtube", "fb", "facebook", "pinterest", "pin",
    "handle", "user", "username", "follow", "dm",
}

# "pr-", "email:", "collab_" ... label glued to the front of the local part
LABEL_PREFIX = re.compile(
    r'^(?:pr|email|e-?mail|mail|contact|collabs?|biz|business|inquiries|inq|bookings?|for)[\-_:|]+',
    re.IGNORECASE,
)

_OBF_AT_BRACKET = re.compile(r'\s*[\(\[\{<]\s*at\s*[\)\]\}>]\s*', re.IGNORECASE)
_OBF_DOT_BRACKET = re.compile(r'\s*[\(\[\{<]\s*dot\s*[\)\]\}>]\s*', re.IGNORECASE)
_OBF_AT_WORD = re.compile(rf'\s+at\s+(?={PROVIDERS}\b)', re.IGNORECASE)
_OBF_AT_SPACED = re.compile(rf'\s*@\s*(?={PROVIDERS}\b)', re.IGNORECASE)
_OBF_DOT_PROVIDER = re.compile(rf'(@{PROVIDERS})\s+dot\s+', re.IGNORECASE)


def _normalize_obfuscation(text: str) -> str:
    t = _OBF_AT_BRACKET.sub('@', text)
    t = _OBF_DOT_BRACKET.sub('.', t)
    t = _OBF_AT_WORD.sub('@', t)        # bare " at gmail" only when a real provider follows
    t = _OBF_AT_SPACED.sub('@', t)      # "name @ gmail.com" only when a provider follows
    t = _OBF_DOT_PROVIDER.sub(r'\1.', t)
    return t


def extract_email(text: str) -> Optional[str]:
    if not text:
        return None

    normalized = _normalize_obfuscation(text)

    for m in EMAIL_CANDIDATE.finditer(normalized):
        local, domain, tld = m.group(1).lower(), m.group(2).lower(), m.group(3).lower()

        local = local.strip("._%+-")
        if STRIP_LABEL_PREFIX:
            stripped = LABEL_PREFIX.sub("", local)
            if len(stripped) >= 3:
                local = stripped.strip("._%+-")
        elif LABEL_PREFIX.match(local):
            continue

        if len(local) < 2:
            continue
        if local in SOCIAL_LABELS:                      # "insta@..." = Instagram handle
            continue
        if tld not in VALID_TLDS:                       # ".test", ".png", ".jpg", ...
            continue
        if any(ignored in domain for ignored in IGNORED_EMAIL_DOMAINS):
            continue

        return f"{local}@{domain}"

    return None


# ---------------- STATE & SIGNALS ----------------
_stop = False


def _handle_stop(signum, frame):
    global _stop
    if not _stop:
        print("\n[!] Stop signal received — finishing current profile, then exiting cleanly.")
    _stop = True


signal.signal(signal.SIGINT, _handle_stop)
signal.signal(signal.SIGTERM, _handle_stop)

HTTP = requests.Session()
HTTP.headers.update({
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
})


async def cancellable_sleep(duration_sec: float):
    slept = 0.0
    while slept < duration_sec and not _stop:
        chunk = min(1.0, duration_sec - slept)
        await asyncio.sleep(chunk)
        slept += chunk


CAPTCHA_SELECTOR = (
    "#captcha_container, div[class*='captcha'], div[class*='verify-bar-close'], "
    "div[id*='captcha'], iframe[src*='captcha']"
)


async def captcha_is_visible(page) -> bool:
    try:
        for el in await page.query_selector_all(CAPTCHA_SELECTOR):
            try:
                if await el.is_visible():
                    return True
            except Exception:
                continue
    except Exception:
        pass
    return False


async def check_for_captcha(page) -> bool:
    """Pause indefinitely for a human-solved CAPTCHA. Returns True if one was seen."""
    try:
        if not await captcha_is_visible(page):
            return False

        print("\n" + "!" * 55)
        print("⚠️  CAPTCHA TRIGGERED! Solve it in the browser window.")
        print("[i] The CURRENT page/search is paused and will not be skipped.")
        print("!" * 55 + "\n\a", flush=True)

        while not _stop:
            await asyncio.sleep(2)
            if not await captcha_is_visible(page):
                settle = random.uniform(*CAPTCHA_POST_SOLVE_DELAY)
                print(f"[+] Solved! Keeping the same task and resuming after {settle:.1f}s...\n")
                await cancellable_sleep(settle)
                return True
    except Exception:
        pass
    return False


# ---------------- PERSISTENCE ----------------
class SeenStore:
    """Keeps the seen set in memory and appends to disk through one open file handle."""

    def __init__(self, path: str):
        self.path = path
        os.makedirs(os.path.dirname(path), exist_ok=True)
        self.users: set = set()
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as f:
                self.users = {line.strip().lower() for line in f if line.strip()}
        self._fh = open(path, "a", encoding="utf-8")

    def __contains__(self, username: str) -> bool:
        return username in self.users

    def __len__(self) -> int:
        return len(self.users)

    def add(self, username: str):
        username = username.strip().lower()
        if username in self.users:
            return
        self.users.add(username)
        self._fh.write(username + "\n")
        self._fh.flush()

    def close(self):
        try:
            self._fh.close()
        except Exception:
            pass


class CandidateQueue:
    """Keep search results and scheduled email rechecks across runs."""

    def __init__(self, path: str):
        self.db = sqlite3.connect(path)
        with self.db:
            self.db.execute("""
                CREATE TABLE IF NOT EXISTS candidates (
                    profile_url TEXT PRIMARY KEY COLLATE NOCASE,
                    source_query TEXT NOT NULL,
                    retry_at REAL NOT NULL DEFAULT 0
                )
            """)
            self.db.execute("CREATE INDEX IF NOT EXISTS candidates_ready ON candidates (retry_at)")
            self.db.execute("""
                CREATE TABLE IF NOT EXISTS search_stats (
                    query TEXT PRIMARY KEY,
                    searches INTEGER NOT NULL,
                    work_seconds REAL NOT NULL,
                    qualified_leads INTEGER NOT NULL DEFAULT 0
                )
            """)

    def add_search_results(self, urls: list[str], source_query: str, search_seconds: Optional[float] = None):
        with self.db:
            if search_seconds is not None:
                self.db.execute("""
                    INSERT INTO search_stats (query, searches, work_seconds) VALUES (?, 1, ?)
                    ON CONFLICT(query) DO UPDATE SET
                        searches = searches + 1,
                        work_seconds = work_seconds + excluded.work_seconds
                """, (source_query, search_seconds))
            self.db.executemany(
                "INSERT OR IGNORE INTO candidates (profile_url, source_query) VALUES (?, ?)",
                ((url, source_query) for url in urls),
            )

    def prioritize_searches(self, queries: list[str]) -> list[str]:
        scores = {
            query: qualified * 3600 / max(seconds, 1) if qualified else -1
            for query, qualified, seconds in self.db.execute(
                "SELECT query, qualified_leads, work_seconds FROM search_stats"
            )
        }
        ordered = sorted(queries, key=lambda query: scores.get(query, 0), reverse=True)
        leaders = [f"{query} ({scores[query]:.1f}/hour)" for query in ordered[:3] if scores.get(query, 0) > 0]
        if leaders:
            print("[+] Qualified leads per hour of search and profile work: " + ", ".join(leaders))
        return ordered

    def search_scroll_limit(self, query: str) -> int:
        row = self.db.execute(
            "SELECT searches, qualified_leads FROM search_stats WHERE query = ?", (query,)
        ).fetchone()
        if row and row[0] >= LOW_YIELD_MIN_SEARCHES and row[1] == 0:
            return min(LOW_YIELD_SCROLL_LIMIT, MAX_SCROLLS_PER_SEARCH)
        return MAX_SCROLLS_PER_SEARCH

    def ready(self, now: float) -> list[tuple[str, str, float]]:
        return self.db.execute(
            "SELECT profile_url, source_query, retry_at FROM candidates "
            "WHERE retry_at <= ? ORDER BY retry_at, rowid",
            (now,),
        ).fetchall()

    def finish(
        self, profile_url: str, retry_at: Optional[float] = None, *,
        profile_seconds: Optional[float] = None, qualified: bool = False,
    ):
        with self.db:
            if profile_seconds is not None:
                self.db.execute("""
                    UPDATE search_stats
                    SET work_seconds = work_seconds + ?, qualified_leads = qualified_leads + ?
                    WHERE query = (SELECT source_query FROM candidates WHERE profile_url = ?)
                """, (profile_seconds, int(qualified), profile_url))
            if retry_at is None:
                self.db.execute("DELETE FROM candidates WHERE profile_url = ?", (profile_url,))
            else:
                self.db.execute(
                    "UPDATE candidates SET retry_at = ? WHERE profile_url = ?",
                    (retry_at, profile_url),
                )

    def close(self):
        self.db.close()


def save_lead_backup(lead_data: dict):
    try:
        os.makedirs(os.path.dirname(BACKUP_LEADS_FILE), exist_ok=True)
        with open(BACKUP_LEADS_FILE, "a", encoding="utf-8") as f:
            f.write(json.dumps(lead_data, ensure_ascii=False) + "\n")
    except Exception as e:
        print(f"      [!] Backup write error: {e}")


# ---------------- HELPERS ----------------
def build_search_cycle() -> list[str]:
    """Try short topic searches first when there is no measured ranking yet."""
    preferred = TOPIC_SEARCHES.copy()
    preferred_terms = set(preferred)
    other = [query for query in dict.fromkeys(NICHES + HASHTAG_SEARCHES) if query not in preferred_terms]
    random.shuffle(preferred)
    random.shuffle(other)
    return preferred + other


def broaden_search_term(term: str) -> str:
    for pattern, query in SEARCH_FALLBACKS:
        if pattern.search(term):
            return query
    return term


async def collect_profile_urls_from_search(page, max_scrolls: int) -> list[str]:
    """Deep-scroll one search and retain every unique creator URL seen along the way."""
    found = []
    found_set = set()
    stagnant_scrolls = 0
    empty_message = page.get_by_text(SEARCH_EMPTY_TEXT).first
    waited_for_search = False

    for scroll_no in range(1, max_scrolls + 1):
        if page.is_closed() or _stop:
            break

        # An empty state can appear while TikTok is still rendering the sidebar.
        if not found and not waited_for_search and await empty_message.is_visible():
            waited_for_search = True
            try:
                await page.locator("input[data-e2e='search-user-input']").wait_for(
                    state="attached", timeout=SEARCH_READY_TIMEOUT_MS
                )
            except PlaywrightTimeoutError:
                return []
            if _stop:
                break

        # Collect BEFORE scrolling too, so above-the-fold accounts are never missed.
        user_links = await page.eval_on_selector_all(
            "a[href*='/@']", "els => els.map(el => el.href)"
        )
        before = len(found_set)
        for u in user_links:
            if re.match(r"https://www\.tiktok\.com/@[^/?]+$", u) and u not in found_set:
                found_set.add(u)
                found.append(u)

        if not found and waited_for_search and await empty_message.is_visible():
            return []

        added = len(found_set) - before
        if added == 0:
            stagnant_scrolls += 1
        else:
            stagnant_scrolls = 0

        if scroll_no == 1 or added or scroll_no % 5 == 0:
            print(
                f"    [search depth] scroll {scroll_no}/{max_scrolls} | "
                f"unique creators: {len(found)} (+{added})"
            )

        if len(found) >= TARGET_PROFILES_PER_SEARCH:
            print(f"    [+] Target reached: {len(found)} creators collected from this search.")
            break
        if stagnant_scrolls >= MAX_STAGNANT_SCROLLS:
            print(
                f"    [i] TikTok stopped adding creators for {MAX_STAGNANT_SCROLLS} scrolls; "
                f"keeping the {len(found)} collected accounts."
            )
            break

        await page.evaluate(f"window.scrollBy(0, {random.randint(1200, 2200)})")
        await cancellable_sleep(random.uniform(*SEARCH_SCROLL_DELAY))

        # CAPTCHA never completes/skips the query. The collector resumes this same search
        # only after the user solves it manually.
        await check_for_captcha(page)

    # Final collection after the last scroll.
    if not page.is_closed() and not _stop:
        user_links = await page.eval_on_selector_all(
            "a[href*='/@']", "els => els.map(el => el.href)"
        )
        for u in user_links:
            if re.match(r"https://www\.tiktok\.com/@[^/?]+$", u) and u not in found_set:
                found_set.add(u)
                found.append(u)

    return found


def parse_follower_count(text: str) -> int:
    if not text:
        return 0
    clean = str(text).strip().lower().replace(",", "").replace(" ", "")
    multiplier = 1

    if clean.endswith("k"):
        multiplier, clean = 1000, clean[:-1]
    elif clean.endswith("m"):
        multiplier, clean = 1_000_000, clean[:-1]
    elif clean.endswith("b"):
        multiplier, clean = 1_000_000_000, clean[:-1]

    num_match = re.search(r"[\d.]+", clean)
    if not num_match:
        return 0
    try:
        return int(float(num_match.group(0)) * multiplier)
    except (ValueError, TypeError):
        return 0


def _fetch_email_from_bio_link(link_url: str) -> Optional[str]:
    """Blocking helper (run via asyncio.to_thread)."""
    if not link_url:
        return None
    try:
        if link_url.startswith("mailto:"):
            return extract_email(link_url[len("mailto:"):])
        if not link_url.startswith("http"):
            return None

        # Unwrap TikTok redirect URL
        if "tiktok.com/link/v2" in link_url:
            target = parse_qs(urlparse(link_url).query).get("target")
            if target:
                link_url = unquote(target[0])

        netloc = urlparse(link_url).netloc.lower()
        blocked = ("youtube.com", "instagram.com", "twitter.com", "x.com", "facebook.com", "tiktok.com")
        if any(b in netloc for b in blocked):
            return None

        resp = HTTP.get(link_url, timeout=BIO_LINK_TIMEOUT, allow_redirects=True, stream=True)
        if resp.status_code != 200:
            return None
        ctype = resp.headers.get("Content-Type", "")
        if "html" not in ctype and "text" not in ctype:
            return None

        raw = next(resp.iter_content(BIO_LINK_MAX_BYTES), b"")
        html = raw.decode(resp.encoding or "utf-8", errors="ignore")

        # mailto: links first (most reliable), then general text scan
        for m in re.findall(r'mailto:([^"\'?\s<>]+)', html, re.IGNORECASE):
            found = extract_email(unquote(m))
            if found:
                return found
        return extract_email(html)
    except Exception:
        return None


async def extract_email_from_bio_link(link_url: str) -> Optional[str]:
    return await asyncio.to_thread(_fetch_email_from_bio_link, link_url)


def is_in_excluded_region(text: str) -> bool:
    t = text.lower()
    return (any(p.search(t) for p in _REGION_WORD_PATTERNS)
            or any(p.search(t) for p in _REGION_TLD_PATTERNS))


def is_commercial_talent_or_excluded(username: str, bio: str, email: str) -> bool:
    u = username.lower()
    combined = f"{u} {bio.lower()} {email.lower()}"

    if _EXCLUDE_PATTERN.search(combined):
        return True
    if any(kw in u for kw in _USERNAME_SUBSTRINGS):
        return True
    if email.startswith(EXCLUDE_EMAIL_PREFIXES):
        return True

    domain = email.split("@")[-1].lower()
    return any(ag in domain for ag in AGENCY_DOMAIN_FRAGMENTS)


async def extract_profile_data(page) -> tuple:
    """
    Returns (followers | None, bio, bio_link). followers is None when it could not be read at all.
    1. Server-rendered rehydration JSON (__UNIVERSAL_DATA_FOR_REHYDRATION__ or SIGI_STATE).
    2. DOM fallback with explicit wait for client-side hydration.
    """
    followers: Optional[int] = None
    bio = ""
    bio_link = ""

    try:
        json_data = await page.evaluate("""() => {
            const el = document.querySelector('#__UNIVERSAL_DATA_FOR_REHYDRATION__') || document.querySelector('#SIGI_STATE');
            return el ? el.textContent : null;
        }""")
        if json_data:
            parsed = json.loads(json_data)

            scope = parsed.get("__DEFAULT_SCOPE__", {})
            user_detail = scope.get("webapp.user-detail", {}).get("userInfo", {})
            if user_detail:
                stats = user_detail.get("stats", {})
                user_info = user_detail.get("user", {})
                if stats.get("followerCount") is not None:
                    return (int(stats["followerCount"]),
                            user_info.get("signature", "") or "",
                            (user_info.get("bioLink") or {}).get("link", "") or "")

            stats_module = parsed.get("UserModule", {}).get("stats", {})
            user_module = parsed.get("UserModule", {}).get("users", {})
            if stats_module:
                key = next(iter(stats_module))
                if stats_module[key].get("followerCount") is not None:
                    u = user_module.get(key, {})
                    return (int(stats_module[key]["followerCount"]),
                            u.get("signature", "") or "",
                            (u.get("bioLink") or {}).get("link", "") or "")
    except Exception:
        pass

    # DOM fallback
    try:
        follower_el = await page.wait_for_selector(
            "strong[data-e2e='followers-count'], [data-e2e='followers-count']",
            timeout=3500
        )
        if follower_el:
            raw = (await follower_el.get_attribute("title")) or (await follower_el.inner_text())
            followers = parse_follower_count(raw)
    except Exception:
        try:
            follower_el = await page.query_selector("strong[title]")
            if follower_el:
                followers = parse_follower_count(await follower_el.get_attribute("title"))
        except Exception:
            pass

    try:
        bio_el = await page.query_selector("h2[data-e2e='user-bio'], [data-e2e='user-bio']")
        if bio_el:
            bio = await bio_el.inner_text()
    except Exception:
        pass

    try:
        link_el = await page.query_selector("a[data-e2e='user-link']")
        if link_el:
            bio_link = await link_el.get_attribute("href") or ""
    except Exception:
        pass

    return followers, bio, bio_link


def _post_to_n8n(payload: dict):
    return HTTP.post(N8N_PRODUCTION_WEBHOOK, json=payload, timeout=20)


# ---------------- PROFILE PIPELINE ----------------
class ProfileResult(Enum):
    SKIPPED = auto()
    NO_EMAIL = auto()
    QUALIFIED = auto()


async def process_profile(page, profile_url: str, seen: SeenStore, source_query: str = "") -> ProfileResult:
    username = profile_url.split("/@")[-1].strip().lower()

    if username in seen:
        return ProfileResult.SKIPPED

    def skip(reason: str):
        print(f"  Skip @{username}: {reason}")
        seen.add(username)
        return ProfileResult.SKIPPED

    await cancellable_sleep(random.uniform(*PROFILE_NAV_DELAY))
    if _stop:
        return ProfileResult.SKIPPED

    try:
        await page.goto(profile_url, wait_until="domcontentloaded", timeout=25000)
        await check_for_captcha(page)
        if _stop:
            return ProfileResult.SKIPPED

        followers, bio_text, bio_link = await extract_profile_data(page)

        # Unreadable profile: don't blacklist, it may work on a later pass
        if followers is None:
            print(f"  Skip @{username}: could not read profile data (will retry later)")
            return ProfileResult.SKIPPED

        if followers < MIN_FOLLOWERS:
            return skip(f"{followers} followers (< {MIN_FOLLOWERS})")
        if followers >= FOLLOWER_LIMIT:
            return skip(f"{followers} followers (>= {FOLLOWER_LIMIT})")

        if is_in_excluded_region(bio_text):
            return skip("Excluded region detected in bio")

        # Email from bio first, then from the bio link (Linktree, Beacons, ...)
        email = extract_email(bio_text)
        email_source = "bio"
        if not email and bio_link:
            email = await extract_email_from_bio_link(bio_link)
            email_source = "bio_link"

        if is_commercial_talent_or_excluded(username, bio_text, email or ""):
            return skip("Commercial entity, shop, agency, or theme page")

        if not email:
            print(f"  No valid email found in bio or link for @{username}.")
            return ProfileResult.NO_EMAIL

        if is_in_excluded_region(email):
            return skip("Excluded region domain detected in email")

        # All criteria satisfied -> save and dispatch
        seen.add(username)
        print(f"  ✅ Qualified Lead: @{username} ({followers} followers) -> {email} [{email_source}]")

        lead_record = {
            "username": username,
            "profile_url": profile_url,
            "followers_count": followers,
            "bio": bio_text,
            "email": email,
            "email_source": email_source,
            "source_query": source_query,
            "found_at": datetime.now(timezone.utc).isoformat(),
        }

        save_lead_backup(lead_record)  # local copy so the lead is NEVER lost

        try:
            res = await asyncio.to_thread(_post_to_n8n, {"leads": [lead_record]})
            print(f"      -> forwarded to n8n: {res.status_code}")
        except requests.RequestException as e:
            print(f"      -> n8n webhook failed (safely stored in local backup): {e}")

        return ProfileResult.QUALIFIED

    except Exception as e:
        print(f"  Error on @{username}: {e}")
        return ProfileResult.SKIPPED


# ---------------- MAIN RUNNER ----------------
async def run_scraper():
    seen = SeenStore(SEEN_FILE)
    queue = None
    print(f"[+] Loaded {len(seen)} previously tracked creators.")

    batch_count = 0
    total_lifetime_leads = 0
    completed_searches = 0
    search_index = 0

    try:
        queue = CandidateQueue(CANDIDATE_QUEUE_FILE)
        search_cycle = queue.prioritize_searches(build_search_cycle())
        print(f"[+] Search cycle prepared with {len(search_cycle)} unique queries.")
        async with async_playwright() as p:
            context = await p.chromium.launch_persistent_context(
                USER_DATA_DIR,
                headless=False,
                # channel="chrome", # Removed to force Playwright's bundled Chromium on Debian
                ignore_default_args=["--enable-automation", "--no-sandbox"],
                args=[
                    "--disable-blink-features=AutomationControlled",
                    "--disable-dev-shm-usage",
                    "--disable-infobars",
                    "--test-type=false",
                ],
            )

            await context.add_init_script(
                "Object.defineProperty(navigator, 'webdriver', { get: () => undefined });"
            )

            page = context.pages[0] if context.pages else await context.new_page()

            # Abort images, videos, and fonts to speed up loads & cut CPU/RAM.
            # Keep scripts/styles because TikTok search/profile hydration depends on them.
            BLOCKED_TYPES = {"image", "media", "font"}

            async def block_heavy_resources(route):
                if route.request.resource_type in BLOCKED_TYPES:
                    await route.abort()
                else:
                    await route.continue_()

            await page.route("**/*", block_heavy_resources)

            while not _stop:
                # Drain saved candidates before searching again. Unfinished rows stay on disk.
                for profile_url, source_query, retry_at in queue.ready(time.time()):
                    profile_started = monotonic()
                    result = await process_profile(page, profile_url, seen, source_query=source_query)
                    if _stop and result is not ProfileResult.QUALIFIED:
                        break

                    next_check = None
                    if result is ProfileResult.NO_EMAIL and not retry_at:
                        next_check = time.time() + NO_EMAIL_RETRY_DELAY
                        print(f"      -> saved for an email recheck in {NO_EMAIL_RETRY_DELAY / 3600:g} hours")
                    queue.finish(
                        profile_url, next_check, profile_seconds=monotonic() - profile_started,
                        qualified=result is ProfileResult.QUALIFIED,
                    )

                    if result is not ProfileResult.QUALIFIED:
                        continue

                    batch_count += 1
                    total_lifetime_leads += 1
                    print(
                        f"      [Progress: {batch_count}/{BATCH_LEAD_LIMIT} in batch | "
                        f"Total: {total_lifetime_leads}]"
                    )
                    if _stop:
                        break
                    if batch_count >= BATCH_LEAD_LIMIT:
                        print(f"\n[🛑] Hit batch quota of {BATCH_LEAD_LIMIT} leads.")
                        print(f"[i] Resting for {int(BATCH_REST_DURATION / 60)} minutes...")
                        await cancellable_sleep(BATCH_REST_DURATION)
                        batch_count = 0
                        if not _stop:
                            print("[▶️] Cooldown complete. Resuming saved profiles...\n")
                    else:
                        print(f"      [⏳] Pacing: cooling down for {DELAY_BETWEEN_LEADS:g}s...")
                        await cancellable_sleep(DELAY_BETWEEN_LEADS)
                    if _stop:
                        break

                if _stop:
                    break

                if search_index >= len(search_cycle):
                    search_cycle = queue.prioritize_searches(build_search_cycle())
                    search_index = 0
                    print(f"\n[+] Starting a fresh search cycle ({len(search_cycle)} queries).")

                # Finish this search and any broader retry before advancing the cycle.
                term = search_cycle[search_index]
                fallback_term = broaden_search_term(term)
                search_tab = "Top"
                search_results = []
                search_done = False
                attempt = 0
                search_started = monotonic()
                search_seconds = None

                while not search_done and not _stop:
                    attempt += 1
                    search_path = "/search/video" if search_tab == "Videos" else "/search"
                    search_url = f"https://www.tiktok.com{search_path}?q={quote_plus(term)}"
                    print(f"\n🔍 Searching {search_tab} for: '{term}'" + (f" [retry {attempt}]" if attempt > 1 else ""))

                    try:
                        await page.goto(search_url, wait_until="domcontentloaded", timeout=25000)

                        captcha_seen = await check_for_captcha(page)
                        if _stop:
                            break

                        # If a CAPTCHA interrupted initial loading, reload THIS SAME search once
                        # after it is solved so the result page is fully populated.
                        if captcha_seen:
                            print(f"[i] Re-loading the same search after CAPTCHA: '{term}'")
                            await page.goto(search_url, wait_until="domcontentloaded", timeout=25000)
                            await check_for_captcha(page)

                        await cancellable_sleep(random.uniform(*DELAY_BETWEEN_SEARCHES))

                        # Deep-collect a large unique creator pool from THIS search before
                        # navigating away to individual profiles.
                        profile_urls = await collect_profile_urls_from_search(page, queue.search_scroll_limit(term))

                        # CAPTCHA can be injected during collection. Never treat that as an empty
                        # completed search; wait for the human solve and retry the SAME query.
                        if await captcha_is_visible(page):
                            await check_for_captcha(page)
                            attempt = 0
                            continue

                        if not profile_urls:
                            if _stop:
                                break
                            if search_tab == "Top":
                                print(f"[i] Top returned no creators for '{term}'. Trying Videos.")
                                search_tab = "Videos"
                                attempt = 0
                                continue
                            if term != fallback_term:
                                print(f"[i] Both tabs returned no creators for '{term}'. Trying '{fallback_term}'.")
                                queue.add_search_results([], term, monotonic() - search_started)
                                term = fallback_term
                                search_tab = "Top"
                                attempt = 0
                                search_started = monotonic()
                                continue
                            print(f"[i] Both tabs returned no creators for '{term}'. Moving to the next query.")
                        else:
                            print(f"[+] Found {len(profile_urls)} profile URLs in this search.")
                        search_results = profile_urls
                        search_seconds = monotonic() - search_started
                        search_done = True

                    except Exception as search_err:
                        print(f"Search error on '{term}': {search_err}")

                        # CAPTCHA/verification is never allowed to advance the search queue.
                        if await captcha_is_visible(page):
                            await check_for_captcha(page)
                            attempt = 0
                            continue

                        if attempt < SEARCH_RETRY_LIMIT:
                            print(f"[i] Retrying the SAME search ({attempt}/{SEARCH_RETRY_LIMIT})...")
                            await cancellable_sleep(random.uniform(3.0, 6.0))
                            continue

                        if search_tab == "Top":
                            print(f"[!] Top failed for '{term}' after {SEARCH_RETRY_LIMIT} attempts. Trying Videos.")
                            search_tab = "Videos"
                            attempt = 0
                            continue

                        print(f"[!] Giving up on '{term}' after {SEARCH_RETRY_LIMIT} Videos errors.")
                        search_done = True

                if search_seconds is not None:
                    queue.add_search_results(search_results, term, search_seconds)

                if _stop:
                    break

                # Advance after results are saved or the search runs out of retries.
                search_index += 1
                completed_searches += 1


            await context.close()
    finally:
        if queue is not None:
            queue.close()
        seen.close()

    print(f"\n[+] Stopped cleanly. Total leads sent: {total_lifetime_leads}. Seen list preserved.")


if __name__ == "__main__":
    asyncio.run(run_scraper())
