#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
JARVIS - a free voice-and-text assistant for Windows, macOS, Linux and Android (Termux).

* No API keys, no paid services, no LLM subscriptions.
* Visual interface : python jarvis.py  (app window; speech runs in Chrome/Edge, no pip needed)
* Terminal voice   : desktop = pyttsx3 + SpeechRecognition, Android = Termux:API
* Search answers   : DuckDuckGo Instant Answer + Wikipedia REST API (plain urllib)
* News             : Google News RSS (plain urllib + ElementTree)

Run:  python jarvis.py             (J.A.R.V.I.S. app window; needs jarvis_hud.html
                                    in the same folder)
      python jarvis.py --browser   (open in a normal browser tab instead)
      python jarvis.py --terminal  (plain terminal interface)
"""

import difflib
import html
import ast
import json
import operator
import os
import platform
import random
import re
import secrets
import shlex
import shutil
import signal
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import xml.etree.ElementTree as ET
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from datetime import datetime
import email
import imaplib
import smtplib
from email.header import decode_header, make_header
from email.message import EmailMessage
from email.utils import parseaddr

# =============================================================================
# CONFIG
# =============================================================================
ASSISTANT_NAME = "Jarvis"
USER_AGENT = "Mozilla/5.0 (compatible; JarvisAssistant/1.0)"
NEWS_HEADLINES = 5
# Google News RSS edition. Change hl / gl / ceid for another country,
# e.g. hl=en-US&gl=US&ceid=US:en
NEWS_RSS_URL = "https://news.google.com/rss?hl=en-IN&gl=IN&ceid=IN:en"
NEWS_WEB_URL = "https://news.google.com/"
APP_CONNECT_TIMEOUT = 20  # seconds to wait for the window before using a normal browser
GOOGLE_SEARCH_URL = "https://www.google.com/search?q="


# =============================================================================
# PLATFORM DETECTION  (Windows or Android-Termux only)
# =============================================================================
def detect_platform():
    """Return 'android', 'windows', 'mac', 'linux' or None (unsupported)."""
    in_termux = (
        "com.termux" in os.environ.get("PREFIX", "")
        or os.path.isdir("/data/data/com.termux")
        or shutil.which("termux-tts-speak") is not None
    )
    if in_termux:
        return "android"
    return {"Windows": "windows", "Darwin": "mac", "Linux": "linux"}.get(platform.system())


# =============================================================================
# SMALL HELPERS
# =============================================================================
def http_get(url, timeout=10):
    req = urllib.request.Request(
        url, headers={"User-Agent": USER_AGENT, "Accept-Language": "en"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def http_json(url, timeout=10):
    try:
        return json.loads(http_get(url, timeout).decode("utf-8", errors="replace"))
    except (urllib.error.URLError, ValueError, OSError):
        return None


def normalize(text):
    """Lower-case, strip punctuation noise and the 'Jarvis' wake word."""
    t = text.lower().strip()
    t = re.sub(r"[?!,;\"]+", " ", t)
    t = re.sub(r"\s+", " ", t).strip().rstrip(".")
    t = re.sub(r"^(?:hey |ok |okay )?jarvis\b[ ,]*", "", t)
    t = re.sub(r"[ ,]*\bjarvis$", "", t)
    return t.strip()


def best_match(name, candidates):
    """Pick the candidate that best matches `name` (exact > shortest substring match > fuzzy)."""
    name = name.lower().strip()
    lowered = [c.lower() for c in candidates]
    best, best_score = None, 0
    for original, low in zip(candidates, lowered):
        if low == name:
            score = 4
        elif name in low:  # prefix or substring; the shortest name wins the tie
            score = 2
        else:
            continue
        if score > best_score or (score == best_score and best and len(original) < len(best)):
            best, best_score = original, score
    if best:
        return best
    close = difflib.get_close_matches(name, lowered, n=1, cutoff=0.75)
    return candidates[lowered.index(close[0])] if close else None


def tidy_for_speech(text, max_sentences=3, max_chars=450):
    """Remove citations/parentheses and keep the first few sentences."""
    text = re.sub(r"\[\d+\]", "", text)
    text = re.sub(r"\s*\([^)]*\)", "", text)
    sentences = re.split(r"(?<=[.!?])\s+", text.strip())
    out = ""
    for s in sentences[:max_sentences]:
        if out and len(out) + len(s) > max_chars:
            break
        out += (" " if out else "") + s
    return out.strip()


# =============================================================================
# VOICE BACKENDS
# =============================================================================
class VoiceError(Exception):
    """Raised when speech input is impossible (no internet, no mic...)."""


class DesktopVoice:
    """Windows / macOS / Linux: pyttsx3 for speech output, SpeechRecognition (free Google Web Speech) for input."""

    def __init__(self):
        self.engine = None
        self.sr = None
        self.recognizer = None
        self.mic_ready = False
        try:
            import pyttsx3

            self.engine = pyttsx3.init()
            self.engine.setProperty("rate", 175)
            voices = self.engine.getProperty("voices")
            for pref in ("george", "david", "mark", "ryan"):  # deeper, "Jarvis-ish"
                match = next((v for v in voices if pref in v.name.lower()), None)
                if match:
                    self.engine.setProperty("voice", match.id)
                    break
        except Exception as exc:
            print(f"[warn] Text-to-speech unavailable ({exc}). Run: pip install pyttsx3")

    def init_input(self):
        """Calibrate the microphone. Returns True if voice input works."""
        if self.mic_ready:
            return True
        try:
            import speech_recognition as sr

            self.sr = sr
            self.recognizer = sr.Recognizer()
            self.recognizer.dynamic_energy_threshold = True
            self.recognizer.pause_threshold = 0.8
            with sr.Microphone() as source:
                print("[info] Calibrating microphone for background noise...")
                self.recognizer.adjust_for_ambient_noise(source, duration=0.8)
            self.mic_ready = True
        except Exception as exc:
            print(f"[warn] Microphone unavailable ({exc}).")
            print("       Install with: pip install SpeechRecognition PyAudio")
            print("       (Linux: sudo apt install portaudio19-dev espeak-ng | macOS: brew install portaudio)")
        return self.mic_ready

    def speak(self, text):
        if not self.engine:
            return
        try:
            self.engine.say(text)
            self.engine.runAndWait()
        except Exception:
            pass

    def listen(self):
        """Return recognised text, or None if nothing was understood."""
        sr = self.sr
        with sr.Microphone() as source:
            print("[listening...]")
            try:
                audio = self.recognizer.listen(source, timeout=6, phrase_time_limit=12)
            except sr.WaitTimeoutError:
                return None
        try:
            return self.recognizer.recognize_google(audio)
        except sr.UnknownValueError:
            return None
        except sr.RequestError as exc:
            raise VoiceError(f"The speech service could not be reached ({exc}).")


class TermuxVoice:
    """Termux:API based speech output and input."""

    def __init__(self):
        self.has_tts = shutil.which("termux-tts-speak") is not None
        self.has_stt = shutil.which("termux-speech-to-text") is not None
        if not (self.has_tts and self.has_stt):
            print("[warn] Termux:API tools missing. Run: pkg install termux-api")
            print("       and install the Termux:API app from F-Droid.")

    def init_input(self):
        return self.has_stt

    def speak(self, text):
        if not self.has_tts:
            return
        try:
            # Text goes through stdin so long answers and quotes are safe.
            subprocess.run(["termux-tts-speak"], input=text, text=True, timeout=180)
        except (subprocess.SubprocessError, OSError):
            pass

    def listen(self):
        print("[listening... speak when the Google prompt appears]")
        try:
            result = subprocess.run(
                ["termux-speech-to-text"], capture_output=True, text=True, timeout=60
            )
        except subprocess.TimeoutExpired:
            return None
        except OSError as exc:
            raise VoiceError(f"termux-speech-to-text failed ({exc}).")
        text = result.stdout.strip()
        return text or None


# =============================================================================
# BROWSER
# =============================================================================
def open_url(url, plat):
    """Open a URL in the default browser. Returns True on (probable) success."""
    try:
        if plat == "android":
            if shutil.which("termux-open-url"):
                subprocess.run(["termux-open-url", url], timeout=15)
            else:
                subprocess.run(
                    ["am", "start", "-a", "android.intent.action.VIEW", "-d", url],
                    capture_output=True, timeout=15,
                )
            return True
        if webbrowser.open(url, new=2):
            return True
        if hasattr(os, "startfile"):  # Windows fallback if no browser is registered
            os.startfile(url)
            return True
        opener = {"mac": "open", "linux": "xdg-open"}.get(plat)
        if opener and shutil.which(opener):
            subprocess.Popen([opener, url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return True
        return False
    except Exception:
        return False


# =============================================================================
# KNOWLEDGE LOOKUP (DuckDuckGo Instant Answer + Wikipedia, no keys)
# =============================================================================
HOWTO_RE = re.compile(r"^(?:how (?:to|do i|do you|can i|should i|would i))\s+")
LEAD_RE = re.compile(
    r"^(?:(?:can|could|would) you )?(?:please )?"
    r"(?:tell me about|tell me|explain to me|explain|define|describe|"
    r"who (?:is|was|are|were)|what (?:is|are|was|were)|what's|whats|"
    r"meaning of|search for|search|google|look up|find out about|find)\s+"
)


def parse_question(text):
    """Return (kind, subject). kind is 'howto' or 'general'."""
    t = normalize(text)
    if HOWTO_RE.match(t):
        return "howto", HOWTO_RE.sub("", t, count=1).strip() or t
    subject = LEAD_RE.sub("", t, count=1)
    subject = re.sub(r"^(?:a |an |the |about )", "", subject).strip()
    return "general", subject or t


def ddg_answer(query):
    url = "https://api.duckduckgo.com/?" + urllib.parse.urlencode(
        {"q": query, "format": "json", "no_html": 1, "skip_disambig": 1, "t": "jarvis"}
    )
    data = http_json(url)
    if not data:
        return None
    for key in ("AbstractText", "Answer", "Definition"):
        value = data.get(key)
        if value and isinstance(value, str):
            return value
    for topic in data.get("RelatedTopics", []):
        if isinstance(topic, dict) and topic.get("Text"):
            return topic["Text"]
    return None


def wikipedia_answer(query):
    url = "https://en.wikipedia.org/w/api.php?" + urllib.parse.urlencode(
        {"action": "query", "list": "search", "srsearch": query,
         "srlimit": 4, "format": "json"}
    )
    data = http_json(url)
    if not data:
        return None
    for hit in data.get("query", {}).get("search", []):
        title = hit["title"].replace(" ", "_")
        summary = http_json(
            "https://en.wikipedia.org/api/rest_v1/page/summary/"
            + urllib.parse.quote(title, safe="")
        )
        if not summary or summary.get("type") == "disambiguation":
            continue
        if summary.get("extract"):
            return summary["extract"]
    return None


def quick_answer(subject, full_question):
    """Try DuckDuckGo, then Wikipedia (subject), then Wikipedia (full question)."""
    for fetch, query in (
        (ddg_answer, subject),
        (wikipedia_answer, subject),
        (wikipedia_answer, full_question),
    ):
        try:
            result = fetch(query)
        except Exception:
            result = None
        if result:
            source = "DuckDuckGo" if fetch is ddg_answer else "Wikipedia"
            return tidy_for_speech(result), source
    return None, None


# =============================================================================
# NEWS (Google News RSS)
# =============================================================================
def fetch_headlines(limit=NEWS_HEADLINES):
    root = ET.fromstring(http_get(NEWS_RSS_URL, timeout=12))
    headlines = []
    for item in root.iter("item"):
        raw = html.unescape(item.findtext("title") or "").strip()
        if not raw:
            continue
        title, _, source = raw.rpartition(" - ")
        headlines.append((title or raw, source if title else ""))
        if len(headlines) >= limit:
            break
    return headlines


# =============================================================================
# APP LAUNCHER
# =============================================================================
# Sites used as a friendly fallback when the real app is not installed.
WEB_FALLBACKS = {
    "youtube": "https://www.youtube.com", "google": "https://www.google.com",
    "gmail": "https://mail.google.com", "whatsapp": "https://web.whatsapp.com",
    "instagram": "https://www.instagram.com", "facebook": "https://www.facebook.com",
    "twitter": "https://x.com", "x": "https://x.com",
    "linkedin": "https://www.linkedin.com", "github": "https://github.com",
    "reddit": "https://www.reddit.com", "netflix": "https://www.netflix.com",
    "spotify": "https://open.spotify.com", "amazon": "https://www.amazon.in",
    "maps": "https://maps.google.com", "drive": "https://drive.google.com",
    "telegram": "https://web.telegram.org", "pinterest": "https://www.pinterest.com",
    "snapchat": "https://www.snapchat.com", "photos": "https://photos.google.com",
}

# ---- Windows built-ins (always present, launched through `start`) -----------
WINDOWS_BUILTIN = {
    "notepad": "notepad", "calculator": "calc", "calc": "calc",
    "paint": "mspaint", "command prompt": "cmd", "cmd": "cmd",
    "powershell": "powershell", "task manager": "taskmgr",
    "file explorer": "explorer", "explorer": "explorer", "files": "explorer",
    "settings": "ms-settings:", "control panel": "control",
    "camera": "microsoft.windows.camera:", "clock": "ms-clock:",
    "store": "ms-windows-store:", "microsoft store": "ms-windows-store:",
}

# ---- Android package names / intents ---------------------------------------
ANDROID_PACKAGES = {
    "whatsapp": ["com.whatsapp", "com.whatsapp.w4b"],
    "youtube": ["com.google.android.youtube"],
    "chrome": ["com.android.chrome"],
    "browser": ["com.android.chrome", "com.sec.android.app.sbrowser"],
    "instagram": ["com.instagram.android"],
    "spotify": ["com.spotify.music"],
    "facebook": ["com.facebook.katana"],
    "messenger": ["com.facebook.orca"],
    "telegram": ["org.telegram.messenger"],
    "twitter": ["com.twitter.android"], "x": ["com.twitter.android"],
    "snapchat": ["com.snapchat.android"],
    "netflix": ["com.netflix.mediaclient"],
    "gmail": ["com.google.android.gm"],
    "maps": ["com.google.android.apps.maps"],
    "google maps": ["com.google.android.apps.maps"],
    "photos": ["com.google.android.apps.photos"],
    "gallery": ["com.google.android.apps.photos", "com.sec.android.gallery3d"],
    "play store": ["com.android.vending"],
    "playstore": ["com.android.vending"],
    "calculator": ["com.google.android.calculator", "com.android.calculator2",
                   "com.sec.android.app.popupcalculator", "com.miui.calculator"],
    "clock": ["com.google.android.deskclock", "com.android.deskclock"],
    "contacts": ["com.google.android.contacts", "com.android.contacts"],
    "messages": ["com.google.android.apps.messaging", "com.android.mms"],
    "files": ["com.google.android.apps.nbu.files", "com.android.documentsui"],
    "drive": ["com.google.android.apps.docs"],
    "linkedin": ["com.linkedin.android"],
    "reddit": ["com.reddit.frontpage"],
    "pinterest": ["com.pinterest"],
    "zoom": ["us.zoom.videomeetings"],
    "discord": ["com.discord"],
    "amazon": ["in.amazon.mShop.android.shopping", "com.amazon.mShop.android.shopping"],
    "paytm": ["net.one97.paytm"],
    "phonepe": ["com.phonepe.app"],
    "google pay": ["com.google.android.apps.nbu.paisa.user"],
    "gpay": ["com.google.android.apps.nbu.paisa.user"],
}
ANDROID_INTENTS = {  # name -> intent action
    "camera": "android.media.action.STILL_IMAGE_CAMERA",
    "settings": "android.settings.SETTINGS",
    "wifi": "android.settings.WIFI_SETTINGS",
    "bluetooth": "android.settings.BLUETOOTH_SETTINGS",
    "phone": "android.intent.action.DIAL",
    "dialer": "android.intent.action.DIAL",
}


class AppLauncher:
    def __init__(self, plat):
        self.plat = plat
        self._start_apps = None  # cached Windows Start-menu list
        self._packages = None    # cached Android package list
        self._desktop = None     # cached Linux .desktop entries

    # ---- public entry point ----------------------------------------------
    def open(self, raw_name):
        """Try to open an app. Returns a human-readable result sentence."""
        name = re.sub(r"\b(the|app|application|please)\b", " ", raw_name.lower())
        name = re.sub(r"\s+", " ", name).strip()
        if not name:
            return "Which app would you like me to open?"
        display = name.title()

        # "open google.com" style requests
        if re.fullmatch(r"[\w-]+(\.[\w-]+)+(/\S*)?", name):
            open_url("https://" + name, self.plat)
            return f"Opening {name} in your browser."

        opener = {"windows": self._open_windows, "android": self._open_android,
                  "mac": self._open_mac, "linux": self._open_linux}[self.plat]
        launched = opener(name)
        if launched:
            return f"Opening {display}."

        # ---- fallbacks: web version, then plain Google search ----------------
        if name in WEB_FALLBACKS:
            open_url(WEB_FALLBACKS[name], self.plat)
            return f"I couldn't find {display} installed, so I've opened its website instead."
        open_url(GOOGLE_SEARCH_URL + urllib.parse.quote_plus(name + " app"), self.plat)
        return f"I couldn't find {display} on this device, so I've searched for it in your browser."

    # ---- Windows -----------------------------------------------------------
    def _open_windows(self, name):
        if name in WINDOWS_BUILTIN:  # fixed, trusted dictionary values only
            subprocess.Popen(f'start "" "{WINDOWS_BUILTIN[name]}"', shell=True)
            return True

        # Dynamic Start-menu lookup (classic apps + Store apps)
        apps = self._windows_start_apps()
        if apps:
            match = best_match(name, list(apps))
            if match:
                try:
                    subprocess.Popen(["explorer.exe", f"shell:AppsFolder\\{apps[match]}"])
                    return True
                except OSError:
                    pass

        # Optional second opinion from the AppOpener library
        try:
            from AppOpener import open as app_open

            app_open(name, match_closest=True, output=False, throw_error=True)
            return True
        except Exception:
            return False

    def _windows_start_apps(self):
        if self._start_apps is not None:
            return self._start_apps
        self._start_apps = {}
        ps = ("[Console]::OutputEncoding=[Text.Encoding]::UTF8; "
              "Get-StartApps | ConvertTo-Json -Compress")
        try:
            result = subprocess.run(
                ["powershell", "-NoProfile", "-NonInteractive", "-Command", ps],
                capture_output=True, text=True, encoding="utf-8", timeout=40,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            )
            data = json.loads(result.stdout)
            if isinstance(data, dict):
                data = [data]
            self._start_apps = {a["Name"]: a["AppID"] for a in data if a.get("Name")}
        except Exception:
            pass
        return self._start_apps

    # ---- macOS ---------------------------------------------------------------
    def _open_mac(self, name):
        alias = {"settings": "System Settings", "preferences": "System Settings",
                 "system preferences": "System Settings", "camera": "Photo Booth",
                 "browser": "Safari", "files": "Finder", "text editor": "TextEdit"}
        target = alias.get(name, name)
        apps = {}
        for folder in ("/Applications", "/Applications/Utilities", "/System/Applications",
                       "/System/Applications/Utilities", os.path.expanduser("~/Applications")):
            try:
                for entry in os.listdir(folder):
                    if entry.endswith(".app"):
                        apps[entry[:-4]] = os.path.join(folder, entry)
            except OSError:
                pass
        match = best_match(target, list(apps))
        cmd = ["open", apps[match]] if match else ["open", "-a", target]
        try:
            return subprocess.run(cmd, capture_output=True, timeout=15).returncode == 0
        except (OSError, subprocess.SubprocessError):
            return False

    # ---- Linux ---------------------------------------------------------------
    LINUX_ALIASES = {
        "calculator": ["gnome-calculator", "kcalc", "galculator", "mate-calc", "qalculate-gtk", "xcalc"],
        "files": ["nautilus", "dolphin", "thunar", "nemo", "pcmanfm", "caja"],
        "file manager": ["nautilus", "dolphin", "thunar", "nemo", "pcmanfm", "caja"],
        "terminal": ["gnome-terminal", "konsole", "xfce4-terminal", "x-terminal-emulator", "kitty", "alacritty"],
        "settings": ["gnome-control-center", "systemsettings", "xfce4-settings-manager", "cinnamon-settings"],
        "text editor": ["gnome-text-editor", "gedit", "kate", "mousepad", "xed", "pluma"],
        "notepad": ["gnome-text-editor", "gedit", "kate", "mousepad", "xed", "pluma"],
    }

    def _open_linux(self, name):
        for cmd in self.LINUX_ALIASES.get(name, []):
            if shutil.which(cmd) and self._spawn([cmd]):
                return True
        entries = self._linux_desktop_entries()
        match = best_match(name, list(entries))
        if not match:
            return False
        path = entries[match]
        for cmd in (["gtk-launch", os.path.basename(path)], ["gio", "launch", path]):
            if shutil.which(cmd[0]) and self._spawn(cmd):
                return True
        return False

    @staticmethod
    def _spawn(cmd):
        try:
            p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                 start_new_session=True)
            try:
                return p.wait(timeout=4) == 0
            except subprocess.TimeoutExpired:
                return True  # still running = the app opened
        except OSError:
            return False

    def _linux_desktop_entries(self):
        """Map 'App Name' -> .desktop file path for every installed launcher."""
        if self._desktop is not None:
            return self._desktop
        self._desktop = {}
        dirs = ["/usr/share/applications", "/usr/local/share/applications",
                os.path.expanduser("~/.local/share/applications"),
                "/var/lib/flatpak/exports/share/applications",
                os.path.expanduser("~/.local/share/flatpak/exports/share/applications"),
                "/var/lib/snapd/desktop/applications"]
        for folder in dirs:
            try:
                files = os.listdir(folder)
            except OSError:
                continue
            for fn in files:
                if not fn.endswith(".desktop"):
                    continue
                path, name, hidden, in_entry = os.path.join(folder, fn), None, False, False
                try:
                    with open(path, encoding="utf-8", errors="ignore") as f:
                        for line in f:
                            line = line.strip()
                            if line.startswith("["):
                                in_entry = line == "[Desktop Entry]"
                            elif in_entry and line.startswith("Name=") and name is None:
                                name = line[5:]
                            elif in_entry and line in ("NoDisplay=true", "Hidden=true"):
                                hidden = True
                except OSError:
                    continue
                if name and not hidden:
                    self._desktop[name] = path
        return self._desktop

    # ---- Android -----------------------------------------------------------
    def _open_android(self, name):
        if name in ANDROID_INTENTS:
            if self._android_intent(ANDROID_INTENTS[name]):
                return True
        for pkg in ANDROID_PACKAGES.get(name, []):
            if self._android_package(pkg):
                return True
        # Dynamic lookup across everything installed
        key = name.replace(" ", "")
        if len(key) >= 3:
            matches = [p for p in self._android_installed() if key in p.lower()]
            for pkg in sorted(matches, key=len):
                if self._android_package(pkg):
                    return True
        return False

    @staticmethod
    def _android_package(pkg):
        """Launch by package using monkey, then `am start` as a backup."""
        attempts = [
            ["monkey", "-p", pkg, "-c", "android.intent.category.LAUNCHER", "1"],
            ["am", "start", "--user", "0", "-a", "android.intent.action.MAIN",
             "-c", "android.intent.category.LAUNCHER", "-p", pkg],
        ]
        for cmd in attempts:
            try:
                r = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
            except (OSError, subprocess.SubprocessError):
                continue
            out = (r.stdout + r.stderr).lower()
            if r.returncode == 0 and not any(
                bad in out for bad in ("no activities found", "aborted", "error", "unable to resolve")
            ):
                return True
        return False

    @staticmethod
    def _android_intent(action):
        try:
            r = subprocess.run(["am", "start", "-a", action],
                               capture_output=True, text=True, timeout=15)
            return r.returncode == 0 and "error" not in (r.stdout + r.stderr).lower()
        except (OSError, subprocess.SubprocessError):
            return False

    def _android_installed(self):
        if self._packages is None:
            self._packages = []
            try:
                r = subprocess.run(["pm", "list", "packages"],
                                   capture_output=True, text=True, timeout=20)
                self._packages = [ln.split(":", 1)[1].strip()
                                  for ln in r.stdout.splitlines() if ln.startswith("package:")]
            except (OSError, subprocess.SubprocessError):
                pass
        return self._packages


# =============================================================================
# PERSONALITY
# =============================================================================
JOKES = [
    "I would tell you a UDP joke, but you might not get it.",
    "Why do programmers prefer dark mode? Because light attracts bugs.",
    "I'd tell you a joke about recursion, but first I'd have to tell you a joke about recursion.",
    "There are 10 kinds of people: those who understand binary and those who don't.",
    "I tried to catch some fog earlier. I mist.",
]
SEARCH_LINES = [
    "Pulling that up in your browser now.",
    "On it. Your browser is about to get busy.",
    "Right away. Opening the results while I dig up a summary.",
]
CAPABILITIES = (
    "I can open apps, search the web and read you a summary, bring you today's headlines, "
    "tell you the time, date and day, shut down, restart or sleep your computer (after asking you first), "
    "and switch between voice and text mode. "
    "Try: 'close Chrome', 'close all apps', 'turn off Bluetooth', 'volume up', 'open settings', "
    "'open calculator', 'search for football', 'weather in Pune', 'set a timer for 5 minutes', "
    "'what is 15 percent of 240', 'play music on YouTube', or 'latest news'. Add a Gemini key in Settings and I can chat too."
)


# =============================================================================
# SETTINGS FILE  (the Gemini key lives ONLY here, entered through Settings)
# =============================================================================
CONFIG_DIR = os.path.join(os.path.expanduser("~"), ".jarvis")
CONFIG_PATH = os.path.join(CONFIG_DIR, "config.json")
SEARCH_ENGINES = {"google": "https://www.google.com/search?q=",
                  "duckduckgo": "https://duckduckgo.com/?q=",
                  "bing": "https://www.bing.com/search?q="}
DEFAULT_CONFIG = {
    "gmail_address": "", "gmail_password": "",
    "gemini_key": "", "gemini_model": "gemini-flash-latest",
    "ai_mode": "fallback",            # off | fallback | always
    "ai_style": "short",              # short | normal | detailed
    "ai_persona": "", "ai_memory": 6,
    "questions_open_browser": True, "search_engine": "google",
    "news_count": 5, "units": "metric", "home_city": "",
}


def load_config():
    cfg = dict(DEFAULT_CONFIG)
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            cfg.update({k: data[k] for k in DEFAULT_CONFIG if k in data})
    except (OSError, ValueError):
        pass
    return cfg


def save_config(cfg):
    os.makedirs(CONFIG_DIR, exist_ok=True)
    fd = os.open(CONFIG_PATH, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)  # owner-only on Mac/Linux/Android
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        json.dump(cfg, f, indent=2)


def clean_settings(data, cfg):
    """Validate a settings update coming from the UI. Returns (new_cfg, error_or_None)."""
    out = dict(cfg)
    choices = {"ai_mode": ("off", "fallback", "always"), "ai_style": ("short", "normal", "detailed"),
               "search_engine": tuple(SEARCH_ENGINES), "units": ("metric", "imperial")}
    for k, v in data.items():
        if k in choices:
            if v in choices[k]:
                out[k] = v
        elif k in ("ai_memory", "news_count") and isinstance(v, (int, float)) and not isinstance(v, bool):
            lo, hi = (0, 10) if k == "ai_memory" else (3, 10)
            out[k] = max(lo, min(hi, int(v)))
        elif k == "questions_open_browser" and isinstance(v, bool):
            out[k] = v
        elif k == "home_city" and isinstance(v, str):
            out[k] = re.sub(r"[^\w .,'-]", "", v)[:60].strip()
        elif k == "ai_persona" and isinstance(v, str):
            out[k] = v[:800]
        elif k == "gemini_model" and isinstance(v, str):
            v = v.strip().removeprefix("models/")
            if not re.fullmatch(r"[\w.\-]{3,60}", v):
                return cfg, "That model name has characters I can't use."
            out[k] = v
        elif k == "gmail_address" and isinstance(v, str):
            v = v.strip().lower()
            if v and not re.fullmatch(r"[\w.+-]{1,64}@[\w-]+(?:\.[\w-]+)+", v):
                return cfg, "That doesn't look like a valid email address."
            out[k] = v
        elif k == "gmail_password" and isinstance(v, str):
            v = re.sub(r"\s+", "", v)
            if v and not re.fullmatch(r"[A-Za-z0-9]{8,64}", v):
                return cfg, "An app password is 16 letters, with no symbols."
            out[k] = v
        elif k == "gemini_key" and isinstance(v, str):
            v = v.strip()
            if v and not re.fullmatch(r"[\w\-]{20,120}", v):
                return cfg, "That doesn't look like a Gemini API key (letters, numbers, - and _ only)."
            out[k] = v
    return out, None


def public_config(cfg):
    """What the browser may see. The key itself is never sent back."""
    out = {k: v for k, v in cfg.items() if k != "gemini_key"}
    out["gemini_key_set"] = bool(cfg["gemini_key"])
    out["gemini_key_hint"] = ("..." + cfg["gemini_key"][-4:]) if cfg["gemini_key"] else ""
    out.pop("gmail_password", None)
    out["gmail_password_set"] = bool(cfg["gmail_password"])
    return out


# =============================================================================
# GEMINI (plain urllib, key sent in the x-goog-api-key header, never in the URL)
# =============================================================================
GEMINI_BASE = "https://generativelanguage.googleapis.com/v1beta"


class GeminiError(Exception):
    def __init__(self, message, code=0):
        super().__init__(message)
        self.code = code


def _gemini_request(cfg, path, body=None, timeout=30):
    key = cfg["gemini_key"]
    req = urllib.request.Request(
        GEMINI_BASE + path, data=None if body is None else json.dumps(body).encode("utf-8"),
        headers={"Content-Type": "application/json", "x-goog-api-key": key, "User-Agent": USER_AGENT},
        method="GET" if body is None else "POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        detail = ""
        try:
            detail = json.loads(exc.read().decode("utf-8"))["error"]["message"].replace(key, "***")[:140]
        except Exception:
            pass
        if exc.code in (401, 403) or "API key" in detail:
            raise GeminiError("Google rejected the API key. Check it in Settings, Gemini AI.", exc.code)
        if exc.code == 404:
            raise GeminiError("model-not-found", 404)
        if exc.code == 429:
            raise GeminiError("Gemini's usage limit was reached. Try again in a minute.", 429)
        raise GeminiError(f"Gemini returned an error ({exc.code}). {detail}".strip(), exc.code)
    except (urllib.error.URLError, OSError, ValueError):
        raise GeminiError("I couldn't reach Gemini. Check your internet connection.")


def list_models(cfg):
    data = _gemini_request(cfg, "/models?pageSize=200")
    return [m["name"].split("/", 1)[-1] for m in data.get("models", [])
            if "generateContent" in m.get("supportedGenerationMethods", [])]


def pick_flash(names):
    """Best general-purpose 'flash' model from the list (newest version, stable before preview)."""
    bad = ("lite", "image", "tts", "live", "audio", "embedding", "robotics", "computer", "vision")
    ok = [n for n in names if "flash" in n and not any(b in n for b in bad)]

    def rank(n):
        v = re.search(r"gemini-(\d+(?:\.\d+)?)", n)
        return (-(float(v.group(1)) if v else 0), "preview" in n or "exp" in n, len(n))
    return sorted(ok, key=rank)[0] if ok else None


def gemini_generate(cfg, contents, system, max_tokens=1024):
    body = {"system_instruction": {"parts": [{"text": system}]}, "contents": contents,
            "generationConfig": {"temperature": 0.7, "maxOutputTokens": max_tokens}}
    try:
        data = _gemini_request(cfg, f"/models/{cfg['gemini_model']}:generateContent", body)
    except GeminiError as exc:
        if exc.code != 404:
            raise
        best = pick_flash(list_models(cfg))  # the configured model no longer exists: find a working one
        if not best:
            raise GeminiError("That model isn't available for your key. Choose another in Settings, Gemini AI.")
        cfg["gemini_model"] = best
        save_config(cfg)
        data = _gemini_request(cfg, f"/models/{best}:generateContent", body)
    parts = ((data.get("candidates") or [{}])[0].get("content") or {}).get("parts") or []
    text = " ".join(p.get("text", "") for p in parts if isinstance(p, dict) and not p.get("thought")).strip()
    if not text:
        raise GeminiError("Gemini didn't give an answer to that. Try rephrasing it.")
    return text


def gemini_test(cfg):
    if not cfg["gemini_key"]:
        return {"ok": False, "message": "Paste your API key and press Save first."}
    try:
        reply = gemini_generate(cfg, [{"role": "user", "parts": [{"text": "Reply with one word: ready"}]}],
                                "You are a connection test.", 256)
    except GeminiError as exc:
        return {"ok": False, "message": str(exc)}
    return {"ok": True, "message": f"Connected. {cfg['gemini_model']} answered: {reply[:40]}"}


def gemini_models(cfg):
    if not cfg["gemini_key"]:
        return {"models": [], "error": "Save your API key first."}
    try:
        return {"models": list_models(cfg)}
    except GeminiError as exc:
        return {"models": [], "error": str(exc)}


def ai_system_prompt(cfg, user_name):
    length = {"short": "Answer in one to three short sentences.",
              "normal": "Answer in one short paragraph.",
              "detailed": "Give a thorough but well-organised answer."}[cfg["ai_style"]]
    text = ("You are Jarvis, a polite, natural, slightly witty voice assistant on the user's computer or phone. "
            "Your replies are read aloud, so use plain text only: no markdown, asterisks, bullet symbols or emojis. "
            + length)
    if user_name:
        text += f" The user's name is {user_name}."
    if cfg["ai_persona"]:
        text += " Extra instructions from the user: " + cfg["ai_persona"]
    return text


# =============================================================================
# SKILLS: weather (Open-Meteo, no key), calculator
# =============================================================================
WEATHER_CODES = {0: "clear skies", 1: "mostly clear skies", 2: "partly cloudy skies", 3: "overcast skies",
                 45: "fog", 48: "fog", 51: "light drizzle", 53: "drizzle", 55: "heavy drizzle",
                 56: "freezing drizzle", 57: "freezing drizzle", 61: "light rain", 63: "rain", 65: "heavy rain",
                 66: "freezing rain", 67: "freezing rain", 71: "light snow", 73: "snow", 75: "heavy snow",
                 77: "snow grains", 80: "rain showers", 81: "rain showers", 82: "violent rain showers",
                 85: "snow showers", 86: "snow showers", 95: "a thunderstorm", 96: "a thunderstorm with hail",
                 99: "a thunderstorm with hail"}


def weather_report(city, units):
    geo = http_json("https://geocoding-api.open-meteo.com/v1/search?" + urllib.parse.urlencode(
        {"name": city, "count": 1, "language": "en", "format": "json"}))
    found = (geo or {}).get("results")
    if not found:
        return None
    place = found[0]
    imperial = units == "imperial"
    params = {"latitude": place["latitude"], "longitude": place["longitude"], "timezone": "auto",
              "current": "temperature_2m,apparent_temperature,weather_code,wind_speed_10m",
              "daily": "temperature_2m_max,temperature_2m_min,precipitation_probability_max", "forecast_days": 1}
    if imperial:
        params.update(temperature_unit="fahrenheit", wind_speed_unit="mph")
    data = http_json("https://api.open-meteo.com/v1/forecast?" + urllib.parse.urlencode(params))
    if not data or "current" not in data:
        return None
    cur, day = data["current"], data["daily"]
    deg, spd = ("°F", "mph") if imperial else ("°C", "km/h")
    where = place["name"] + (f", {place['country']}" if place.get("country") else "")
    rain = (day.get("precipitation_probability_max") or [None])[0]
    return (f"In {where} it's {round(cur['temperature_2m'])}{deg}, feels like {round(cur['apparent_temperature'])}, "
            f"with {WEATHER_CODES.get(cur['weather_code'], 'mixed conditions')}. "
            f"Today's high is {round(day['temperature_2m_max'][0])} and the low is {round(day['temperature_2m_min'][0])}."
            + (f" Chance of rain {rain}%." if rain is not None else "")
            + f" Wind {round(cur['wind_speed_10m'])} {spd}.")


_MATH_OPS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
             ast.Div: operator.truediv, ast.Pow: operator.pow, ast.Mod: operator.mod}


def _math_eval(node):
    if isinstance(node, ast.Expression):
        return _math_eval(node.body)
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        value = _math_eval(node.operand)
        return -value if isinstance(node.op, ast.USub) else value
    if isinstance(node, ast.BinOp) and type(node.op) in _MATH_OPS:
        a, b = _math_eval(node.left), _math_eval(node.right)
        if isinstance(node.op, ast.Pow) and (abs(b) > 100 or abs(a) > 1e6):
            raise ValueError("too large")
        return _MATH_OPS[type(node.op)](a, b)
    raise ValueError("not arithmetic")


def try_math(t):
    """'what is 12 times 8', '15% of 240', 'calculate 2 ^ 10' -> reply text, or None."""
    m = re.match(r"^(?:calculate|compute|what(?:'s| is)|whats|how much is)?\s*(.+)$", t)
    e = m.group(1) if m else t
    e = re.sub(r"(\d+(?:\.\d+)?)\s*(?:%|percent) of\s*(\d+(?:\.\d+)?)", r"(\1/100*\2)", e)
    for word, sym in (("multiplied by", "*"), ("times", "*"), ("divided by", "/"), ("over", "/"), ("plus", "+"),
                      ("minus", "-"), ("to the power of", "**"), ("squared", "**2"), ("cubed", "**3")):
        e = re.sub(rf"\b{word}\b", sym, e)
    e = re.sub(r"(?<=\d)\s*[x×]\s*(?=\d)", "*", e).replace("÷", "/").replace("^", "**")
    if not (re.search(r"\d", e) and re.search(r"[-+*/%]", e) and re.fullmatch(r"[\d\s.+\-*/%()]+", e)):
        return None
    try:
        value = _math_eval(ast.parse(e.strip(), mode="eval"))
    except (ValueError, SyntaxError, ZeroDivisionError, OverflowError, RecursionError):
        return None
    value = round(value, 6)
    return f"That comes to {int(value) if float(value).is_integer() else value}."


# =============================================================================
# CLOSING APPS
# =============================================================================
class AppCloser:
    """Politely closes apps (the app may still ask you to save). Never force-kills ordinary apps."""
    # never touched by "close all apps" (desktop, terminals, editors that may be hosting Jarvis)
    KEEP = {
        "windows": {"explorer", "applicationframehost", "textinputhost", "searchhost", "shellexperiencehost",
                    "startmenuexperiencehost", "dwm", "winlogon", "python", "pythonw", "py", "windowsterminal",
                    "cmd", "powershell", "pwsh", "conhost", "openconsole", "code"},
        "mac": {"finder", "terminal", "iterm2", "code", "python", "dock", "systemuiserver"},
        "linux": {"python", "python3", "gnome-shell", "plasmashell", "xfdesktop", "xfce4-panel", "mutter",
                  "gnome-terminal-", "konsole", "xfce4-terminal", "code", "xorg", "kwin_x11", "kwin_wayland"},
    }
    ALIASES = {
        "windows": {"settings": ["systemsettings"], "file explorer": ["explorer"], "files": ["explorer"],
                    "task manager": ["taskmgr"], "command prompt": ["cmd"], "calculator": ["calculatorapp", "calculator"],
                    "word": ["winword"], "powerpoint": ["powerpnt"], "paint": ["mspaint"],
                    "chrome": ["chrome"], "google chrome": ["chrome"], "edge": ["msedge"],
                    "microsoft edge": ["msedge"], "vs code": ["code"], "vscode": ["code"]},
        "mac": {"settings": ["System Settings", "System Preferences"], "preferences": ["System Settings"],
                "browser": ["Safari"], "files": ["Finder"]},
        "linux": {"settings": ["gnome-control-center", "systemsettings", "xfce4-settings-manager", "cinnamon-settings"],
                  "files": ["nautilus", "dolphin", "thunar", "nemo", "pcmanfm"], "calculator": ["gnome-calculator", "kcalc", "galculator"],
                  "terminal": ["gnome-terminal", "konsole", "xfce4-terminal"], "text editor": ["gedit", "kate", "mousepad", "gnome-text-editor"]},
    }

    def __init__(self, plat, launcher, protect_host=False):
        self.plat, self.launcher = plat, launcher
        self.host = set()  # the browser that is showing Jarvis itself: closing it would close Jarvis
        if protect_host and plat != "android":
            exe = find_app_browser()
            if exe:
                base = os.path.basename(exe)
                self.host = {base.lower().removesuffix(".exe"), base.lower()}
                if plat == "mac":
                    self.host.add(exe.split(".app")[0].split("/")[-1].lower())

    def _run(self, cmd, timeout=40):
        flags = {"creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0)} if self.plat == "windows" else {}
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, **flags)
            return r.returncode == 0, r.stdout.strip()
        except (OSError, subprocess.SubprocessError):
            return False, ""

    def _host_msg(self, display):
        return (f"I'm running inside {display}, so closing it would close me too. "
                "Close it yourself, or say 'go to sleep' to close me.")

    # ---- one app -------------------------------------------------------------
    def close(self, name):
        name = re.sub(r"\b(the|app|application|program|please)\b", " ", name.lower())
        name = re.sub(r"\s+", " ", name).strip()
        if len(name) < 2:
            return "Which app should I close?"
        display = name.title()
        if self.plat == "android":
            return self._android_close(name, display)
        tokens = self.ALIASES.get(self.plat, {}).get(name, [name])
        if any(t.lower() in self.host for t in tokens) or name in self.host:
            return self._host_msg(display)
        found = {"windows": self._win_close, "mac": self._mac_close, "linux": self._linux_close}[self.plat](tokens)
        return f"Closing {display}." if found else f"I couldn't find {display} running."

    # ---- everything ------------------------------------------------------------
    def close_all(self):
        if self.plat == "android":
            return ("Android doesn't let one app close others (that needs root). Open the Recents screen "
                    "and swipe them away, or say 'close all apps' again on a rooted device.") \
                if not shutil.which("su") else self._android_close_all()
        count, kept = {"windows": self._win_all, "mac": self._mac_all, "linux": self._linux_all}[self.plat]()
        if count < 0:
            return "I can't list your open windows here. On Linux, install wmctrl (sudo apt install wmctrl) and try again."
        left = " I left your desktop, terminals and the Jarvis window alone." if kept or self.host else ""
        return (f"Asked {count} app(s) to close. Any with unsaved work will ask you to save first." + left) if count \
            else "No other apps are open that I can close." + left

    # ---- Windows ---------------------------------------------------------------
    def _win_procs(self):
        ps = ("$ErrorActionPreference='SilentlyContinue';[Console]::OutputEncoding=[Text.Encoding]::UTF8;"
              "Get-Process | Select-Object Id,ProcessName,MainWindowTitle,@{n='Win';e={$_.MainWindowHandle -ne 0}},"
              "@{n='Path';e={$_.Path}} | ConvertTo-Json -Compress")
        ok, out = self._run(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps])
        try:
            data = json.loads(out)
        except ValueError:
            return []
        return [data] if isinstance(data, dict) else data

    def _win_send(self, graceful, force):
        ids = lambda xs: ",".join(str(int(i)) for i in xs)
        ps = (f"$ErrorActionPreference='SilentlyContinue';foreach($i in @({ids(graceful)})){{$p=Get-Process -Id $i;"
              f"if($p){{[void]$p.CloseMainWindow()}}}};foreach($i in @({ids(force)})){{Stop-Process -Id $i -Force}}")
        self._run(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps])

    def _win_close(self, tokens):
        procs, graceful, force = self._win_procs(), [], []
        toks = [t.lower() for t in tokens]
        matched = [p for p in procs if any(t in (p.get("ProcessName") or "").lower() for t in toks)]
        if not matched:  # fall back to window titles
            matched = [p for p in procs if p.get("Win") and any(t in (p.get("MainWindowTitle") or "").lower() for t in toks)]
        for p in matched:
            path = (p.get("Path") or "").lower()
            if p.get("Win"):
                graceful.append(p["Id"])
            elif "windowsapps" in path or "immersivecontrolpanel" in path:
                force.append(p["Id"])  # Store apps have no save prompts
        if not (graceful or force):
            return False
        self._win_send(graceful, force)
        return True

    def _win_all(self):
        keep = self.KEEP["windows"] | self.host
        ids = [p["Id"] for p in self._win_procs()
               if p.get("Win") and p.get("MainWindowTitle") and (p.get("ProcessName") or "").lower() not in keep
               and p["Id"] != os.getpid()]
        if ids:
            self._win_send(ids, [])
        return len(ids), True

    # ---- macOS -------------------------------------------------------------------
    def _mac_apps(self):
        ok, out = self._run(["osascript", "-e", 'tell application "System Events" to get name of '
                             '(every process whose background only is false)'])
        return [n.strip() for n in out.split(",") if n.strip()] if ok else []

    def _mac_quit(self, app):
        self._run(["osascript", "-e", f'tell application "{app.replace(chr(34), "")}" to quit'])

    def _mac_close(self, tokens):
        apps = self._mac_apps()
        for t in tokens:
            match = best_match(t, apps)
            if match:
                self._mac_quit(match)
                return True
        return False

    def _mac_all(self):
        keep = self.KEEP["mac"] | self.host
        targets = [a for a in self._mac_apps() if a.lower() not in keep]
        for a in targets:
            self._mac_quit(a)
        return len(targets), True

    # ---- Linux ---------------------------------------------------------------------
    def _linux_windows(self):
        """[(window id, pid, process name, title)] from wmctrl, or None if it isn't installed."""
        if not shutil.which("wmctrl"):
            return None
        ok, out = self._run(["wmctrl", "-lp"])
        rows = []
        for line in out.splitlines():
            parts = line.split(None, 4)
            if len(parts) >= 4 and parts[2].isdigit() and parts[2] != "0":
                try:
                    with open(f"/proc/{parts[2]}/comm") as f:
                        comm = f.read().strip().lower()
                except OSError:
                    comm = ""
                rows.append((parts[0], int(parts[2]), comm, (parts[4] if len(parts) > 4 else "").lower()))
        return rows

    def _linux_close(self, tokens):
        toks = [t.lower() for t in tokens]
        rows = self._linux_windows()
        if rows is not None:
            hit = [r for r in rows if any(t in r[2] for t in toks)] or \
                  [r for r in rows if any(t in r[3] for t in toks)]
            for r in hit:
                self._run(["wmctrl", "-ic", r[0]])  # polite close request
            return bool(hit)
        ok, out = self._run(["ps", "-u", str(os.getuid()), "-o", "pid=,comm="])  # no wmctrl: match processes
        pids = [int(l.split(None, 1)[0]) for l in out.splitlines() if l.strip() and len(l.split(None, 1)) == 2
                and any(t.replace(" ", "-") in l.split(None, 1)[1].lower() for t in toks)
                and l.split(None, 1)[1].strip().lower() not in self.KEEP["linux"]]
        for pid in pids:
            try:
                os.kill(pid, signal.SIGTERM)
            except OSError:
                pass
        return bool(pids)

    def _linux_all(self):
        rows = self._linux_windows()
        if rows is None:
            return -1, False
        keep = self.KEEP["linux"] | self.host
        targets = [r for r in rows if r[2] not in keep and not r[2].startswith("gnome-terminal") and r[1] != os.getpid()]
        for r in targets:
            self._run(["wmctrl", "-ic", r[0]])
        return len(targets), True

    # ---- Android -----------------------------------------------------------------
    def _android_package(self, name):
        for pkg in ANDROID_PACKAGES.get(name, []):
            if pkg in self.launcher._android_installed():
                return pkg
        key = name.replace(" ", "")
        matches = [p for p in self.launcher._android_installed() if len(key) >= 3 and key in p.lower()]
        return sorted(matches, key=len)[0] if matches else None

    def _android_close(self, name, display):
        pkg = self._android_package(name)
        if not pkg:
            return f"I couldn't find {display} installed."
        cmd = ["su", "-c", f"am force-stop {pkg}"] if shutil.which("su") else ["am", "force-stop", pkg]
        ok, out = self._run(cmd, 15)
        if ok and "denial" not in out.lower() and "error" not in out.lower():
            return f"Closed {display}."
        return (f"Android doesn't let Termux close other apps ({display}) without root. "
                "Swipe it away in the Recents screen.")

    def _android_close_all(self):
        ok, _ = self._run(["su", "-c", "am kill-all"], 15)
        return "Closed the background apps." if ok else "That needs root and it didn't work."


# =============================================================================
# SYSTEM CONTROLS: Wi-Fi, Bluetooth, volume, airplane mode, battery saver, hotspot
# =============================================================================
PS_AWAIT = r"""
$ErrorActionPreference='Stop'
Add-Type -AssemblyName System.Runtime.WindowsRuntime
$asTaskGeneric = ([System.WindowsRuntimeSystemExtensions].GetMethods() | Where-Object { $_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1' })[0]
Function Await($WinRtTask, $ResultType) { $asTask = $asTaskGeneric.MakeGenericMethod($ResultType); $netTask = $asTask.Invoke($null, @($WinRtTask)); $netTask.Wait(-1) | Out-Null; $netTask.Result }
"""
PS_RADIO = PS_AWAIT + r"""
[Windows.Devices.Radios.Radio,Windows.System.Devices,ContentType=WindowsRuntime] | Out-Null
[Windows.Devices.Radios.RadioAccessStatus,Windows.System.Devices,ContentType=WindowsRuntime] | Out-Null
[Windows.Devices.Radios.RadioState,Windows.System.Devices,ContentType=WindowsRuntime] | Out-Null
Await ([Windows.Devices.Radios.Radio]::RequestAccessAsync()) ([Windows.Devices.Radios.RadioAccessStatus]) | Out-Null
$radios = Await ([Windows.Devices.Radios.Radio]::GetRadiosAsync()) ([System.Collections.Generic.IReadOnlyList[Windows.Devices.Radios.Radio]])
$found = 0
foreach ($r in $radios) { if (@(__KINDS__) -contains [string]$r.Kind) { $found++; Await ($r.SetStateAsync('__STATE__')) ([Windows.Devices.Radios.RadioAccessStatus]) | Out-Null } }
if ($found -eq 0) { Write-Output 'NORADIO' } else { Write-Output 'OK' }
"""
PS_HOTSPOT = PS_AWAIT + r"""
$p = [Windows.Networking.Connectivity.NetworkInformation,Windows.Networking.Connectivity,ContentType=WindowsRuntime]::GetInternetConnectionProfile()
if (-not $p) { Write-Output 'NOCONN'; exit }
$m = [Windows.Networking.NetworkOperators.NetworkOperatorTetheringManager,Windows.Networking.NetworkOperators,ContentType=WindowsRuntime]::CreateFromConnectionProfile($p)
$t = [Windows.Networking.NetworkOperators.NetworkOperatorTetheringOperationResult]
if ('__ACTION__' -eq 'Start') { $r = Await ($m.StartTetheringAsync()) ($t) } else { $r = Await ($m.StopTetheringAsync()) ($t) }
Write-Output ('RESULT ' + $r.Status)
"""
PS_VOLUME = r"""
$ErrorActionPreference='Stop'
Add-Type -TypeDefinition @'
using System.Runtime.InteropServices;
[Guid("5CDF2C82-841E-4546-9722-0CF74078229A"), InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
interface IAudioEndpointVolume { int f(); int g(); int h(); int i(); int SetMasterVolumeLevelScalar(float fLevel, System.Guid pguidEventContext); int j(); int GetMasterVolumeLevelScalar(out float pfLevel); int k(); int l(); int m(); int n(); int SetMute([MarshalAs(UnmanagedType.Bool)] bool bMute, System.Guid pguidEventContext); int GetMute(out bool pbMute); }
[Guid("D666063F-1587-4E43-81F1-B948E807363F"), InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
interface IMMDevice { int Activate(ref System.Guid id, int clsCtx, int activationParams, out IAudioEndpointVolume aev); }
[Guid("A95664D2-9614-4F35-A746-DE8DB63617E6"), InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
interface IMMDeviceEnumerator { int f(); int GetDefaultAudioEndpoint(int dataFlow, int role, out IMMDevice endpoint); }
[ComImport, Guid("BCDE0395-E52F-467C-8E3D-C4579291692E")] class MMDeviceEnumeratorComObject { }
public class Audio {
  static IAudioEndpointVolume Vol() { var e = new MMDeviceEnumeratorComObject() as IMMDeviceEnumerator; IMMDevice d = null; Marshal.ThrowExceptionForHR(e.GetDefaultAudioEndpoint(0, 1, out d)); IAudioEndpointVolume v = null; var id = typeof(IAudioEndpointVolume).GUID; Marshal.ThrowExceptionForHR(d.Activate(ref id, 23, 0, out v)); return v; }
  public static float Volume { get { float v = -1; Marshal.ThrowExceptionForHR(Vol().GetMasterVolumeLevelScalar(out v)); return v; } set { Marshal.ThrowExceptionForHR(Vol().SetMasterVolumeLevelScalar(value, System.Guid.Empty)); } }
  public static bool Mute { get { bool m; Marshal.ThrowExceptionForHR(Vol().GetMute(out m)); return m; } set { Marshal.ThrowExceptionForHR(Vol().SetMute(value, System.Guid.Empty)); } }
}
'@
$v = [Audio]::Volume
switch ('__ACT__') {
  'up'     { [Audio]::Mute = $false; [Audio]::Volume = [Math]::Min(1.0, $v + __N__ / 100.0) }
  'down'   { [Audio]::Volume = [Math]::Max(0.0, $v - __N__ / 100.0) }
  'set'    { [Audio]::Mute = $false; [Audio]::Volume = __N__ / 100.0 }
  'mute'   { [Audio]::Mute = $true }
  'unmute' { [Audio]::Mute = $false }
}
Write-Output ('VOL ' + [Math]::Round([Audio]::Volume * 100))
"""
WIN_SETTINGS_PAGE = {"wifi": "ms-settings:network-wifi", "bluetooth": "ms-settings:bluetooth",
                     "airplane": "ms-settings:network-airplanemode", "battery": "ms-settings:batterysaver",
                     "hotspot": "ms-settings:network-mobilehotspot"}
FEATURE_LABEL = {"wifi": "Wi-Fi", "bluetooth": "Bluetooth", "airplane": "airplane mode",
                 "battery": "battery saver", "hotspot": "the hotspot"}


class SystemControl:
    def __init__(self, plat):
        self.plat = plat
        self.saved_volume = None  # Android: volume before muting

    def _run(self, cmd, timeout=40):
        flags = {"creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0)} if self.plat == "windows" else {}
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, **flags)
            return r.returncode == 0, (r.stdout + r.stderr).strip()
        except (OSError, subprocess.SubprocessError) as exc:
            return False, str(exc)

    def _ps(self, script):
        return self._run(["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass",
                          "-Command", script], 60)

    # ---------------------------------------------------------------- toggles
    def toggle(self, feature, on):
        label, word = FEATURE_LABEL[feature], "on" if on else "off"
        handler = {"windows": self._win_toggle, "mac": self._mac_toggle,
                   "linux": self._linux_toggle, "android": self._android_toggle}[self.plat]
        return handler(feature, on, label, word)

    def _win_toggle(self, feature, on, label, word):
        state = ("Off" if on else "On") if feature == "airplane" else ("On" if on else "Off")  # airplane ON = radios off
        out = ""
        if feature in ("wifi", "bluetooth", "airplane"):
            kinds = {"wifi": "'WiFi'", "bluetooth": "'Bluetooth'",
                     "airplane": "'WiFi','Bluetooth','MobileBroadband'"}[feature]
            ok, out = self._ps(PS_RADIO.replace("__KINDS__", kinds).replace("__STATE__", state))
            if "NORADIO" in out:
                return f"I couldn't find {label} hardware on this PC."
            done = "OK" in out
            note = " (that switches off Wi-Fi, Bluetooth and mobile data)" if feature == "airplane" else ""
        elif feature == "hotspot":
            ok, out = self._ps(PS_HOTSPOT.replace("__ACTION__", "Start" if on else "Stop"))
            if "NOCONN" in out:
                return "The hotspot needs an internet connection to share, and I can't see one."
            done, note = "RESULT Success" in out, ""
        else:  # battery saver
            val = "100" if on else "0"
            a, _ = self._run(["powercfg", "/setdcvalueindex", "SCHEME_CURRENT", "SUB_ENERGYSAVER", "ESBATTTHRESHOLD", val])
            b, _ = self._run(["powercfg", "/setactive", "SCHEME_CURRENT"])
            done = a and b
            note = " It applies while you're running on battery." if on else ""
        if done:
            return f"{label.capitalize() if label != 'the hotspot' else 'The hotspot'} is now {word}.{note}".replace("..", ".")
        try:
            os.startfile(WIN_SETTINGS_PAGE[feature])
        except (OSError, AttributeError):
            pass
        return (f"Windows wouldn't let me switch {label} {word} from here, so I've opened its settings page. "
                + (f"The hotspot also needs to be set up there once first." if feature == "hotspot" else ""))

    def _mac_wifi_device(self):
        ok, out = self._run(["networksetup", "-listallhardwareports"])
        m = re.search(r"Hardware Port: (?:Wi-Fi|AirPort)\s*\nDevice: (\w+)", out)
        return m.group(1) if m else "en0"

    def _mac_toggle(self, feature, on, label, word):
        w = "on" if on else "off"
        if feature == "wifi":
            ok, _ = self._run(["networksetup", "-setairportpower", self._mac_wifi_device(), w])
            return f"Wi-Fi is now {word}." if ok else "macOS wouldn't let me change Wi-Fi from here."
        if feature in ("bluetooth", "airplane"):
            if not shutil.which("blueutil"):
                return "For Bluetooth I need a small free tool. Run: brew install blueutil, then ask me again."
            radio = (not on) if feature == "airplane" else on  # airplane ON = radios off
            ok, _ = self._run(["blueutil", "--power", "1" if radio else "0"])
            if feature == "airplane":
                ok2, _ = self._run(["networksetup", "-setairportpower", self._mac_wifi_device(), "on" if radio else "off"])
                ok = ok and ok2
                return f"Airplane mode {word}: Wi-Fi and Bluetooth are {word}." if ok else "I couldn't switch both radios."
            return f"Bluetooth is now {word}." if ok else "I couldn't change Bluetooth."
        if feature == "battery":
            script = f'do shell script "pmset -a lowpowermode {1 if on else 0}" with administrator privileges'
            ok, _ = self._run(["osascript", "-e", script], 90)
            return f"Low power mode is now {word}." if ok else "Low power mode needs your administrator password, and it wasn't entered."
        self._run(["open", "x-apple.systempreferences:com.apple.Sharing-Settings.extension"])
        return "macOS doesn't let apps start Internet Sharing, so I've opened the Sharing settings for you."

    def _linux_toggle(self, feature, on, label, word):
        w = "on" if on else "off"
        has = shutil.which
        if feature == "wifi":
            if has("nmcli"):
                ok, _ = self._run(["nmcli", "radio", "wifi", w])
            elif has("rfkill"):
                ok, _ = self._run(["rfkill", "unblock" if on else "block", "wifi"])
            else:
                return "I need nmcli (NetworkManager) or rfkill to control Wi-Fi."
            return f"Wi-Fi is now {word}." if ok else "I couldn't change Wi-Fi. Your account may not have permission."
        if feature in ("bluetooth", "airplane"):
            radio = (not on) if feature == "airplane" else on  # airplane ON = radios off
            if feature == "airplane" and has("nmcli"):
                self._run(["nmcli", "radio", "all", "on" if radio else "off"])
            if has("bluetoothctl"):
                ok, _ = self._run(["bluetoothctl", "power", "on" if radio else "off"])
            elif has("rfkill"):
                ok, _ = self._run(["rfkill", "unblock" if radio else "block", "bluetooth"])
            else:
                return "I need bluetoothctl or rfkill to control Bluetooth."
            if feature == "airplane":
                return f"Airplane mode is now {word}." if ok else "I couldn't switch everything."
            return f"Bluetooth is now {word}." if ok else "I couldn't change Bluetooth. Your account may not have permission."
        if feature == "battery":
            if not has("powerprofilesctl"):
                return "I need power-profiles-daemon (powerprofilesctl) for battery saver."
            ok, _ = self._run(["powerprofilesctl", "set", "power-saver" if on else "balanced"])
            return f"Battery saver is now {word}." if ok else "I couldn't change the power profile."
        if not has("nmcli"):
            return "I need nmcli (NetworkManager) for the hotspot."
        if not on:
            ok, _ = self._run(["nmcli", "connection", "down", "Hotspot"])
            return "The hotspot is now off." if ok else "I couldn't stop the hotspot, or it wasn't running."
        ok, out = self._run(["nmcli", "-t", "-f", "DEVICE,TYPE", "device"])
        dev = next((l.split(":")[0] for l in out.splitlines() if l.endswith(":wifi")), None)
        if not dev:
            return "I couldn't find a Wi-Fi adapter to use for a hotspot."
        ok, out = self._run(["nmcli", "device", "wifi", "hotspot", "ifname", dev])
        return ("The hotspot is on. Its name and password are in your network settings. "
                "Note that this Wi-Fi adapter can't also stay connected to Wi-Fi.") if ok else \
               "I couldn't start the hotspot. Your adapter may not support it."

    def _android_toggle(self, feature, on, label, word):
        root = {"wifi": ("svc wifi enable", "svc wifi disable"),
                "bluetooth": ("svc bluetooth enable", "svc bluetooth disable"),
                "airplane": ("cmd connectivity airplane-mode enable", "cmd connectivity airplane-mode disable"),
                "battery": ("settings put global low_power 1", "settings put global low_power 0")}.get(feature)
        if root and shutil.which("su"):
            ok, _ = self._run(["su", "-c", root[0] if on else root[1]], 20)
            if ok:
                return f"{label.capitalize()} is now {word}."
        page = {"wifi": "android.settings.WIFI_SETTINGS", "bluetooth": "android.settings.BLUETOOTH_SETTINGS",
                "airplane": "android.settings.AIRPLANE_MODE_SETTINGS", "battery": "android.settings.BATTERY_SAVER_SETTINGS",
                "hotspot": "android.settings.WIRELESS_SETTINGS"}[feature]
        self._run(["am", "start", "-a", page], 15)
        return (f"Android doesn't let apps flip {label} by themselves, so I've opened its settings. "
                f"One tap to switch it {word}.")

    # ----------------------------------------------------------------- volume
    def volume(self, action, amount=10):
        amount = max(1, min(100, int(amount)))
        try:
            return {"windows": self._win_volume, "mac": self._mac_volume, "linux": self._linux_volume,
                    "android": self._android_volume}[self.plat](action, amount)
        except Exception:
            return "I couldn't change the volume on this device."

    def _win_volume(self, action, n):
        ok, out = self._ps(PS_VOLUME.replace("__ACT__", action).replace("__N__", str(n)))
        m = re.search(r"VOL (\d+)", out)
        if ok and m:
            return {"mute": "Muted.", "unmute": f"Sound is back on at {m.group(1)} percent."}.get(
                action, f"Volume is now {m.group(1)} percent.")
        if action in ("up", "down"):  # fallback: keyboard volume keys (each press is 2 percent)
            key = 175 if action == "up" else 174
            ok, _ = self._ps(f"$w=New-Object -ComObject WScript.Shell;1..{max(1, n // 2)}|ForEach-Object{{$w.SendKeys([char]{key})}}")
            if ok:
                return f"Volume {action}."
        return "Windows wouldn't let me change the volume from here."

    def _mac_volume(self, action, n):
        def osa(script):
            ok, out = self._run(["osascript", "-e", script])
            return out if ok else None
        cur = int(osa("output volume of (get volume settings)") or 0)
        if action == "mute":
            osa("set volume output muted true"); return "Muted."
        if action == "unmute":
            osa("set volume output muted false"); return "Sound is back on."
        new = {"up": cur + n, "down": cur - n, "set": n}[action]
        new = max(0, min(100, new))
        osa("set volume output muted false")
        osa(f"set volume output volume {new}")
        return f"Volume is now {new} percent."

    def _linux_volume(self, action, n):
        has = shutil.which
        if has("wpctl"):
            sink = "@DEFAULT_AUDIO_SINK@"
            cmds = {"up": ["wpctl", "set-volume", "-l", "1.0", sink, f"{n}%+"], "down": ["wpctl", "set-volume", sink, f"{n}%-"],
                    "set": ["wpctl", "set-volume", sink, f"{n}%"], "mute": ["wpctl", "set-mute", sink, "1"],
                    "unmute": ["wpctl", "set-mute", sink, "0"]}
        elif has("pactl"):
            sink = "@DEFAULT_SINK@"
            cmds = {"up": ["pactl", "set-sink-volume", sink, f"+{n}%"], "down": ["pactl", "set-sink-volume", sink, f"-{n}%"],
                    "set": ["pactl", "set-sink-volume", sink, f"{n}%"], "mute": ["pactl", "set-sink-mute", sink, "1"],
                    "unmute": ["pactl", "set-sink-mute", sink, "0"]}
        elif has("amixer"):
            cmds = {"up": ["amixer", "-q", "sset", "Master", f"{n}%+"], "down": ["amixer", "-q", "sset", "Master", f"{n}%-"],
                    "set": ["amixer", "-q", "sset", "Master", f"{n}%"], "mute": ["amixer", "-q", "sset", "Master", "mute"],
                    "unmute": ["amixer", "-q", "sset", "Master", "unmute"]}
        else:
            return "I need wpctl, pactl or amixer to control the volume."
        if action in ("up", "set") and has("wpctl"):
            self._run(["wpctl", "set-mute", "@DEFAULT_AUDIO_SINK@", "0"])
        ok, _ = self._run(cmds[action])
        if not ok:
            return "I couldn't change the volume."
        return {"mute": "Muted.", "unmute": "Sound is back on.", "up": f"Volume up {n} percent.",
                "down": f"Volume down {n} percent.", "set": f"Volume set to {n} percent."}[action]

    def _android_volume(self, action, n):
        if not shutil.which("termux-volume"):
            return "I need the Termux:API tools for volume. Run: pkg install termux-api"
        ok, out = self._run(["termux-volume"], 15)
        music = next((x for x in json.loads(out) if x.get("stream") == "music"), None) if ok else None
        if not music:
            return "I couldn't read the phone's volume."
        cur, top = music["volume"], max(1, music["max_volume"])
        step = max(1, round(top * n / 100))
        if action == "mute":
            self.saved_volume = cur or self.saved_volume
            new = 0
        elif action == "unmute":
            new = self.saved_volume or top // 2
        else:
            new = {"up": cur + step, "down": cur - step, "set": round(top * n / 100)}[action]
        new = max(0, min(top, new))
        self._run(["termux-volume", "music", str(new)], 15)
        return "Muted." if new == 0 else f"Volume is now {round(100 * new / top)} percent."


# =============================================================================
# COMPUTER POWER CONTROL (shutdown / restart / sleep)
# =============================================================================
class PowerControl:
    """Schedules a power action a few seconds ahead so it can still be cancelled."""
    DELAY = 10  # seconds the user has to say "cancel" (sleep uses 3)

    def __init__(self, plat):
        self.plat = plat
        self.proc = None
        self.scheduled = None  # (action, time it will fire)

    def active(self):
        return bool(self.scheduled and time.time() < self.scheduled[1])

    def _unix_command(self, action):
        if self.plat == "mac":
            if action == "sleep":
                return ["pmset", "sleepnow"]
            verb = "shut down" if action == "shutdown" else "restart"
            return ["osascript", "-e", f'tell application "System Events" to {verb}']
        return ["systemctl", {"shutdown": "poweroff", "restart": "reboot", "sleep": "suspend"}[action]]

    def run(self, action):
        """Schedule the action. Returns (ok, message to say)."""
        delay = 3 if action == "sleep" else self.DELAY
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            if self.plat == "windows":
                if action == "sleep":
                    cmd = (f"ping -n {delay + 1} 127.0.0.1 >nul & "
                           "rundll32.exe powrprof.dll,SetSuspendState 0,1,0")
                    self.proc = subprocess.Popen(cmd, shell=True, creationflags=flags)
                else:
                    flag = "/s" if action == "shutdown" else "/r"
                    subprocess.run(["shutdown", flag, "/t", str(delay)], check=True,
                                   capture_output=True, creationflags=flags)
            else:
                cmd = self._unix_command(action)
                if not shutil.which(cmd[0]):
                    return False, f"I can't do that here: '{cmd[0]}' isn't available on this system."
                line = f"sleep {delay}; exec " + " ".join(shlex.quote(c) for c in cmd)
                self.proc = subprocess.Popen(["sh", "-c", line], start_new_session=True,
                                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except (OSError, subprocess.SubprocessError) as exc:
            return False, f"I couldn't do that: {exc}"
        self.scheduled = (action, time.time() + delay)
        text = {"shutdown": "Shutting down", "restart": "Restarting", "sleep": "Putting the computer to sleep"}[action]
        return True, f"{text} in {delay} seconds. Say 'cancel' to stop me."

    def cancel(self):
        """Abort a scheduled action. Returns True if something was cancelled."""
        if not self.active():
            self.scheduled = None
            return False
        action = self.scheduled[0]
        self.scheduled = None
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            if self.plat == "windows":
                if action != "sleep":
                    subprocess.run(["shutdown", "/a"], capture_output=True, creationflags=flags)
                if self.proc:
                    subprocess.run(["taskkill", "/F", "/T", "/PID", str(self.proc.pid)],
                                   capture_output=True, creationflags=flags)
            elif self.proc:
                os.killpg(self.proc.pid, signal.SIGTERM)
        except (OSError, subprocess.SubprocessError):
            return False
        self.proc = None
        return True


# =============================================================================
# THE ASSISTANT
# =============================================================================
# ---------------------------------------------------------------------------
# GMAIL (read, search, send) - IMAP/SMTP with an app password, standard library only
# ---------------------------------------------------------------------------
class MailError(Exception):
    pass


def _decoded(value):
    try:
        return str(make_header(decode_header(value or "")))
    except Exception:
        return value or ""


def fix_spoken_email(t):
    """'bob at gmail dot com' -> 'bob@gmail.com' (speech recognition writes addresses as words)."""
    t = re.sub(r"(\w)\s+at\s+(\w+)\s+dot\s+(\w+)", r"\1@\2.\3", t)
    return re.sub(r"(@[\w.]+)\s+dot\s+(\w+)", r"\1.\2", t)


class Gmail:
    def __init__(self, cfg):
        self.cfg = cfg

    def ready(self):
        return bool(self.cfg["gmail_address"] and self.cfg["gmail_password"])

    def _login(self):
        try:
            box = imaplib.IMAP4_SSL("imap.gmail.com", 993, timeout=20)
            box.login(self.cfg["gmail_address"], self.cfg["gmail_password"])
            return box
        except imaplib.IMAP4.error:
            raise MailError("Gmail rejected the login. Check the address and the app password.")
        except OSError:
            raise MailError("I couldn't reach Gmail. Check your internet connection.")

    def find(self, query=None, limit=3):
        """Newest first. No query = unread mail. Returns (total, [{id, from, subject}])."""
        box = self._login()
        try:
            box.select("INBOX", readonly=True)
            if query:
                typ, data = box.search(None, "X-GM-RAW", '"' + query.replace('"', "") + '"')
            else:
                typ, data = box.search(None, "UNSEEN")
            ids = data[0].split() if typ == "OK" and data and data[0] else []
            found = []
            for i in ids[-limit:][::-1]:
                typ, parts = box.fetch(i, "(BODY.PEEK[HEADER.FIELDS (FROM SUBJECT)])")
                if typ == "OK" and parts and isinstance(parts[0], tuple):
                    msg = email.message_from_bytes(parts[0][1])
                    name, addr = parseaddr(_decoded(msg["From"]))
                    found.append({"id": i, "from": name or addr, "subject": _decoded(msg["Subject"]) or "no subject"})
            return len(ids), found
        finally:
            try:
                box.logout()
            except Exception:
                pass

    def body(self, msg_id, limit=800):
        box = self._login()
        try:
            box.select("INBOX", readonly=True)
            typ, parts = box.fetch(msg_id, "(BODY.PEEK[])")
            msg = email.message_from_bytes(parts[0][1])
            for part in msg.walk():
                if part.get_content_type() == "text/plain" and not part.get_filename():
                    raw = part.get_payload(decode=True) or b""
                    text = raw.decode(part.get_content_charset() or "utf-8", "replace")
                    return re.sub(r"\s+", " ", text).strip()[:limit]
            return ""
        finally:
            try:
                box.logout()
            except Exception:
                pass

    def send(self, to, subject, body):
        msg = EmailMessage()
        msg["From"], msg["To"], msg["Subject"] = self.cfg["gmail_address"], to, subject
        msg.set_content(body)
        try:
            with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=20) as smtp:
                smtp.login(self.cfg["gmail_address"], self.cfg["gmail_password"])
                smtp.send_message(msg)
        except smtplib.SMTPAuthenticationError:
            raise MailError("Gmail rejected the login. Check the address and the app password.")
        except (smtplib.SMTPException, OSError):
            raise MailError("I couldn't send that email.")


class Jarvis:
    def __init__(self, plat, hud=False):
        self.plat = plat
        self.web = None  # list of replies when running behind the HUD
        self.user_name = ""  # set from the HUD "Account" panel
        # In HUD mode the browser handles speech, so no local voice engine is needed.
        self.voice = None if hud else (TermuxVoice() if plat == "android" else DesktopVoice())
        self.launcher = AppLauncher(plat)
        self.power = PowerControl(plat)
        self.closer = AppCloser(plat, self.launcher, protect_host=hud)
        self.sysctl = SystemControl(plat)
        self.cfg = load_config()  # Settings: Gemini key etc.
        self.history = []         # recent turns, used as Gemini memory
        self.actions = []         # things for the HUD to do (timers)
        self.pending = None  # (action, time asked) while waiting for "yes"
        self.mail_draft = None
        self.mode = "text"
        self.speak_enabled = False
        self.silent_misses = 0

    # ---- output ------------------------------------------------------------
    def say(self, text, spoken=None, private=False):
        """Print a reply and, when enabled, speak it (optionally a shorter version)."""
        if self.web is not None:  # HUD mode: collect replies for the browser
            self.web.append({"text": text, "spoken": spoken or text, "private": private})
            return
        print(f"\n{ASSISTANT_NAME}: {text}\n")
        if self.speak_enabled:
            self.voice.speak(spoken or text)

    # ---- modes -------------------------------------------------------------
    def set_mode(self, mode, announce=True):
        if self.web is not None:  # HUD: the browser owns the microphone
            self.mode, self.speak_enabled = mode, mode == "voice"
            if announce:
                self.say("Voice mode engaged. I'm all ears." if mode == "voice"
                         else "Text mode on. Type away.")
            return
        if mode == "voice":
            if not self.voice.init_input():
                self.mode, self.speak_enabled = "text", False
                if announce:
                    self.say("Voice input isn't available right now, so I'll stay in text mode. "
                             "Check the setup notes for your platform.")
                return
            self.mode, self.speak_enabled = "voice", True
            if announce:
                self.say("Voice mode engaged. I'm all ears.")
        else:
            self.mode, self.speak_enabled = "text", False
            if announce:
                self.say("Text mode on. Type away. Say 'unmute' if you'd like me to speak replies.")

    def choose_startup_mode(self):
        print("=" * 56)
        print(f"  {ASSISTANT_NAME.upper()} - your free personal assistant")
        print("=" * 56)
        print("  [1] Voice mode  (talk to me, I talk back)")
        print("  [2] Text mode   (type to me)")
        while True:
            choice = input("Choose 1 or 2: ").strip().lower()
            if choice in ("1", "voice", "v"):
                self.set_mode("voice", announce=False)
                return
            if choice in ("2", "text", "t"):
                self.set_mode("text", announce=False)
                return
            print("Please enter 1 or 2.")

    # ---- input -------------------------------------------------------------
    def get_input(self):
        if self.mode == "text":
            return input("You: ").strip()
        try:
            heard = self.voice.listen()
        except VoiceError as exc:
            self.say(f"{exc} Switching to text mode.")
            self.set_mode("text", announce=False)
            return None
        if not heard:
            self.silent_misses += 1
            if self.silent_misses % 4 == 0:
                self.say("I'm not catching anything. Say 'switch to text' if the microphone is being shy.")
            return None
        self.silent_misses = 0
        print(f"You (voice): {heard}")
        return heard

    # ---- main loop ---------------------------------------------------------
    def run(self):
        self.choose_startup_mode()
        hour = datetime.now().hour
        part = "morning" if hour < 12 else "afternoon" if hour < 18 else "evening"
        self.say(f"Good {part}. {ASSISTANT_NAME} online and fully operational. "
                 "How may I help? Say 'help' to hear what I can do.")
        try:
            while True:
                text = self.get_input()
                if not text:
                    continue
                if not self.handle(text):
                    break
        except (KeyboardInterrupt, EOFError):
            print()
        self.say("Powering down. Do call if you need me.")

    # ---- command router ----------------------------------------------------
    def handle(self, raw):
        """Process one command. Returns False when Jarvis should exit."""
        t = normalize(raw)
        if not t:
            self.say("Yes? I'm listening.")
            return True
        words = t.split()

        # 0. Waiting for a yes/no after a shutdown or restart request
        if self.pending:
            action, asked = self.pending
            self.pending = None
            if time.time() - asked < 30:
                if re.fullmatch(r"(?:yes|yeah|yep|yup|confirm|confirmed|do it|go ahead|proceed|affirmative)"
                                r"(?: please)?", t):
                    return self._confirmed(action)
                if re.fullmatch(r"(?:no|nope|cancel|stop|never ?mind|don'?t|abort|no thanks)", t):
                    self.say("Understood. Standing down.")
                    return True
        if self.power.active() and re.fullmatch(
                r"(?:please )?(?:cancel|stop|abort|wait|never ?mind)(?: (?:it|that|the .*))?", t):
            self._handle_power("cancel")
            return True

        # 1. Exit
        if re.fullmatch(r"(?:please )?(exit|quit|bye|goodbye|good bye|go to sleep|"
                        r"close|close (?:jarvis|yourself|this (?:app|window))|quit jarvis|"
                        r"sleep|stop|that'?s all|that is all|see you|see you later)", t):
            return False

        # 1b. Close apps, Wi-Fi, Bluetooth, volume, airplane mode, battery saver, hotspot
        if self._system_command(t):
            return True

        # 2. Mode switching and speech toggles
        if re.search(r"\b(?:switch|change|go)(?: over)? to (?:the )?(?:text|typing|keyboard)\b"
                     r"|\btext mode\b|\bstart typing\b", t):
            self.set_mode("text")
            return True
        if re.search(r"\b(?:switch|change|go)(?: over)? to (?:the )?(?:voice|speech|talking|microphone)\b"
                     r"|\bvoice mode\b", t):
            self.set_mode("voice")
            return True
        if re.search(r"\b(unmute|speak replies|read (?:it )?aloud|turn on (?:the )?voice)\b", t):
            self.speak_enabled = True
            self.say("Voice replies enabled.")
            return True
        if re.search(r"\b(mute|be quiet|stop talking|silence)\b", t):
            self.say("Muted. I'll keep my thoughts on screen.")
            self.speak_enabled = False
            return True

        # 2b. Computer power: shutdown / restart (asks first) and sleep
        action = self._power_request(t)
        if action:
            self._handle_power(action)
            return True

        # 2b2. Gmail
        if self._mail_command(t):
            return True

        # 2c. Built-in skills (calculator, weather, timer, YouTube)
        if self._skills(t):
            return True

        # 3. Small talk
        if self._small_talk(t, words):
            return True

        # 4. News (before date/time because "today's news" contains "today")
        if re.search(r"\b(news|headlines)\b", t) and not re.search(r"\b(about|on|regarding|of)\b", t):
            self.do_news()
            return True

        # 5. Time / date / day
        if self._time_date_day(t):
            return True

        # 6. Open an app or website
        m = re.match(r"^(?:please )?(?:open|launch|start|run)\s+(.+)$", t)
        if m:
            self.say(self.launcher.open(m.group(1)))
            return True

        # 7. Explicit search: "search for X", "search X", "google X", "look up X"
        if re.fullmatch(r"(?:please )?(?:search|google|look up|lookup)(?: for)?", t):
            self.say("What would you like me to search for?")
            return True
        m = re.match(r"^(?:please )?(?:search(?: google| the web| online)?(?: for)?|google|look up|lookup)\s+(.+)$", t)
        if m:
            self.do_search(m.group(1).strip())
            return True

        # 8. A genuine question ("who is...", "what is...", "how to...") -> browser + summary
        if len(words) >= 2 and re.match(
                r"^(who|whom|whose|what|what's|whats|when|where|why|how|which|explain|define|"
                r"describe|tell me about|meaning of)\b", t):
            self.do_search(t, explicit=False)
            return True

        # 9. Anything else: do NOT open the browser
        if re.fullmatch(r"(?:o+h+|a+h+|u+h+|u+m+|h+m+|e+h+|ok|okay|yeah|yes|no|huh|hey|wow|oh yeah|oh okay)", t):
            self.say(random.choice(["I'm here whenever you need me.", "Standing by.", "Yes? I'm listening."]))
        else:
            answer = self.ask_ai(t) if len(t) >= 4 else None  # Gemini chats if a key is saved
            if answer:
                self.say(answer)
            elif answer is None:
                self.say(random.choice([
                    "I'm not sure what you mean by that. Try 'open Chrome' or 'search for' followed by a topic.",
                    "That one got past me. You can ask a question, say 'open' and an app name, or 'search for' something.",
                ]))
        return True

    # ---- close apps and system controls --------------------------------------
    FEATURES = (("wifi", r"\bwi-?\s?fi\b|\bwlan\b|\bwireless\b"), ("bluetooth", r"\bblue\s?tooth\b"),
                ("airplane", r"\bair\s?plane\b|\baeroplane\b|\bflight mode\b"),
                ("battery", r"\bbattery (?:saver|saving)\b|\bpower saver\b|\blow power mode\b|\benergy saver\b"),
                ("hotspot", r"\bhot\s?spot\b|\btethering\b|\binternet sharing\b"))
    DEVICE_WORDS = r"\b(?:volume|sound|audio|speakers?|computer|pc|laptop|system|phone|everything)\b"

    def _confirmed(self, action):
        if action == "sendmail":
            to, subject, body = self.mail_draft
            try:
                Gmail(self.cfg).send(to, subject, body)
                self.say(f"Email sent to {to}.", private=True)
            except MailError as exc:
                self.say(str(exc))
            return True
        if action == "closeall":
            self.say(self.closer.close_all())
            return True
        return self._power_do(action)

    def _system_command(self, t):
        if re.match(r"^(how|what|why|when|where|who|which|can|does|is|explain|tell me)\b", t):
            return False  # a question, not a command
        m = re.match(r"^(?:please )?(?:close|quit|kill)\s+(.+)$", t)
        if m:
            target = m.group(1).strip()
            if re.fullmatch(r"(?:(?:all|every)(?: (?:of )?(?:the|my))?(?: (?:open|running))?"
                            r"(?: (?:apps?|applications?|programs?|windows))?|everything)", target):
                self.pending = ("closeall", time.time())
                self.say("Close all open apps? Anything with unsaved work will ask you to save first. "
                         "Say or type 'yes' to confirm, or 'no' to cancel.")
            else:
                self.say(self.closer.close(target))
            return True

        # volume
        has_on, has_off = re.search(r"\b(?:on|enable|unmute)\b", t), re.search(r"\b(?:off|disable|mute)\b", t)
        amount = re.search(r"\b(\d{1,3})\b", t)
        n = int(amount.group(1)) if amount else 10
        action = None
        if re.search(r"\b(?:max(?:imum)?|full) (?:volume|sound)\b|\b(?:volume|sound) (?:to )?(?:max|full)\b", t):
            action, n = "set", 100
        elif re.search(r"\b(?:set|change|put)?\s*(?:the )?(?:volume|sound)(?: level)?(?: to| at)?\s+\d{1,3}\b", t):
            action = "set"
        elif re.search(r"\b(?:volume|sound) up\b|\b(?:turn|pump|crank) up(?: the)? (?:volume|sound)\b|"
                       r"\b(?:increase|raise)(?: the)? (?:volume|sound)\b|\blouder\b", t):
            action = "up"
        elif re.search(r"\b(?:volume|sound) down\b|\bturn down(?: the)? (?:volume|sound)\b|"
                       r"\b(?:decrease|lower|reduce)(?: the)? (?:volume|sound)\b|\bquieter\b|\bsofter\b", t):
            action = "down"
        elif re.search(r"\bunmute\b", t) and re.search(self.DEVICE_WORDS, t):
            action = "unmute"
        elif re.search(r"\bmute\b", t) and re.search(self.DEVICE_WORDS, t):
            action = "mute"
        elif re.search(r"\b(?:volume|sound|audio)\b", t) and (has_on or has_off) and not (has_on and has_off):
            action = "unmute" if has_on else "mute"
        if action:
            self.say(self.sysctl.volume(action, n))
            return True

        # on/off features
        feats = [k for k, pat in self.FEATURES if re.search(pat, t)]
        if feats:
            on, off = re.search(r"\b(?:on|enable|enabled|activate|start)\b", t), \
                      re.search(r"\b(?:off|disable|disabled|deactivate|stop)\b", t)
            if bool(on) != bool(off):
                for key in feats:
                    self.say(self.sysctl.toggle(key, bool(on)))
                return True
            if re.search(r"\b(?:turn|switch|toggle|set)\b", t):
                self.say(f"Should I turn {FEATURE_LABEL[feats[0]]} on or off?")
                return True
        return False

    # ---- computer power ----------------------------------------------------
    @staticmethod
    def _power_request(t):
        """Return 'shutdown' / 'restart' / 'sleep' / 'cancel' if t asks for it, else None."""
        if re.match(r"^(how|what|why|when|where|who|which|can|does|is|explain|tell me)\b", t):
            return None  # a question ABOUT shutting down, not a command
        target = r"\b(?:pc|computer|laptop|system|machine|windows|macbook|mac)\b"
        has_target = re.search(target, t) is not None
        if re.search(r"\b(?:cancel|abort)\b.*\b(?:shut ?down|restart|reboot|sleep)\b", t):
            return "cancel"
        if re.search(r"\b(?:shut ?down|power off|turn off)\b", t) and (
                has_target or re.fullmatch(r"(?:please )?(?:shut ?down|power off)(?: now)?", t)):
            return "shutdown"
        if re.search(r"\b(?:restart|reboot)\b", t) and (
                has_target or re.fullmatch(r"(?:please )?(?:restart|reboot)(?: now)?", t)):
            return "restart"
        if re.search(r"\b(?:sleep|hibernate|suspend)\b", t) and has_target:
            return "sleep"
        return None

    def _handle_power(self, action):
        if action == "cancel":
            self.say("Cancelled. Your computer is staying on." if self.power.cancel()
                     else "Nothing is scheduled right now.")
        elif self.plat == "android":
            self.say("Android doesn't let apps power off, restart or sleep the phone without root "
                     "access, so that one is beyond me.")
        elif action == "sleep":
            self._power_do("sleep")
        else:
            self.pending = (action, time.time())
            label = "shut down" if action == "shutdown" else "restart"
            self.say(f"Are you sure you want me to {label} the computer? "
                     "Say or type 'yes' to confirm, or 'no' to cancel.")

    def _power_do(self, action):
        ok, message = self.power.run(action)
        self.say(message)
        return True

    # ---- command implementations ------------------------------------------
    def _small_talk(self, t, words):
        if len(words) > 7:
            return False
        if re.search(r"\bwho are you\b|\byour name\b|\bwhat are you\b", t):
            self.say("I'm Jarvis: Just A Rather Very Intelligent System. Less dramatic than the "
                     "movie version, but I'll open your apps without complaining.")
        elif re.search(r"\bhow are you\b|\bhow do you do\b|\bhow'?s it going\b", t):
            self.say("Running at full capacity, with no coffee required. And you?")
        elif re.match(r"^(hello|hi|hey|yo|hola|namaste|good (morning|afternoon|evening|night))\b", t):
            hour = datetime.now().hour
            part = "morning" if hour < 12 else "afternoon" if hour < 18 else "evening"
            who = f", {self.user_name}" if self.user_name else ""
            self.say(random.choice([
                f"Hello{who}! Good {part}. What shall we do today?",
                f"Good {part}{who}. Jarvis at your service.",
                "Hello there. Ask me anything, or have me open something.",
            ]))
        elif re.search(r"\bwho am i\b|\bmy name\b", t):
            self.say(f"You're {self.user_name}, of course." if self.user_name else
                     "I don't know your name yet. Open Account (bottom left) and tell me.")
        elif re.search(r"\bthank(?:s| you)\b", t):
            self.say(random.choice(["My pleasure.", "Always happy to help.", "Anytime."]))
        elif re.search(r"\bwhat can you do\b|^help$|\bwhat do you do\b|\bcommands\b", t):
            self.say(CAPABILITIES)
        elif re.search(r"\b(joke|make me laugh)\b", t):
            self.say(random.choice(JOKES))
        else:
            return False
        return True

    def _time_date_day(self, t):
        now = datetime.now()
        time_str = now.strftime("%I:%M %p").lstrip("0")
        date_str = f"{now.strftime('%B')} {now.day}, {now.year}"
        day_str = now.strftime("%A")

        want_time = re.search(r"\bwhat(?:'s| is)? the (?:current )?time\b|\bwhat time is it\b|"
                              r"\bcurrent time\b|\btell me the time\b|^time$|\btime now\b|"
                              r"\btime please\b|\bthe time\b", t)
        want_date = re.search(r"\btoday'?s date\b|\bwhat(?:'s| is)? the date\b|\bwhat date\b|"
                              r"\bcurrent date\b|\bdate today\b|^date$|\btell me the date\b", t)
        want_day = re.search(r"\bwhat day (?:is it|is today|today)\b|\bwhich day (?:is it|is today)\b|"
                             r"\bday today\b|\bday of the week\b|^day$|\btoday'?s day\b", t)
        if not (want_time or want_date or want_day):
            return False

        parts = []
        if want_time:
            parts.append(f"The time is {time_str}")
        if want_day:
            parts.append(f"Today is {day_str}")
        if want_date:
            parts.append(f"The date is {day_str}, {date_str}")
        self.say(". ".join(parts) + ".")
        return True

    def ask_ai(self, text):
        """Ask Gemini. Returns the answer, None if Gemini isn't set up, or '' if an error was already shown."""
        if not self.cfg["gemini_key"] or self.cfg["ai_mode"] == "off":
            return None
        turns = self.cfg["ai_memory"] * 2
        contents = [{"role": r, "parts": [{"text": x}]} for r, x in (self.history[-turns:] if turns else [])]
        contents.append({"role": "user", "parts": [{"text": text}]})
        tokens = {"short": 1024, "normal": 1536, "detailed": 3000}[self.cfg["ai_style"]]
        try:
            answer = gemini_generate(self.cfg, contents, ai_system_prompt(self.cfg, self.user_name), tokens)
        except GeminiError as exc:
            self.say(str(exc))
            return ""
        answer = re.sub(r"[*_`#]+", "", answer).strip()
        self.history = (self.history + [("user", text), ("model", answer)])[-20:]
        return answer

    def do_search(self, query, explicit=True):
        kind, subject = parse_question(query)
        if explicit or self.cfg["questions_open_browser"]:
            self.say(random.choice(SEARCH_LINES))
            open_url(SEARCH_ENGINES[self.cfg["search_engine"]] + urllib.parse.quote_plus(query), self.plat)  # open FIRST
        answer, source = None, None
        if self.cfg["ai_mode"] == "always":
            ai = self.ask_ai(query)
            if ai == "":
                return
            answer, source = ai, "Gemini"
        if not answer:
            answer, source = quick_answer(subject, query)
        if not answer and self.cfg["ai_mode"] == "fallback":
            ai = self.ask_ai(query)
            if ai == "":
                return
            answer, source = ai, "Gemini"
        if answer:
            intro = ("Here's some background while your browser loads step-by-step guides: "
                     if kind == "howto" and source != "Gemini" else "")
            self.say(intro + answer + f"\n(Source: {source})", spoken=intro + answer)
        else:
            self.say("I couldn't fetch a quick summary for that"
                     + (", but the full results are waiting in your browser." if explicit or
                        self.cfg["questions_open_browser"] else "."))

    # ---- built-in skills ----------------------------------------------------
    def _skills(self, t):
        if re.search(r"\d", t):
            reply = try_math(t)
            if reply:
                self.say(reply)
                return True
        if re.search(r"\bweather\b|\btemperature\b|\bhow (?:hot|cold) is it\b", t) and not t.startswith("how to"):
            m = re.search(r"\b(?:in|at|for)\s+([a-z][a-z .'-]*?)(?:\s+(?:today|now|tomorrow|right now))?$", t)
            city = (m.group(1) if m else "") or self.cfg["home_city"]
            if not city:
                self.say("Which city? Say 'weather in' and the city, or set a home city in Settings.")
                return True
            try:
                report = weather_report(city, self.cfg["units"])
            except Exception:
                report = None
            self.say(report or f"I couldn't get the weather for {city}. Check the spelling and your internet.")
            return True
        m = re.search(r"\b(?:set (?:a |an )?)?(?:timer|alarm)(?: for)?\s*(\d+(?:\.\d+)?|an?|half an?)\s*"
                      r"(second|sec|minute|min|hour|hr)s?\b", t) or \
            re.search(r"\bremind me in\s*(\d+(?:\.\d+)?|an?|half an?)\s*(second|sec|minute|min|hour|hr)s?"
                      r"(?:\s+(?:to|about|that))?\s*(.*)$", t)
        if m:
            raw, unit = m.group(1), m.group(2)
            amount = 0.5 if raw.startswith("half") else 1.0 if raw in ("a", "an") else float(raw)
            seconds = int(amount * {"second": 1, "sec": 1, "minute": 60, "min": 60, "hour": 3600, "hr": 3600}[unit])
            if not 1 <= seconds <= 86400:
                self.say("I can set timers from one second up to 24 hours.")
                return True
            label = (m.group(3).strip() if m.lastindex and m.lastindex >= 3 else "") or "Timer"
            self.actions.append({"type": "timer", "seconds": seconds, "label": label})
            mins, secs = divmod(seconds, 60)
            nice = f"{seconds // 3600} hour(s) {mins % 60} minute(s)" if seconds >= 3600 else \
                   f"{mins} minute(s)" + (f" {secs} second(s)" if secs else "") if mins else f"{secs} second(s)"
            self.say(f"{'Reminder' if label != 'Timer' else 'Timer'} set for {nice}. "
                     "I'll tell you when it's done, as long as this window stays open.")
            return True
        m = re.match(r"^(?:please )?play (.+?)(?: on youtube)?$", t)
        if m:
            open_url("https://www.youtube.com/results?search_query=" + urllib.parse.quote_plus(m.group(1)), self.plat)
            self.say(f"Opening YouTube results for {m.group(1)}.")
            return True
        return False

    def _mail_command(self, t):
        t = fix_spoken_email(t)
        if not re.search(r"\b(?:e-?mails?|gmail|inbox)\b", t):
            return False
        if re.match(r"^(?:why|what|who|explain|tell me about|how do|how to)\b", t):
            return False
        send = re.match(r"^(?:please )?(?:send|write|compose)(?: an?)? (?:e-?mail|message)(?: to)? "
                        r"(\S+@\S+|me|myself)(?: (?:saying|that says|with (?:the )?message|message))? (.+)$", t)
        wants = re.search(r"\b(?:check|read|any|new|unread|latest|last|newest|how many|do i have|from|search)\b", t)
        if not (send or wants):
            return False
        gmail = Gmail(self.cfg)
        if not gmail.ready():
            self.say("I need your Gmail address and an app password first. Put the address in Account "
                     "and the app password in Settings, Gmail.")
            return True
        try:
            if send:
                to = self.cfg["gmail_address"] if send.group(1) in ("me", "myself") else send.group(1)
                body = send.group(2).strip()
                body = body[:1].upper() + body[1:]
                self.mail_draft = (to, " ".join(body.split()[:6]), body)
                self.pending = ("sendmail", time.time())
                self.say(f'I\'ll email {to}: "{body}". Say or type \'yes\' to send it, or \'no\' to cancel.', private=True)
                return True
            m = re.search(r"\bfrom\s+(.+)$", t)
            q = re.search(r"\bsearch\b.*?\bfor\s+(.+)$", t)
            query = f"from:{m.group(1).strip()}" if m else (q.group(1).strip() if q else None)
            latest = re.search(r"\b(?:latest|last|newest)\b", t) is not None
            if latest and not query:
                query = "in:inbox"
            total, found = gmail.find(query)
            if not found:
                self.say("I found no matching emails." if query else "You have no unread emails.", private=True)
            elif latest:
                text = gmail.body(found[0]["id"]) or "It has no plain-text content."
                self.say(f"Newest email, from {found[0]['from']}. Subject: {found[0]['subject']}. {text}", private=True)
            else:
                plural = "" if total == 1 else "s"
                head = f"I found {total} email{plural}." if query else f"You have {total} unread email{plural}."
                lines = "\n".join(f"{i}. {f['from']}: {f['subject']}" for i, f in enumerate(found, 1))
                spoken = head + " " + " ".join(f"From {f['from']}, {f['subject']}." for f in found)
                self.say(head + "\n" + lines, spoken=spoken, private=True)
        except MailError as exc:
            self.say(str(exc))
        return True

    def do_news(self):
        self.say("Opening Google News and fetching the top headlines.")
        open_url(NEWS_WEB_URL, self.plat)
        try:
            items = fetch_headlines(self.cfg["news_count"])
        except Exception:
            items = []
        if not items:
            self.say("I couldn't read the headlines just now, but Google News is open in your browser.")
            return
        printed = "\n".join(f"  {i}. {title}" + (f"  [{src}]" if src else "")
                            for i, (title, src) in enumerate(items, 1))
        spoken = "Here are today's top headlines. " + " ".join(
            f"Number {i}. {title}." for i, (title, _) in enumerate(items, 1))
        self.say("Here are today's top headlines:\n" + printed, spoken=spoken)


# =============================================================================
# STANDALONE APP WINDOW (Windows)
# =============================================================================
def find_app_browser():
    """Chrome or Edge (they have working speech recognition), used for a chrome-less app window."""
    if sys.platform == "win32":
        roots = [os.environ.get(k) for k in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA")]
        for rel in (r"Google\Chrome\Application\chrome.exe", r"Microsoft\Edge\Application\msedge.exe"):
            for root in roots:
                if root and os.path.isfile(os.path.join(root, rel)):
                    return os.path.join(root, rel)
    elif sys.platform == "darwin":
        for app in ("Google Chrome", "Microsoft Edge", "Chromium"):
            path = f"/Applications/{app}.app/Contents/MacOS/{app}"
            if os.path.isfile(path):
                return path
    else:
        for exe in ("google-chrome", "google-chrome-stable", "microsoft-edge", "microsoft-edge-stable",
                    "chromium", "chromium-browser"):
            if shutil.which(exe):
                return shutil.which(exe)
    return None


def open_app_window(url):
    """Open the HUD in its own app window. Returns False if no suitable browser exists."""
    exe = find_app_browser()
    if not exe:
        return False
    print(f"[info] Opening the Jarvis window with: {exe}")
    try:
        subprocess.Popen([exe, f"--app={url}", "--window-size=860,930", "--no-first-run"])
        return True
    except OSError as exc:
        print(f"[warn] Could not start the app window ({exc}).")
        return False


# =============================================================================
# HUD SERVER  (python jarvis.py --hud)
# =============================================================================
def run_hud(plat, port=8765):
    """Serve the J.A.R.V.I.S. interface on localhost and open it in the browser."""
    jarvis = Jarvis(plat, hud=True)
    jarvis.web = []
    token = secrets.token_urlsafe(16)  # blocks other websites from sending commands
    lock = threading.Lock()
    page_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jarvis_hud.html")
    allowed_hosts = {f"127.0.0.1:{port}", f"localhost:{port}"}
    seen = {"ping": None, "bye": None}  # lets the app close itself when its window closes

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def _send(self, code, body, ctype="application/json"):
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            if self.headers.get("Host") not in allowed_hosts:
                return self._send(403, b"Forbidden", "text/plain")
            route = self.path.split("?")[0]
            if route in ("/api/settings", "/api/gemini-models"):
                if self.headers.get("X-Token") != token:
                    return self._send(403, b"{}")
                with lock:
                    out = public_config(jarvis.cfg) if route == "/api/settings" else gemini_models(jarvis.cfg)
                return self._send(200, json.dumps(out).encode("utf-8"))
            if route not in ("/", "/index.html"):
                return self._send(404, b"Not found", "text/plain")
            try:
                with open(page_path, encoding="utf-8") as f:
                    page = f.read().replace("__TOKEN__", token)
            except OSError:
                return self._send(500, b"jarvis_hud.html must be next to jarvis.py", "text/plain")
            self._send(200, page.encode("utf-8"), "text/html; charset=utf-8")

        def do_POST(self):
            path, _, query = self.path.partition("?")
            if self.headers.get("Host") not in allowed_hosts:
                return self._send(403, b"{}")
            if path == "/api/bye" and urllib.parse.parse_qs(query).get("t") == [token]:
                seen["bye"] = time.time()  # window closing (or reloading: a ping cancels this)
                return self._send(200, b"{}")
            if path == "/api/ping" and self.headers.get("X-Token") == token:
                seen["ping"] = time.time()
                return self._send(200, b"{}")
            if self.headers.get("X-Token") != token or path not in ("/api/command", "/api/settings", "/api/gemini-test"):
                return self._send(403, b"{}")
            try:
                length = int(self.headers.get("Content-Length", 0))
                data = json.loads(self.rfile.read(length) or b"{}")
                if not isinstance(data, dict):
                    raise ValueError
            except ValueError:
                return self._send(400, b"{}")
            if path == "/api/settings":
                with lock:
                    new, err = clean_settings(data, jarvis.cfg)
                    if not err:
                        jarvis.cfg.update(new)
                        try:
                            save_config(jarvis.cfg)
                        except OSError as exc:
                            err = f"Couldn't save settings: {exc.strerror or exc}"
                    out = {"error": err} if err else {"settings": public_config(jarvis.cfg)}
                return self._send(200, json.dumps(out).encode("utf-8"))
            if path == "/api/gemini-test":
                with lock:
                    out = gemini_test(jarvis.cfg)
                return self._send(200, json.dumps(out).encode("utf-8"))
            with lock:
                jarvis.web.clear()
                jarvis.actions.clear()
                jarvis.user_name = re.sub(r"[^\w .'-]", "", str(data.get("name", "")))[:30].strip()
                if data.get("mode") in ("voice", "text") and data["mode"] != jarvis.mode:
                    jarvis.mode, jarvis.speak_enabled = data["mode"], data["mode"] == "voice"
                try:
                    keep = jarvis.handle(str(data.get("text", ""))[:500])
                except Exception as exc:  # report it instead of leaving the window waiting forever
                    keep = True
                    jarvis.web.append({"text": f"Sorry, something went wrong with that one ({type(exc).__name__}).",
                                       "spoken": "Sorry, something went wrong with that one."})
                    try:
                        import traceback
                        log = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jarvis_log.txt")
                        with open(log, "a", encoding="utf-8") as f:
                            f.write(f"\n--- {datetime.now():%Y-%m-%d %H:%M:%S} ---\n{traceback.format_exc()}")
                    except OSError:
                        pass
                out = {"replies": list(jarvis.web), "mode": jarvis.mode,
                       "speak": jarvis.speak_enabled, "exit": not keep,
                       "actions": list(jarvis.actions)}
            self._send(200, json.dumps(out).encode("utf-8"))
            if not keep:
                threading.Thread(target=server.shutdown, daemon=True).start()

    url = f"http://127.0.0.1:{port}/"

    def show():
        """Standalone app window on desktops (unless --browser); normal browser otherwise."""
        if plat != "android" and "--browser" not in sys.argv and open_app_window(url):
            return
        open_url(url, plat)

    try:
        server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
        server.daemon_threads = True  # never wait for a half-finished request on exit
    except OSError:
        print(f"[info] Port {port} is busy - Jarvis is probably already running. Showing it.")
        show()
        return

    def watchdog():
        while True:
            time.sleep(1.5)
            now = time.time()
            closed = seen["bye"] and now - seen["bye"] > 3 and (not seen["ping"] or seen["ping"] < seen["bye"])
            lost = seen["ping"] and now - seen["ping"] > 600
            if closed or lost:
                try:
                    print("[info] Jarvis window closed - shutting down.", flush=True)
                except Exception:
                    pass
                os._exit(0)  # stop at once, even if an answer is still being prepared

    def connect_check():
        """If the window never loads the page, fall back to the default browser."""
        time.sleep(APP_CONNECT_TIMEOUT)
        if not seen["ping"]:
            print("[warn] The Jarvis window did not connect - opening your normal browser instead.")
            print(f"       If that fails too, open this address yourself: {url}")
            open_url(url, plat)

    threading.Thread(target=watchdog, daemon=True).start()
    threading.Thread(target=connect_check, daemon=True).start()
    print(f"[info] Jarvis server started at {url}  (Ctrl+C to quit)")
    show()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    server.server_close()


# =============================================================================
# ENTRY POINT
# =============================================================================
def main():
    try:  # keep Windows consoles from choking on non-ASCII headlines
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    plat = detect_platform()
    if plat is None:
        print("Jarvis supports Windows, macOS, Linux and Android (via Termux).")
        sys.exit(1)
    print(f"[info] Jarvis v2 (visual interface build) | Python {platform.python_version()}")
    print(f"[info] Detected platform: {dict(android='Android (Termux)', windows='Windows', mac='macOS', linux='Linux')[plat]}")
    hud_file = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jarvis_hud.html")
    if "--terminal" in sys.argv:
        Jarvis(plat).run()
    elif os.path.isfile(hud_file):
        run_hud(plat)  # the visual J.A.R.V.I.S. interface is the default
    else:
        print("[info] jarvis_hud.html not found next to jarvis.py - starting terminal mode.")
        Jarvis(plat).run()


if __name__ == "__main__":
    try:
        main()
    except (KeyboardInterrupt, SystemExit):
        raise
    except Exception:
        import traceback

        details = traceback.format_exc()
        print("\n[ERROR] Jarvis could not start:\n" + details)
        try:
            log = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jarvis_log.txt")
            with open(log, "w", encoding="utf-8") as f:
                f.write(details)
            print(f"(This error was also saved to {log})")
        except OSError:
            pass
        try:
            input("Press Enter to close...")
        except (EOFError, RuntimeError):
            pass
