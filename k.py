import asyncio
import json
import os
import re
import shutil
import sqlite3
import subprocess
import threading
import time
from datetime import datetime, timezone
from urllib.parse import quote, urljoin
from curl_cffi import requests as curl_requests
from curl_cffi.requests import AsyncSession

CONFIG_FILE = "config.json"

DEFAULT_CONFIG = {
    "db_file": "kick_clips.db",
    "streamers_file": "streamers.txt",
    "recordings_dir": "recordings",
    "max_streamers": 100,
    "poll_interval_seconds": 60,
    "min_poll_interval_seconds": 5,
    "max_poll_interval_seconds": 86400,
    "max_concurrent_requests": 5,
    "clips_backfill_page_size": 50,
    "live_status_max_age_seconds": 300,
    "config_check_interval_seconds": 5,
    "auto_record_live": False,
}

CONFIG_META = [
    {
        "key": "poll_interval_seconds",
        "label": "Global Poll Interval (sec)",
        "type": "int",
        "min": 5,
        "max": 86400,
        "group": "Polling & Workers",
        "desc": "Single global polling interval (seconds) used for all tracked streamers.",
    },
    {
        "key": "max_streamers",
        "label": "Max Tracked Streamers",
        "type": "int",
        "min": 1,
        "max": 1000,
        "group": "Polling & Workers",
        "desc": "Maximum number of Kick streamers that can be tracked at once.",
    },
    {
        "key": "clips_backfill_page_size",
        "label": "Clips Per Backfill Request",
        "type": "int",
        "min": 1,
        "max": 100,
        "group": "Polling & Workers",
        "desc": "How many clips to request per page when backfilling history (Kick's default is 20). If Kick ignores this, the log will show the real page size.",
    },
    {
        "key": "max_concurrent_requests",
        "label": "Max Concurrent Workers",
        "type": "int",
        "min": 1,
        "max": 50,
        "group": "Polling & Workers",
        "desc": "Concurrency limit for Kick API requests to avoid 429 rate limits.",
    },
    {
        "key": "live_status_max_age_seconds",
        "label": "Live Status Max Age (sec)",
        "type": "int",
        "min": 10,
        "max": 3600,
        "group": "Polling & Workers",
        "desc": "Ignore cached live readings older than this many seconds.",
    },
    {
        "key": "config_check_interval_seconds",
        "label": "Config Hot-Reload Check (sec)",
        "type": "int",
        "min": 1,
        "max": 300,
        "group": "Config",
        "desc": "How often the background watcher checks config.json for external or UI changes.",
    },
    {
        "key": "auto_record_live",
        "label": "Auto-Record Live (No VOD)",
        "type": "bool",
        "group": "Recording & Storage",
        "desc": "Automatically record live streams without a saved VOD and convert to MP4.",
    },
    {
        "key": "db_file",
        "label": "SQLite Database File",
        "type": "str",
        "group": "Recording & Storage",
        "desc": "Path to the SQLite database file.",
    },
    {
        "key": "streamers_file",
        "label": "Streamers List File",
        "type": "str",
        "group": "Recording & Storage",
        "desc": "Path to the text file storing tracked Kick streamer slugs.",
    },
    {
        "key": "recordings_dir",
        "label": "Recordings Directory",
        "type": "str",
        "group": "Recording & Storage",
        "desc": "Directory where live recordings and thumbnails are saved.",
    },
]

config_lock = threading.RLock()
_active_config = dict(DEFAULT_CONFIG)
_last_config_mtime = None
_last_config_check_mono = 0.0

# Track active ffmpeg subprocesses: { livestream_id: subprocess.Popen }
active_recordings = {}
recordings_lock = threading.Lock()
streamers_file_lock = threading.Lock()

# Last time (time.monotonic) each streamer was synced: { slug: float }
last_polled = {}

# Live status per streamer: { slug: {is_live, title, viewers, playback_url, started_at, checked_at} }
live_status = {}

active_sync_phases = {}
sync_phases_lock = threading.Lock()


def set_streamer_sync_phase(slug, kind, active):
    if not slug:
        return
    with sync_phases_lock:
        cur = dict(active_sync_phases.get(slug) or {"clips": False, "vods": False})
        cur[kind] = bool(active)
        if cur["clips"] or cur["vods"]:
            active_sync_phases[slug] = cur
        else:
            active_sync_phases.pop(slug, None)


def get_streamer_sync_state(slug, is_backfilled_flag):
    with sync_phases_lock:
        cur = dict(active_sync_phases.get(slug) or {"clips": False, "vods": False})
    backing_clips = bool(cur.get("clips"))
    backing_vods = bool(cur.get("vods"))
    if backing_clips and backing_vods:
        return {"color": "purple", "tooltip": "Still retrieving clips/vods"}
    if backing_clips:
        return {"color": "purple", "tooltip": "Backing up clips"}
    if backing_vods:
        return {"color": "purple", "tooltip": "Backing up vods"}
    if is_backfilled_flag:
        return {"color": "green", "tooltip": "All backup completed"}
    return {"color": "purple", "tooltip": "Still retrieving clips/vods"}

last_live_checked = {}

CHATTER_REFRESH_SECONDS = 30   # how often the active-chatter count is refreshed per live streamer


def _coerce_config_value(key, raw_val, fallback):
    if key in ("max_streamers", "poll_interval_seconds",
               "min_poll_interval_seconds", "max_poll_interval_seconds",
               "max_concurrent_requests", "live_status_max_age_seconds",
               "config_check_interval_seconds", "clips_backfill_page_size"):
        if isinstance(raw_val, bool):
            return fallback
        try:
            val = int(float(raw_val))
        except (TypeError, ValueError):
            return fallback
        bounds = {
            "max_streamers": (1, 1000),
            "poll_interval_seconds": (1, 86400),
            "min_poll_interval_seconds": (1, 3600),
            "max_poll_interval_seconds": (10, 604800),
            "max_concurrent_requests": (1, 50),
            "clips_backfill_page_size": (1, 100),
            "live_status_max_age_seconds": (10, 7200),
            "config_check_interval_seconds": (1, 600),
        }
        lo, hi = bounds[key]
        return max(lo, min(hi, val))
    if key == "auto_record_live":
        if isinstance(raw_val, bool):
            return raw_val
        if isinstance(raw_val, (int, float)):
            return bool(raw_val)
        if isinstance(raw_val, str):
            return raw_val.strip().lower() in ("1", "true", "yes", "on")
        return fallback
    if key in ("db_file", "streamers_file", "recordings_dir"):
        if isinstance(raw_val, str) and raw_val.strip():
            return raw_val.strip()
        return fallback
    return raw_val if raw_val is not None else fallback


def _write_config_locked(cfg_dict):
    merged = dict(DEFAULT_CONFIG)
    for k, v in cfg_dict.items():
        if k in DEFAULT_CONFIG:
            merged[k] = _coerce_config_value(k, v, DEFAULT_CONFIG[k])
    tmp_path = CONFIG_FILE + ".tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        json.dump(merged, f, indent=2)
        f.write("\n")
    os.replace(tmp_path, CONFIG_FILE)
    try:
        return os.stat(CONFIG_FILE).st_mtime_ns
    except Exception:
        return time.time_ns()


def ensure_config_file():
    global _last_config_mtime, _last_config_check_mono
    with config_lock:
        if not os.path.exists(CONFIG_FILE):
            mtime = _write_config_locked(_active_config)
            _last_config_mtime = mtime
            _last_config_check_mono = time.monotonic()
            print(f"[config] Created default {CONFIG_FILE}")
        reload_config_if_changed(force=True)


def reload_config_if_changed(force=False):
    global _last_config_mtime, _last_config_check_mono
    with config_lock:
        now_mono = time.monotonic()
        check_interval = _active_config.get("config_check_interval_seconds", 5)
        if not force and (now_mono - _last_config_check_mono) < check_interval:
            return False
        _last_config_check_mono = now_mono

        if not os.path.exists(CONFIG_FILE):
            mtime = _write_config_locked(_active_config)
            _last_config_mtime = mtime
            return True

        try:
            mtime = os.stat(CONFIG_FILE).st_mtime_ns
        except Exception:
            return False

        if not force and _last_config_mtime is not None and mtime == _last_config_mtime:
            return False

        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            if not isinstance(loaded, dict):
                return False
        except Exception as e:
            print(f"[config] Failed to parse {CONFIG_FILE}: {e}")
            return False

        prev_auto_rec = _active_config.get("auto_record_live", False)
        prev_poll = _active_config.get("poll_interval_seconds", DEFAULT_CONFIG["poll_interval_seconds"])

        updated = dict(DEFAULT_CONFIG)
        for k in DEFAULT_CONFIG:
            if k in loaded:
                updated[k] = _coerce_config_value(k, loaded[k], DEFAULT_CONFIG[k])

        _active_config.clear()
        _active_config.update(updated)
        _last_config_mtime = mtime

        # Keep SQLite settings table in sync with auto_record_live
        try:
            if os.path.exists(updated["db_file"]):
                conn = sqlite3.connect(updated["db_file"], timeout=15.0)
                c = conn.cursor()
                c.execute("PRAGMA busy_timeout=5000;")
                c.execute(
                    """
                    INSERT INTO settings (key, value)
                    VALUES ('auto_record_live', ?)
                    ON CONFLICT(key) DO UPDATE SET value = excluded.value
                    """,
                    ("1" if updated["auto_record_live"] else "0",),
                )
                conn.commit()
                conn.close()
        except Exception:
            pass

        if prev_auto_rec and not updated["auto_record_live"]:
            threading.Thread(target=stop_all_active_recordings, daemon=True).start()

        if updated["poll_interval_seconds"] != prev_poll:
            last_polled.clear()
            last_live_checked.clear()

        if not force:
            print(
                f"[config] Hot-reloaded {CONFIG_FILE} "
                f"(poll={updated['poll_interval_seconds']}s, max_streamers={updated['max_streamers']}, "
                f"workers={updated['max_concurrent_requests']}, auto_record={updated['auto_record_live']})"
            )
        return True


def get_config(key=None):
    reload_config_if_changed(force=False)
    with config_lock:
        if key is not None:
            return _active_config.get(key, DEFAULT_CONFIG.get(key))
        return dict(_active_config)


def update_config(updates):
    global _last_config_mtime, _last_config_check_mono
    with config_lock:
        reload_config_if_changed(force=True)
        next_cfg = dict(_active_config)
        for k, v in (updates or {}).items():
            if k in DEFAULT_CONFIG:
                next_cfg[k] = _coerce_config_value(k, v, next_cfg[k])
        mtime = _write_config_locked(next_cfg)
        _active_config.clear()
        _active_config.update(next_cfg)
        _last_config_mtime = mtime
        _last_config_check_mono = time.monotonic()

        try:
            if os.path.exists(next_cfg["db_file"]):
                conn = sqlite3.connect(next_cfg["db_file"], timeout=15.0)
                c = conn.cursor()
                c.execute("PRAGMA busy_timeout=5000;")
                c.execute(
                    """
                    INSERT INTO settings (key, value)
                    VALUES ('auto_record_live', ?)
                    ON CONFLICT(key) DO UPDATE SET value = excluded.value
                    """,
                    ("1" if next_cfg["auto_record_live"] else "0",),
                )
                conn.commit()
                conn.close()
        except Exception:
            pass

        if not next_cfg["auto_record_live"]:
            threading.Thread(target=stop_all_active_recordings, daemon=True).start()

        last_polled.clear()
        last_live_checked.clear()
        return dict(_active_config)


def get_db_connection():
    db_file = get_config("db_file")
    conn = sqlite3.connect(db_file, timeout=15.0)
    conn.execute("PRAGMA busy_timeout=5000;")
    return conn


def sanitize_filename(name):
    return re.sub(r'[\\/*?:"<>|]', "_", name).strip()


def normalize_slug(raw_input):
    val = (raw_input or "").strip().lower()
    val = re.sub(r"^https?://(www\.)?kick\.com/", "", val)
    val = val.split("/")[0].split("?")[0].strip()
    if not re.match(r"^[a-z0-9_-]{2,30}$", val):
        return ""
    return val


def init_db():
    ensure_config_file()
    cfg = get_config()
    os.makedirs(cfg["recordings_dir"], exist_ok=True)
    conn = sqlite3.connect(cfg["db_file"], timeout=15.0)
    c = conn.cursor()
    c.execute("PRAGMA journal_mode=WAL;")
    c.execute("PRAGMA busy_timeout=5000;")
    c.execute("""
        CREATE TABLE IF NOT EXISTS clips (
            clip_id TEXT PRIMARY KEY,
            channel_slug TEXT,
            title TEXT,
            creator_username TEXT,
            created_at TEXT,
            duration INTEGER,
            views INTEGER,
            thumbnail_url TEXT,
            video_url TEXT
        )
    """)
    c.execute("""
        CREATE TABLE IF NOT EXISTS vods (
            vod_uuid TEXT PRIMARY KEY,
            vod_id TEXT,
            channel_slug TEXT,
            title TEXT,
            created_at TEXT,
            duration INTEGER,
            views INTEGER,
            is_live INTEGER DEFAULT 0,
            thumbnail_url TEXT,
            source_url TEXT
        )
    """)
    c.execute("""
        CREATE TABLE IF NOT EXISTS recordings (
            livestream_id TEXT PRIMARY KEY,
            channel_slug TEXT,
            title TEXT,
            started_at TEXT,
            file_name TEXT,
            status TEXT,
            thumbnail_url TEXT DEFAULT '',
            duration INTEGER DEFAULT 0
        )
    """)
    c.execute("PRAGMA table_info(recordings)")
    existing_cols = {row[1] for row in c.fetchall()}
    if "thumbnail_url" not in existing_cols:
        c.execute("ALTER TABLE recordings ADD COLUMN thumbnail_url TEXT DEFAULT ''")
    if "duration" not in existing_cols:
        c.execute("ALTER TABLE recordings ADD COLUMN duration INTEGER DEFAULT 0")

    c.execute("""
        CREATE TABLE IF NOT EXISTS streamer_state (
            channel_slug TEXT PRIMARY KEY,
            backfilled INTEGER DEFAULT 0,
            backfill_cursor TEXT DEFAULT ''
        )
    """)
    c.execute("PRAGMA table_info(streamer_state)")
    state_cols = {row[1] for row in c.fetchall()}
    if "backfill_cursor" not in state_cols:
        c.execute("ALTER TABLE streamer_state ADD COLUMN backfill_cursor TEXT DEFAULT ''")

    c.execute("""
        CREATE TABLE IF NOT EXISTS settings (
            key TEXT PRIMARY KEY,
            value TEXT
        )
    """)
    initial_auto = "1" if cfg["auto_record_live"] else "0"
    c.execute(
        """
        INSERT INTO settings (key, value)
        VALUES ('auto_record_live', ?)
        ON CONFLICT(key) DO UPDATE SET value = excluded.value
        """,
        (initial_auto,),
    )
    conn.commit()
    conn.close()


def is_auto_record_enabled():
    return bool(get_config("auto_record_live"))


def set_auto_record_enabled(enabled):
    update_config({"auto_record_live": bool(enabled)})


def stop_all_active_recordings():
    with recordings_lock:
        items = list(active_recordings.items())
    for livestream_id, proc in items:
        if proc.poll() is None:
            try:
                if proc.stdin:
                    proc.stdin.write(b"q\n")
                    proc.stdin.flush()
                proc.wait(timeout=8)
            except Exception:
                proc.terminate()


def get_streamers():
    cfg = get_config()
    streamers_file = cfg["streamers_file"]
    max_streamers = cfg["max_streamers"]
    with streamers_file_lock:
        if not os.path.exists(streamers_file):
            with open(streamers_file, "w", encoding="utf-8") as f:
                f.write("xqc\n")
        with open(streamers_file, "r", encoding="utf-8") as f:
            seen = set()
            result = []
            for line in f:
                raw = line.strip()
                if not raw or raw.startswith("#"):
                    continue
                slug = normalize_slug(raw)
                if slug and slug not in seen:
                    seen.add(slug)
                    result.append(slug)
            return result[:max_streamers]


def save_streamers_list(slugs):
    cfg = get_config()
    streamers_file = cfg["streamers_file"]
    max_streamers = cfg["max_streamers"]
    with streamers_file_lock:
        clean_list = []
        seen = set()
        for s in slugs:
            norm = normalize_slug(s)
            if norm and norm not in seen:
                seen.add(norm)
                clean_list.append(norm)
        clean_list = clean_list[:max_streamers]
        with open(streamers_file, "w", encoding="utf-8") as f:
            f.write(f"# Managed via Web UI or edited directly (up to {max_streamers} Kick streamer slugs)\n")
            for slug in clean_list:
                f.write(slug + "\n")
        return clean_list


def is_backfilled(channel_slug):
    conn = get_db_connection()
    c = conn.cursor()
    c.execute(
        "SELECT backfilled FROM streamer_state WHERE channel_slug = ?",
        (channel_slug,),
    )
    row = c.fetchone()
    conn.close()
    return bool(row and row[0] == 1)


def get_backfill_cursor(channel_slug):
    conn = get_db_connection()
    c = conn.cursor()
    c.execute(
        "SELECT backfill_cursor FROM streamer_state WHERE channel_slug = ?",
        (channel_slug,),
    )
    row = c.fetchone()
    conn.close()
    return (row[0] or "") if row else ""


def save_backfill_cursor(channel_slug, next_cursor):
    conn = get_db_connection()
    c = conn.cursor()
    c.execute(
        """
        INSERT INTO streamer_state (channel_slug, backfilled, backfill_cursor)
        VALUES (?, COALESCE((SELECT backfilled FROM streamer_state WHERE channel_slug = ?), 0), ?)
        ON CONFLICT(channel_slug) DO UPDATE SET backfill_cursor = excluded.backfill_cursor
        """,
        (channel_slug, channel_slug, next_cursor or ""),
    )
    conn.commit()
    conn.close()


def clear_backfill_cursor(channel_slug):
    save_backfill_cursor(channel_slug, "")


def mark_backfilled(channel_slug):
    conn = get_db_connection()
    c = conn.cursor()
    c.execute(
        """
        INSERT INTO streamer_state (channel_slug, backfilled, backfill_cursor)
        VALUES (?, 1, '')
        ON CONFLICT(channel_slug) DO UPDATE SET backfilled = 1, backfill_cursor = ''
        """,
        (channel_slug,),
    )
    conn.commit()
    conn.close()


def has_existing_clips(channel_slug):
    conn = get_db_connection()
    c = conn.cursor()
    c.execute("SELECT 1 FROM clips WHERE channel_slug = ? LIMIT 1", (channel_slug,))
    row = c.fetchone()
    conn.close()
    return bool(row)


def save_clips_batch(channel_slug, clips):
    conn = get_db_connection()
    c = conn.cursor()
    new_count = 0

    for clip in clips:
        if not isinstance(clip, dict):
            continue
        clip_id = str(clip.get("id") or "")
        if not clip_id:
            continue
        title = clip.get("title", "Untitled Clip")
        creator_raw = clip.get("creator")
        if isinstance(creator_raw, dict):
            creator = creator_raw.get("username", "Unknown")
        else:
            creator = str(creator_raw) if creator_raw else "Unknown"
        created_at = clip.get("created_at", "")
        duration = clip.get("duration", 0)
        views = clip.get("views", 0)
        thumbnail_url = clip.get("thumbnail_url", "")
        video_url = clip.get("video_url", "")

        c.execute(
            """
            INSERT OR IGNORE INTO clips 
            (clip_id, channel_slug, title, creator_username, created_at, duration, views, thumbnail_url, video_url)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                clip_id,
                channel_slug,
                title,
                creator,
                created_at,
                duration,
                views,
                thumbnail_url,
                video_url,
            ),
        )

        if c.rowcount > 0:
            new_count += 1

    conn.commit()
    conn.close()
    return new_count


def save_vods_batch(channel_slug, vods):
    conn = get_db_connection()
    c = conn.cursor()
    new_count = 0

    for vod in vods:
        video_obj = vod.get("video") or {}
        vod_uuid = str(video_obj.get("uuid") or vod.get("uuid") or vod.get("id") or "")
        if not vod_uuid:
            continue

        vod_id = str(vod.get("id") or video_obj.get("id") or "")
        title = vod.get("session_title") or vod.get("title") or "Untitled VOD"
        created_at = vod.get("created_at") or vod.get("start_time") or ""
        duration = vod.get("duration", 0)
        views = vod.get("views", 0)
        is_live = 1 if vod.get("is_live") else 0

        thumb_raw = vod.get("thumbnail") or vod.get("thumbnail_url") or ""
        if isinstance(thumb_raw, dict):
            thumbnail_url = thumb_raw.get("src") or thumb_raw.get("url") or ""
        else:
            thumbnail_url = str(thumb_raw)

        source_url = (
            vod.get("source")
            or video_obj.get("source")
            or vod.get("playback_url")
            or ""
        )

        c.execute("SELECT vod_uuid, source_url FROM vods WHERE vod_uuid = ?", (vod_uuid,))
        existing = c.fetchone()

        if not existing:
            c.execute(
                """
                INSERT INTO vods
                (vod_uuid, vod_id, channel_slug, title, created_at, duration, views, is_live, thumbnail_url, source_url)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    vod_uuid,
                    vod_id,
                    channel_slug,
                    title,
                    created_at,
                    duration,
                    views,
                    is_live,
                    thumbnail_url,
                    source_url,
                ),
            )
            if c.rowcount > 0:
                new_count += 1
        else:
            final_source = source_url if source_url else existing[1]
            c.execute(
                """
                UPDATE vods
                SET title = ?, duration = ?, views = ?, is_live = ?, thumbnail_url = COALESCE(NULLIF(?, ''), thumbnail_url), source_url = ?
                WHERE vod_uuid = ?
                """,
                (title, duration, views, is_live, thumbnail_url, final_source, vod_uuid),
            )

    conn.commit()
    conn.close()
    return new_count


def probe_media_duration_seconds(file_path):
    if not shutil.which("ffprobe"):
        return 0
    try:
        res = subprocess.run(
            [
                "ffprobe",
                "-v", "error",
                "-show_entries", "format=duration",
                "-of", "default=noprint_wrappers=1:nokey=1",
                file_path,
            ],
            capture_output=True,
            text=True,
            timeout=15,
        )
        val = float(res.stdout.strip())
        return int(val) if val > 0 else 0
    except Exception:
        return 0


def generate_local_thumbnail(video_path, thumb_file_name):
    if not shutil.which("ffmpeg"):
        return ""
    rec_dir = get_config("recordings_dir")
    thumb_path = os.path.join(rec_dir, thumb_file_name)
    try:
        res = subprocess.run(
            [
                "ffmpeg",
                "-y",
                "-hide_banner",
                "-loglevel", "error",
                "-ss", "00:00:05",
                "-i", video_path,
                "-vframes", "1",
                "-q:v", "4",
                thumb_path,
            ],
            timeout=20,
        )
        if res.returncode == 0 and os.path.exists(thumb_path) and os.path.getsize(thumb_path) > 0:
            return f"/stream_recording/{thumb_file_name}"
    except Exception:
        pass
    return ""


def update_recording_record(livestream_id, status, file_name=None, duration=None, thumbnail_url=None):
    conn = get_db_connection()
    c = conn.cursor()
    c.execute(
        """
        UPDATE recordings
        SET status = ?,
            file_name = COALESCE(?, file_name),
            duration = COALESCE(?, duration),
            thumbnail_url = COALESCE(NULLIF(?, ''), thumbnail_url)
        WHERE livestream_id = ?
        """,
        (status, file_name, duration, thumbnail_url, livestream_id),
    )
    conn.commit()
    conn.close()


def watch_and_convert_recording(livestream_id, channel_slug, ts_file_name, proc):
    proc.wait()
    with recordings_lock:
        active_recordings.pop(livestream_id, None)

    rec_dir = get_config("recordings_dir")
    ts_path = os.path.join(rec_dir, ts_file_name)
    if not os.path.exists(ts_path) or os.path.getsize(ts_path) == 0:
        update_recording_record(livestream_id, "failed")
        print(f"[REC] Recording empty or failed for {channel_slug} (ID: {livestream_id})")
        return

    update_recording_record(livestream_id, "converting")
    base_name = os.path.splitext(ts_file_name)[0]
    mp4_file_name = base_name + ".mp4"
    mp4_path = os.path.join(rec_dir, mp4_file_name)

    print(f"[REC] Converting {ts_file_name} -> {mp4_file_name} (remuxing to MP4)...")
    convert_cmd = [
        "ffmpeg",
        "-y",
        "-hide_banner",
        "-loglevel", "error",
        "-i", ts_path,
        "-c", "copy",
        "-movflags", "+faststart",
        mp4_path,
    ]

    try:
        res = subprocess.run(convert_cmd)
        if res.returncode == 0 and os.path.exists(mp4_path) and os.path.getsize(mp4_path) > 0:
            os.remove(ts_path)
            dur_sec = probe_media_duration_seconds(mp4_path)
            local_thumb = generate_local_thumbnail(mp4_path, base_name + ".jpg")
            update_recording_record(
                livestream_id,
                "completed",
                file_name=mp4_file_name,
                duration=dur_sec,
                thumbnail_url=local_thumb,
            )
            print(f"[REC] Saved MP4 recording for {channel_slug} -> {mp4_path}")
        else:
            dur_sec = probe_media_duration_seconds(ts_path)
            update_recording_record(livestream_id, "completed_ts", file_name=ts_file_name, duration=dur_sec)
            print(f"[REC] MP4 remux failed; kept original .ts file for {channel_slug}")
    except Exception as e:
        update_recording_record(livestream_id, "completed_ts", file_name=ts_file_name)
        print(f"[REC] Error converting to MP4 for {channel_slug}: {e}")


def start_live_recording(channel_slug, livestream_id, title, playback_url, thumbnail_url="", started_at=""):
    if not is_auto_record_enabled():
        return

    if not shutil.which("ffmpeg"):
        print(f"[REC] ffmpeg not installed! Cannot record live stream for {channel_slug}")
        return

    rec_dir = get_config("recordings_dir")
    os.makedirs(rec_dir, exist_ok=True)

    with recordings_lock:
        if livestream_id in active_recordings:
            proc = active_recordings[livestream_id]
            if proc.poll() is None:
                return

        timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        safe_title = sanitize_filename(title)[:40] or "stream"
        ts_file_name = f"{channel_slug}_{timestamp}_{safe_title}_{livestream_id}.ts"
        output_path = os.path.join(rec_dir, ts_file_name)

        cmd = [
            "ffmpeg",
            "-hide_banner",
            "-loglevel", "error",
            "-reconnect", "1",
            "-reconnect_streamed", "1",
            "-reconnect_delay_max", "5",
            "-i", playback_url,
            "-c", "copy",
            output_path,
        ]

        try:
            proc = subprocess.Popen(cmd, stdin=subprocess.PIPE)
            active_recordings[livestream_id] = proc
        except Exception as e:
            print(f"[REC] Failed to launch ffmpeg for {channel_slug}: {e}")
            return

    iso_started = started_at or datetime.now(timezone.utc).isoformat()

    conn = get_db_connection()
    c = conn.cursor()
    c.execute(
        """
        INSERT OR REPLACE INTO recordings
        (livestream_id, channel_slug, title, started_at, file_name, status, thumbnail_url, duration)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?)
        """,
        (
            livestream_id,
            channel_slug,
            title,
            iso_started,
            ts_file_name,
            "recording",
            thumbnail_url,
            0,
        ),
    )
    conn.commit()
    conn.close()

    print(f"[REC] Started recording {channel_slug} (no saved VOD) -> {output_path}")
    threading.Thread(
        target=watch_and_convert_recording,
        args=(livestream_id, channel_slug, ts_file_name, proc),
        daemon=True,
    ).start()


def is_livestream_saved_as_vod(channel_slug, livestream_id):
    conn = get_db_connection()
    c = conn.cursor()
    c.execute(
        "SELECT 1 FROM vods WHERE channel_slug = ? AND (vod_id = ? OR vod_uuid = ?) AND source_url != ''",
        (channel_slug, livestream_id, livestream_id),
    )
    row = c.fetchone()
    conn.close()
    return bool(row)


def find_chatter_paths(obj, path="", depth=0, found=None):
    if found is None:
        found = []
    if depth > 5:
        return found
    if isinstance(obj, dict):
        for k, v in obj.items():
            p = f"{path}.{k}" if path else str(k)
            if "chatter" in str(k).lower():
                found.append((p, v))
            find_chatter_paths(v, p, depth + 1, found)
    elif isinstance(obj, list):
        for i, v in enumerate(obj[:20]):
            find_chatter_paths(v, f"{path}[{i}]", depth + 1, found)
    return found


def extract_chatter_count(data):
    for _path, v in find_chatter_paths(data):
        if isinstance(v, bool):
            continue
        if isinstance(v, (int, float)):
            return int(v)
        if isinstance(v, list):
            return len(v)
        if isinstance(v, dict):
            for key in ("count", "total", "active", "value"):
                if isinstance(v.get(key), (int, float)) and not isinstance(v.get(key), bool):
                    return int(v[key])
    return None


async def fetch_active_chatter_count(session, channel_id):
    """Returns the total number of active chatters (int) or None. Only the count is kept - no names."""
    url = f"https://web.kick.com/api/v1/channels/{channel_id}/chat/active-chatters"
    try:
        res = await session.get(url, timeout=15)
        if res.status_code != 200:
            return None
        payload = res.json()
        inner = payload.get("data") if isinstance(payload, dict) else None
        if not isinstance(inner, dict):
            return None
        total = inner.get("total_count")
        if isinstance(total, (int, float)) and not isinstance(total, bool):
            return int(total)
        chatters = inner.get("chatters")
        if isinstance(chatters, list):
            return len(chatters)
    except Exception as e:
        print(f"[chatters] Error fetching active chatters for channel {channel_id}: {e}")
    return None


def is_channel_banned_payload(status_code, data):
    if status_code == 404:
        return True
    if not isinstance(data, dict):
        return False
    for flag_key in ("banned", "is_banned", "channel_banned", "suspended", "is_suspended", "disabled"):
        if data.get(flag_key) is True:
            return True
    user_obj = data.get("user")
    if isinstance(user_obj, dict):
        for u_key in ("banned", "is_banned", "suspended", "is_suspended"):
            if user_obj.get(u_key) is True:
                return True
    if status_code in (400, 403, 410, 422, 451):
        msg = " ".join(
            str(data.get(k) or "") for k in ("message", "error", "reason", "status_message")
        ).lower()
        if any(tok in msg for tok in ("banned", "is banned", "suspended", "is suspended", "channel not found", "account suspended")):
            return True
    return False


async def _fetch_json_with_impersonation(session, url, headers=None):
    try:
        res = await session.get(url, timeout=15, headers=headers or {})
        try:
            data = res.json()
        except Exception:
            data = None
        if res.status_code == 200 and isinstance(data, dict):
            return res.status_code, data
        if res.status_code in (404, 410, 451):
            return res.status_code, data
    except Exception:
        pass

    for imp in ("chrome131", "chrome124", "safari17_0"):
        try:
            r = await asyncio.to_thread(
                lambda imp=imp: curl_requests.get(url, impersonate=imp, timeout=15, headers=headers or {})
            )
            try:
                d = r.json()
            except Exception:
                d = None
            if r.status_code == 200 and isinstance(d, dict):
                return r.status_code, d
        except Exception:
            continue
    return 0, None


async def check_live_status(session, channel_slug):
    url = f"https://kick.com/api/v2/channels/{channel_slug}"
    headers = {
        "Accept": "application/json, text/plain, */*",
        "Referer": f"https://kick.com/{channel_slug}",
        "Origin": "https://kick.com",
    }
    try:
        status_code, data = await _fetch_json_with_impersonation(session, url, headers=headers)

        if is_channel_banned_payload(status_code, data):
            live_status[channel_slug] = {"is_live": False, "is_banned": True, "checked_at": time.time()}
            return

        if status_code != 200 or not isinstance(data, dict):
            ls_code, ls_data = await _fetch_json_with_impersonation(
                session,
                f"https://kick.com/api/v2/channels/{channel_slug}/livestreams",
                headers=headers,
            )
            if ls_code == 200 and isinstance(ls_data, dict):
                ls_items = ls_data.get("data") or ls_data.get("livestreams") or []
                if isinstance(ls_items, list) and len(ls_items) > 0 and isinstance(ls_items[0], dict):
                    first_ls = ls_items[0]
                    data = {
                        "id": first_ls.get("channel_id"),
                        "playback_url": first_ls.get("playback_url") or "",
                        "vod_enabled": True,
                        "livestream": {
                            "id": first_ls.get("id"),
                            "is_live": True,
                            "session_title": first_ls.get("session_title") or "Live Stream",
                            "viewer_count": first_ls.get("viewer_count") or 0,
                            "created_at": first_ls.get("created_at") or first_ls.get("start_time") or "",
                            "thumbnail": first_ls.get("thumbnail"),
                            "playback_url": first_ls.get("playback_url") or "",
                        },
                    }
                    status_code = 200
            if status_code != 200 or not isinstance(data, dict):
                return

        live_status[channel_slug] = {
            **(live_status.get(channel_slug) if isinstance(live_status.get(channel_slug), dict) else {}),
            "is_banned": False,
            "checked_at": time.time(),
        }
        livestream = data.get("livestream")
        raw_is_live = livestream.get("is_live") if isinstance(livestream, dict) else None
        if raw_is_live is not None:
            is_live = bool(raw_is_live)
        else:
            is_live = bool(
                isinstance(livestream, dict)
                and (livestream.get("id") or livestream.get("session_title") or livestream.get("playback_url") or data.get("playback_url"))
            )

        if not is_live:
            live_status[channel_slug] = {"is_live": False, "is_banned": False, "checked_at": time.time()}
            return

        vod_enabled = data.get("vod_enabled", True)
        playback_url = data.get("playback_url") or (livestream.get("playback_url") if isinstance(livestream, dict) else "") or ""
        livestream_id = str((livestream.get("id") if isinstance(livestream, dict) else "") or "")
        title = (livestream.get("session_title") if isinstance(livestream, dict) else None) or "Live Stream"
        started_at = ((livestream.get("created_at") or livestream.get("start_time")) if isinstance(livestream, dict) else "") or ""

        # Active chatters (refreshed every CHATTER_REFRESH_SECONDS, only while live)
        prev = live_status.get(channel_slug) or {}
        was_live = bool(prev.get("is_live"))
        chatters = prev.get("chatters") if was_live else None
        chatters_at = prev.get("chatters_checked_at", 0) if was_live else 0
        channel_id = data.get("id")
        if channel_id and (time.time() - chatters_at) >= CHATTER_REFRESH_SECONDS:
            count = await fetch_active_chatter_count(session, channel_id)
            chatters_at = time.time()
            if count is not None:
                chatters = count
        if chatters is None:
            chatters = extract_chatter_count(data)

        live_status[channel_slug] = {
            "is_live": True,
            "is_banned": False,
            "title": title,
            "viewers": (livestream.get("viewer_count") if isinstance(livestream, dict) else 0) or 0,
            "chatters": chatters,
            "chatters_checked_at": chatters_at,
            "channel_id": channel_id,
            "playback_url": playback_url,
            "started_at": started_at,
            "checked_at": time.time(),
        }

        if not playback_url or not livestream_id:
            return

        enabled = await asyncio.to_thread(is_auto_record_enabled)
        if not enabled:
            return

        with recordings_lock:
            existing = active_recordings.get(livestream_id)
            if existing is not None and existing.poll() is None:
                return

        thumb_raw = (livestream.get("thumbnail") if isinstance(livestream, dict) else None) or data.get("banner_image") or {}
        if isinstance(thumb_raw, dict):
            thumbnail_url = thumb_raw.get("url") or thumb_raw.get("src") or ""
        else:
            thumbnail_url = str(thumb_raw or "")

        if vod_enabled:
            await poll_channel_vods(session, channel_slug)

        already_in_vods = await asyncio.to_thread(
            is_livestream_saved_as_vod, channel_slug, livestream_id
        )

        if not vod_enabled or not already_in_vods:
            await asyncio.to_thread(
                start_live_recording,
                channel_slug,
                livestream_id,
                title,
                playback_url,
                thumbnail_url,
                started_at,
            )
    except Exception as e:
        print(f"[{channel_slug}] Error checking live status: {e}")


async def live_status_loop():
    """Runs independently of the clip/VOD sweep using the single global poll interval."""
    async with AsyncSession(impersonate="chrome") as session:
        while True:
            try:
                await asyncio.to_thread(reload_config_if_changed, False)
                cfg = get_config()
                max_workers = cfg["max_concurrent_requests"]
                poll_interval = cfg["poll_interval_seconds"]
                streamers = [normalize_slug(s) for s in (await asyncio.to_thread(get_streamers))]
                streamers = [s for s in streamers if s]
                now = time.monotonic()
                due = []
                for slug in streamers:
                    last = last_live_checked.get(slug)
                    if last is None or (now - last) >= poll_interval:
                        last_live_checked[slug] = now
                        due.append(slug)
                if due:
                    semaphore = asyncio.Semaphore(max_workers)

                    async def check_one(slug):
                        async with semaphore:
                            await check_live_status(session, slug)

                    await asyncio.gather(*(check_one(slug) for slug in due))
            except Exception as e:
                print(f"[live] Loop error: {e}")
            await asyncio.sleep(1.0)


async def backfill_all_clips(session, channel_slug):
    """Resume clip pagination from saved cursor and stop early on already-saved pages."""
    set_streamer_sync_phase(channel_slug, "clips", True)
    try:
        await _backfill_all_clips_inner(session, channel_slug)
    finally:
        set_streamer_sync_phase(channel_slug, "clips", False)


async def _backfill_all_clips_inner(session, channel_slug):
    saved_cursor = await asyncio.to_thread(get_backfill_cursor, channel_slug)
    cursor = saved_cursor or None
    had_prior_clips = await asyncio.to_thread(has_existing_clips, channel_slug)
    if cursor:
        print(f"[{channel_slug}] Resuming clip backfill from saved cursor {cursor}...")
    else:
        print(f"[{channel_slug}] Starting clip backfill...")

    total_added = 0
    page = 1
    page_size = int(get_config("clips_backfill_page_size") or 20)
    use_page_size = page_size != 20
    logged_page_size = False

    while True:
        current_list = await asyncio.to_thread(get_streamers)
        if channel_slug not in current_list:
            print(f"[{channel_slug}] Removed from list during backfill - stopping (cursor saved).")
            return

        url = f"https://kick.com/api/v2/channels/{channel_slug}/clips?sort=date&time=all"
        if use_page_size:
            url += f"&limit={page_size}"
        if cursor:
            url += f"&cursor={quote(str(cursor), safe='')}"

        try:
            res = await session.get(url, timeout=15)
            if res.status_code == 429:
                print(f"[{channel_slug}] Rate limited (429) during backfill - backing off 10s (cursor saved)...")
                await asyncio.sleep(10)
                continue
            if res.status_code in (400, 422) and use_page_size:
                print(f"[{channel_slug}] Kick rejected the page-size option (HTTP {res.status_code}) - retrying with the default page size.")
                use_page_size = False
                continue
            if res.status_code != 200:
                print(
                    f"[{channel_slug}] HTTP {res.status_code} on page {page} - stopping backfill (cursor saved)"
                )
                return

            data = res.json()
            clips = data.get("clips", []) if isinstance(data, dict) else []
            if not clips:
                break

            if use_page_size and not logged_page_size:
                logged_page_size = True
                if len(clips) <= 20 and page_size > 20 and isinstance(data, dict) and data.get("nextCursor"):
                    print(f"[{channel_slug}] Asked Kick for {page_size} clips per page but got {len(clips)} - Kick appears to cap/ignore the page size.")
                else:
                    print(f"[{channel_slug}] Requested {page_size} clips per page, received {len(clips)}.")

            added = await asyncio.to_thread(save_clips_batch, channel_slug, clips)
            total_added += added
            print(
                f"[{channel_slug}] Page {page}: saved {added} new clips (Total new: {total_added})"
            )

            # Avoid scanning older pages once we reach clips already saved in SQLite
            if added == 0 and (had_prior_clips or total_added > 0):
                print(f"[{channel_slug}] Reached already-saved clips on page {page} - stopping early.")
                break

            next_cursor = data.get("nextCursor") if isinstance(data, dict) else None
            if isinstance(next_cursor, dict):
                new_cursor = str(next_cursor.get("id") or "")
            else:
                new_cursor = str(next_cursor or "")

            if not new_cursor or new_cursor == cursor:
                break

            cursor = new_cursor
            await asyncio.to_thread(save_backfill_cursor, channel_slug, cursor)
            page += 1
            await asyncio.sleep(1.2)
        except Exception as e:
            print(f"[{channel_slug}] Backfill error on page {page}: {e} (cursor saved)")
            return

    await asyncio.to_thread(mark_backfilled, channel_slug)
    print(
        f"[{channel_slug}] Backfill complete! New clips saved this run: {total_added}"
    )


async def poll_recent_clips(session, channel_slug):
    url = f"https://kick.com/api/v2/channels/{channel_slug}/clips?sort=date&time=day"
    set_streamer_sync_phase(channel_slug, "clips", True)
    try:
        res = await session.get(url, timeout=15)
        if res.status_code != 200:
            return 0

        data = res.json()
        clips = data.get("clips", []) if isinstance(data, dict) else []
        if not clips:
            return 0

        return await asyncio.to_thread(save_clips_batch, channel_slug, clips)
    except Exception as e:
        print(f"[{channel_slug}] Error polling recent clips: {e}")
        return 0
    finally:
        set_streamer_sync_phase(channel_slug, "clips", False)


async def poll_channel_vods(session, channel_slug):
    url = f"https://kick.com/api/v2/channels/{channel_slug}/videos"
    set_streamer_sync_phase(channel_slug, "vods", True)
    try:
        res = await session.get(url, timeout=15)
        if res.status_code != 200:
            return 0

        data = res.json()
        vods = data if isinstance(data, list) else data.get("videos", [])
        if not vods:
            return 0

        return await asyncio.to_thread(save_vods_batch, channel_slug, vods)
    except Exception as e:
        print(f"[{channel_slug}] Error polling VODs: {e}")
        return 0
    finally:
        set_streamer_sync_phase(channel_slug, "vods", False)


async def sync_streamer_worker(semaphore, session, slug):
    async with semaphore:
        new_vods = await poll_channel_vods(session, slug)
        if new_vods > 0:
            print(f"[+] Saved {new_vods} new VOD(s) for {slug}")

        await asyncio.sleep(0.15)

        already_done = await asyncio.to_thread(is_backfilled, slug)
        saved_cursor = await asyncio.to_thread(get_backfill_cursor, slug)
        if not already_done or saved_cursor:
            await backfill_all_clips(session, slug)
        else:
            added = await poll_recent_clips(session, slug)
            if added > 0:
                print(f"[+] Caught {added} new clip(s) for {slug}")

        await asyncio.sleep(0.2)


async def sync_single_streamer_now(slug):
    semaphore = asyncio.Semaphore(1)
    async with AsyncSession(impersonate="chrome") as session:
        await sync_streamer_worker(semaphore, session, slug)


async def run_sweep(force=False):
    await asyncio.to_thread(reload_config_if_changed, False)
    cfg = get_config()
    poll_interval = cfg["poll_interval_seconds"]
    max_workers = cfg["max_concurrent_requests"]

    streamers = get_streamers()
    if not streamers:
        return

    now = time.monotonic()
    due = []
    for slug in streamers:
        last = last_polled.get(slug)
        if force or last is None or (now - last) >= poll_interval:
            last_polled[slug] = now
            due.append(slug)
    if not due:
        return

    semaphore = asyncio.Semaphore(max_workers)
    async with AsyncSession(impersonate="chrome") as session:
        tasks = [
            asyncio.create_task(sync_streamer_worker(semaphore, session, slug))
            for slug in due
        ]
        await asyncio.gather(*tasks)


async def async_poller_loop():
    while True:
        try:
            await run_sweep()
        except Exception as e:
            print(f"[poller] Sweep error: {e}")
        await asyncio.sleep(1.0)


async def config_watcher_loop():
    """Periodically checks config.json on disk so external edits or live changes are picked up."""
    while True:
        try:
            await asyncio.to_thread(reload_config_if_changed, False)
        except Exception as e:
            print(f"[config] Watcher error: {e}")
        await asyncio.sleep(1.0)


def start_background_loop():
    loop = asyncio.new_event_loop()
    asyncio.set_event_loop(loop)
    loop.run_until_complete(asyncio.gather(async_poller_loop(), live_status_loop(), config_watcher_loop()))


def parse_timestamp_for_sort(ts_str):
    if not ts_str:
        return 0.0
    try:
        cleaned = ts_str.strip().replace("Z", "+00:00")
        if " " in cleaned and "T" not in cleaned:
            cleaned = cleaned.replace(" ", "T")
        dt = datetime.fromisoformat(cleaned)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.timestamp()
    except Exception:
        return 0.0


# =============================================================================
#  Data helpers used by the desktop UI (replace the old Flask API routes)
# =============================================================================
PAGE_SIZE = 25


def recover_stale_recordings():
    """Recordings left 'recording'/'converting' by a previous run can never finish; settle them."""
    try:
        conn = get_db_connection()
        c = conn.cursor()
        rec_dir = get_config("recordings_dir")
        c.execute("SELECT livestream_id, file_name FROM recordings WHERE status IN ('recording', 'converting')")
        for lid, fname in c.fetchall():
            path = os.path.join(rec_dir, fname or "")
            if fname and os.path.exists(path) and os.path.getsize(path) > 0:
                c.execute("UPDATE recordings SET status = 'completed_ts' WHERE livestream_id = ?", (lid,))
            else:
                c.execute("UPDATE recordings SET status = 'failed' WHERE livestream_id = ?", (lid,))
        conn.commit()
        conn.close()
    except Exception as e:
        print(f"[REC] Could not recover stale recordings: {e}")


def get_fresh_live_status():
    """Live info for tracked streamers only, ignoring stale readings."""
    max_age = get_config("live_status_max_age_seconds") or 300
    tracked = set(get_streamers())
    now = time.time()
    result = {}
    for slug, info in list(live_status.items()):
        if slug not in tracked or not info.get("is_live"):
            continue
        if now - info.get("checked_at", 0) > max_age:
            continue
        result[slug] = dict(info)
    return result


def get_banned_streamers():
    max_age = get_config("live_status_max_age_seconds") or 300
    tracked = set(get_streamers())
    now = time.time()
    banned = set()
    for slug, info in list(live_status.items()):
        if slug not in tracked:
            continue
        if info.get("is_banned") and (now - info.get("checked_at", 0) <= max_age):
            banned.add(slug)
        elif info.get("is_banned"):
            info["is_banned"] = False
    return banned


def fetch_light_state():
    """Cheap, mostly in-memory state: live/banned/backup dots."""
    conn = get_db_connection()
    c = conn.cursor()
    bf_map = {r[0]: bool(r[1] == 1) for r in c.execute("SELECT channel_slug, backfilled FROM streamer_state").fetchall()}
    conn.close()
    tracked = get_streamers()
    all_known = set(tracked) | set(bf_map.keys())
    backup = {s: get_streamer_sync_state(s, bf_map.get(s, False)) for s in all_known}
    return {
        "live": get_fresh_live_status(),
        "banned": get_banned_streamers(),
        "backup": backup,
        "tracked": tracked,
    }


def list_all_vods():
    conn = get_db_connection()
    conn.row_factory = sqlite3.Row
    c = conn.cursor()
    unified = []

    c.execute("SELECT * FROM vods")
    for row in c.fetchall():
        d = dict(row)
        d["source_type"] = "kick_vod"
        d["rec_status"] = ""
        d["file_name"] = ""
        d["sort_ts"] = parse_timestamp_for_sort(d.get("created_at"))
        unified.append(d)

    c.execute("SELECT * FROM recordings WHERE status != 'failed'")
    for row in c.fetchall():
        rec = dict(row)
        file_name = rec.get("file_name") or ""
        unified.append({
            "vod_uuid": f"local_{rec.get('livestream_id')}",
            "vod_id": str(rec.get("livestream_id") or ""),
            "channel_slug": rec.get("channel_slug"),
            "title": rec.get("title") or "Recorded Live Stream",
            "created_at": rec.get("started_at") or "",
            "duration": rec.get("duration") or 0,
            "views": 0,
            "is_live": 1 if rec.get("status") == "recording" else 0,
            "thumbnail_url": rec.get("thumbnail_url") or "",
            "source_url": f"/stream_recording/{file_name}" if file_name else "",
            "source_type": "local_recording",
            "rec_status": rec.get("status") or "",
            "file_name": file_name,
            "sort_ts": parse_timestamp_for_sort(rec.get("started_at")),
        })
    conn.close()
    unified.sort(key=lambda x: x["sort_ts"], reverse=True)
    return unified


def fetch_full_state():
    state = fetch_light_state()
    conn = get_db_connection()
    c = conn.cursor()
    counts = {}
    for ch, cnt in c.execute(
        "SELECT channel_slug, COUNT(*) FROM clips WHERE channel_slug IS NOT NULL AND channel_slug != '' GROUP BY channel_slug"
    ).fetchall():
        counts[ch] = cnt
    conn.close()
    state["clip_counts"] = counts
    state["vods"] = list_all_vods()
    return state


def _matches_clip_query(d, q_trim, field):
    if not q_trim:
        return True
    title = (d.get("title") or "").lower()
    creator = (d.get("creator_username") or "").lower()
    channel = (d.get("channel_slug") or "").lower()
    if field == "creator":
        return q_trim in creator
    if field == "creator_exact":
        return creator == q_trim
    if field == "title":
        return q_trim in title
    if field == "channel":
        return q_trim in channel
    return (q_trim in title) or (q_trim in creator) or (q_trim in channel)


def query_clips(slug="", q="", field="all", page=1, page_size=PAGE_SIZE):
    q_trim = (q or "").strip().lower()
    slug_filter = normalize_slug(slug) if slug else ""
    conn = get_db_connection()
    conn.row_factory = sqlite3.Row
    c = conn.cursor()
    if slug_filter:
        c.execute("SELECT * FROM clips WHERE LOWER(channel_slug) = ?", (slug_filter,))
    else:
        c.execute("SELECT * FROM clips")
    rows = []
    for row in c.fetchall():
        d = dict(row)
        if _matches_clip_query(d, q_trim, field):
            d["sort_ts"] = parse_timestamp_for_sort(d.get("created_at"))
            rows.append(d)
    conn.close()
    rows.sort(key=lambda x: x["sort_ts"], reverse=True)
    total = len(rows)
    total_pages = max(1, (total + page_size - 1) // page_size)
    page = max(1, min(page, total_pages))
    start = (page - 1) * page_size
    return {"clips": rows[start:start + page_size], "page": page, "total": total, "total_pages": total_pages}


def get_streamer_details():
    slugs = get_streamers()
    live_now = get_fresh_live_status()
    banned_now = get_banned_streamers()
    poll_interval = get_config("poll_interval_seconds")
    conn = get_db_connection()
    c = conn.cursor()
    details = []
    for slug in slugs:
        c.execute("SELECT COUNT(*) FROM clips WHERE channel_slug = ?", (slug,))
        clip_count = c.fetchone()[0]
        c.execute("SELECT COUNT(*) FROM vods WHERE channel_slug = ?", (slug,))
        vod_count = c.fetchone()[0]
        c.execute("SELECT COUNT(*) FROM recordings WHERE channel_slug = ? AND status != 'failed'", (slug,))
        rec_count = c.fetchone()[0]
        c.execute("SELECT backfilled FROM streamer_state WHERE channel_slug = ?", (slug,))
        bf_row = c.fetchone()
        details.append({
            "slug": slug,
            "clip_count": clip_count,
            "vod_count": vod_count + rec_count,
            "backfilled": bool(bf_row and bf_row[0] == 1),
            "poll_interval": poll_interval,
            "is_live": slug in live_now,
            "is_banned": slug in banned_now,
        })
    conn.close()
    return details


def add_streamer(raw):
    """Add a streamer to the tracked list and start syncing it. Raises ValueError with a user-facing message."""
    slug = normalize_slug(raw)
    if not slug:
        raise ValueError("Invalid streamer username or Kick URL.")
    max_streamers = get_config("max_streamers")
    current = get_streamers()
    if slug in current:
        raise ValueError(f'"{slug}" is already in your tracked list.')
    if len(current) >= max_streamers:
        raise ValueError(f"Maximum limit of {max_streamers} streamers reached.")
    current.append(slug)
    save_streamers_list(current)
    last_polled[slug] = time.monotonic()

    def kick_off():
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        loop.run_until_complete(sync_single_streamer_now(slug))

    threading.Thread(target=kick_off, daemon=True).start()
    return slug


def remove_streamer(slug):
    norm = normalize_slug(slug)
    current = get_streamers()
    save_streamers_list([s for s in current if s != norm])
    return norm


def trigger_full_sync():
    def run_once():
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        loop.run_until_complete(run_sweep(force=True))

    threading.Thread(target=run_once, daemon=True).start()


def fetch_active_chatters_detail(slug):
    """Fetched on demand when the Views button is clicked. Nothing is stored."""
    norm = normalize_slug(slug)
    info = live_status.get(norm) or {}
    channel_id = info.get("channel_id")
    if not info.get("is_live") or not channel_id:
        raise ValueError("This streamer is not live right now (or hasn't been checked yet).")
    res = curl_requests.get(
        f"https://web.kick.com/api/v1/channels/{channel_id}/chat/active-chatters",
        impersonate="chrome",
        timeout=20,
        headers={"Referer": "https://kick.com/", "Origin": "https://kick.com"},
    )
    if res.status_code != 200:
        raise ValueError(f"Kick returned HTTP {res.status_code}.")
    payload = res.json()
    inner = payload.get("data") if isinstance(payload, dict) else None
    if not isinstance(inner, dict):
        raise ValueError("Unexpected response from Kick.")

    def clean(entries):
        out = []
        for e in entries if isinstance(entries, list) else []:
            if isinstance(e, dict):
                out.append({
                    "username": str(e.get("username") or e.get("slug") or ""),
                    "slug": str(e.get("slug") or "").lstrip("@"),
                    "profile_picture": str(e.get("profile_picture") or ""),
                })
        return out

    groups = [
        {"key": "moderators", "label": "Moderators", "users": clean(inner.get("moderators"))},
        {"key": "vips", "label": "VIPs", "users": clean(inner.get("vips"))},
        {"key": "ogs", "label": "OGs", "users": clean(inner.get("ogs"))},
        {"key": "bots", "label": "Bots", "users": clean(inner.get("bots"))},
        {"key": "chatters", "label": "Chatters", "users": clean(inner.get("chatters"))},
    ]
    total = inner.get("total_count")
    if not isinstance(total, (int, float)) or isinstance(total, bool):
        total = sum(len(g["users"]) for g in groups)
    return {"streamer": norm, "total_count": int(total), "groups": groups}


# =============================================================================
#  DESKTOP UI (PySide6)
# =============================================================================
import html as _html
import sys
from collections import OrderedDict

import shiboken6
from PySide6.QtCore import QCoreApplication, QObject, QRect, QSize, Qt, QTimer, QUrl, Signal
from PySide6.QtGui import QColor, QDesktopServices, QFont, QGuiApplication, QPainter, QPalette, QPixmap
from PySide6.QtMultimedia import QAudioOutput, QMediaPlayer
from PySide6.QtMultimediaWidgets import QVideoWidget
from PySide6.QtNetwork import QNetworkAccessManager, QNetworkReply, QNetworkRequest
from PySide6.QtWebEngineCore import QWebEnginePage, QWebEngineProfile, QWebEngineSettings
from PySide6.QtWebEngineWidgets import QWebEngineView
from PySide6.QtWidgets import (
    QApplication,
    QCheckBox,
    QComboBox,
    QDialog,
    QFileDialog,
    QFrame,
    QGridLayout,
    QHBoxLayout,
    QLabel,
    QLineEdit,
    QMainWindow,
    QMessageBox,
    QPushButton,
    QScrollArea,
    QSizePolicy,
    QSlider,
    QSpinBox,
    QVBoxLayout,
    QWidget,
)

GREEN = "#53fc18"
BLUE = "#38bdf8"

QSS = """
QMainWindow, QDialog { background: #0b0e0f; }
QToolTip { background: #191d20; color: #e5e7eb; border: 1px solid #3f474e; padding: 4px; }
QLineEdit, QSpinBox, QComboBox {
    background: #191d20; border: 1px solid #2e3438; color: #fff; padding: 7px 10px; border-radius: 6px;
}
QLineEdit:focus, QSpinBox:focus { border-color: #53fc18; }
QComboBox::drop-down { border: none; width: 22px; }
QComboBox QAbstractItemView {
    background: #191d20; color: #fff; selection-background-color: #2b3136; border: 1px solid #2e3438; outline: 0;
}
QPushButton {
    background: #2b3136; color: #fff; border: 1px solid #3f474e; padding: 7px 14px; border-radius: 6px; font-weight: bold;
}
QPushButton:hover { border-color: #53fc18; color: #53fc18; }
QPushButton:disabled { color: #6b7280; border-color: #2a2f35; }
QPushButton#sync { background: #53fc18; color: #000; border: none; }
QPushButton#sync:hover { background: #45d612; color: #000; }
QPushButton#close { background: #ef4444; color: #fff; border: none; }
QPushButton#close:hover { background: #dc2626; color: #fff; }
QPushButton#remove { background: #3f1d1d; color: #f87171; border: 1px solid #7f1d1d; padding: 5px 10px; }
QPushButton#remove:hover { background: #ef4444; color: #fff; }
QPushButton#copy { color: #53fc18; padding: 6px 12px; }
QPushButton#livejump { background: #53fc18; color: #000; border: none; padding: 6px 12px; font-weight: 800; }
QPushButton#livejump:hover { background: #45d612; }
QPushButton#pager { padding: 6px 12px; }
QPushButton#pager:hover:!disabled { border-color: #53fc18; color: #53fc18; }
QPushButton#pagerNext:hover:!disabled { background: #53fc18; color: #000; }
QPushButton#secClips, QPushButton#secVods, QPushButton#secLive {
    background: #24292e; color: #d1d5db; border: 1px solid #383f47; padding: 5px 11px; font-size: 12px;
}
QPushButton#secClips:hover { border-color: #53fc18; color: #53fc18; }
QPushButton#secVods:hover { border-color: #38bdf8; color: #38bdf8; }
QPushButton#secClips[active="true"] { background: #53fc18; color: #000; border-color: #53fc18; }
QPushButton#secVods[active="true"] { background: #38bdf8; color: #000; border-color: #38bdf8; }
QPushButton#liveBadge {
    background: #53fc18; color: #000; border: none; border-radius: 4px; padding: 2px 9px; font-size: 11px; font-weight: 800;
}
QPushButton#liveBadge:hover { background: #45d612; color: #000; }
QPushButton#viewsBtn {
    background: #1c2024; color: #53fc18; border: 1px solid #3f474e; border-radius: 4px; padding: 2px 8px;
    font-size: 11px; font-weight: 800;
}
QPushButton#viewsBtn:hover { border-color: #53fc18; background: #232a2f; }
QFrame#card { background: #14171a; border: 1px solid #23272b; border-radius: 8px; }
QFrame#shead { background: #191d20; border: none; border-radius: 8px; }
QFrame#shead:hover { background: #202529; }
QFrame#clipcard { background: #1c2024; border: 1px solid #2a2f35; border-radius: 6px; }
QFrame#clipcard:hover { border-color: #53fc18; }
QFrame#vodcard { background: #1c2024; border: 1px solid #2a2f35; border-radius: 6px; }
QFrame#vodcard:hover { border-color: #38bdf8; }
QFrame#miniclip { background: #1c2024; border: 1px solid #2a2f35; border-radius: 6px; }
QFrame#miniclip:hover { border-color: #53fc18; }
QFrame#panel { background: #111417; border: 1px solid #23272b; border-radius: 8px; }
QFrame#livepanel { background: #111417; border-top: 1px solid #23272b; border-radius: 0; }
QFrame#summary { background: #14171a; border: 1px solid #23272b; border-left: 3px solid #53fc18; border-radius: 6px; }
QFrame#togglewrap { background: #191d20; border: 1px solid #2e3438; border-radius: 6px; }
QFrame#settingrow, QFrame#streamerrow { background: #1c2024; border: 1px solid #2a2f35; border-radius: 6px; }
QFrame#overlaybar { background: #181c20; border: 1px solid #2b3136; border-radius: 6px; }
QScrollArea { border: none; background: transparent; }
QScrollBar:vertical { background: #0b0e0f; width: 12px; margin: 0; }
QScrollBar::handle:vertical { background: #2e3438; border-radius: 5px; min-height: 30px; }
QScrollBar::handle:vertical:hover { background: #3f474e; }
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0; }
QCheckBox { spacing: 8px; }
QCheckBox::indicator { width: 16px; height: 16px; border: 1px solid #4b5563; border-radius: 3px; background: #191d20; }
QCheckBox::indicator:checked { background: #53fc18; border-color: #53fc18; }
QStatusBar { color: #9ca3af; }
QSlider::groove:horizontal { height: 4px; background: #2e3438; border-radius: 2px; }
QSlider::sub-page:horizontal { background: #53fc18; border-radius: 2px; }
QSlider::handle:horizontal { background: #53fc18; width: 12px; margin: -5px 0; border-radius: 6px; }
QSlider:disabled::sub-page:horizontal { background: #3f474e; }
QSlider:disabled::handle:horizontal { background: #3f474e; }
"""


def apply_dark_palette(app):
    pal = QPalette()
    R = QPalette.ColorRole
    pal.setColor(R.Window, QColor("#0b0e0f"))
    pal.setColor(R.WindowText, QColor("#e5e7eb"))
    pal.setColor(R.Base, QColor("#191d20"))
    pal.setColor(R.AlternateBase, QColor("#14171a"))
    pal.setColor(R.Text, QColor("#e5e7eb"))
    pal.setColor(R.Button, QColor("#2b3136"))
    pal.setColor(R.ButtonText, QColor("#ffffff"))
    pal.setColor(R.ToolTipBase, QColor("#191d20"))
    pal.setColor(R.ToolTipText, QColor("#e5e7eb"))
    pal.setColor(R.Highlight, QColor(GREEN))
    pal.setColor(R.HighlightedText, QColor("#000000"))
    pal.setColor(R.Link, QColor("#e5e7eb"))
    app.setPalette(pal)


# ----------------------------------------------------------------------------
# Small helpers
# ----------------------------------------------------------------------------
class _Bridge(QObject):
    """Lets worker threads run a callable on the UI thread."""
    call = Signal(object)

    def __init__(self):
        super().__init__()
        self.call.connect(self._run, Qt.ConnectionType.QueuedConnection)

    def _run(self, fn):
        try:
            fn()
        except Exception as e:
            print(f"[ui] callback error: {e!r}")


_bridge = None
_images = None


def run_bg(fn, on_done=None, on_error=None):
    def task():
        try:
            res = fn()
        except Exception as e:
            if on_error:
                _bridge.call.emit(lambda e=e: on_error(e))
            else:
                print(f"[ui] background task failed: {e!r}")
            return
        if on_done:
            _bridge.call.emit(lambda: on_done(res))

    threading.Thread(target=task, daemon=True).start()


def alive(w):
    return w is not None and shiboken6.isValid(w)


def esc(v):
    return _html.escape(str(v if v is not None else ""))


def fmt_duration(val):
    try:
        val = float(val or 0)
    except (TypeError, ValueError):
        return "0s"
    if val <= 0:
        return "0s"
    total = int(val // 1000) if val > 86400 else int(val)
    h, m, s = total // 3600, (total % 3600) // 60, total % 60
    if h > 0:
        return f"{h}h {m}m"
    if m > 0:
        return f"{m}m {s}s"
    return f"{s}s"


def fmt_dt(ts):
    if not ts:
        return ""
    t = parse_timestamp_for_sort(ts)
    if not t:
        return str(ts)
    try:
        d = datetime.fromtimestamp(t)
        return d.strftime("%b %d, %Y ") + d.strftime("%I:%M %p").lstrip("0")
    except Exception:
        return str(ts)


def clear_layout(layout):
    while layout.count():
        item = layout.takeAt(0)
        w = item.widget()
        if w is not None:
            w.setParent(None)
            w.deleteLater()
        elif item.layout() is not None:
            clear_layout(item.layout())


def styled_label(text="", css="", wrap=False, rich=False):
    lb = QLabel(text)
    if css:
        lb.setStyleSheet(css)
    lb.setWordWrap(wrap)
    if rich:
        lb.setTextFormat(Qt.TextFormat.RichText)
    return lb


def repolish(w):
    w.style().unpolish(w)
    w.style().polish(w)


class ElidedLabel(QLabel):
    def __init__(self, text="", css="", parent=None):
        super().__init__(parent)
        self._full = text or ""
        self.setToolTip(self._full)
        self.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        self.setMinimumWidth(10)
        if css:
            self.setStyleSheet(css)

    def setFullText(self, text):
        self._full = text or ""
        self.setToolTip(self._full)
        self.update()

    def sizeHint(self):
        return QSize(40, self.fontMetrics().height() + 6)

    def minimumSizeHint(self):
        return QSize(10, self.fontMetrics().height() + 6)

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setPen(self.palette().color(QPalette.ColorRole.WindowText))
        p.setFont(self.font())
        txt = self.fontMetrics().elidedText(self._full, Qt.TextElideMode.ElideRight, self.width())
        p.drawText(self.rect(), int(Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft), txt)


class ClickableFrame(QFrame):
    clicked = Signal()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and self.rect().contains(e.position().toPoint()):
            self.clicked.emit()
        super().mouseReleaseEvent(e)


class ImageLoader(QObject):
    """Downloads thumbnails/avatars once and hands the pixmap to any widget with set_pixmap()."""

    def __init__(self):
        super().__init__()
        self.nam = QNetworkAccessManager(self)
        self.cache = OrderedDict()
        self.pending = {}

    def request(self, url, widget):
        if not url or not alive(widget):
            return
        if url.startswith("/stream_recording/"):
            path = os.path.join(get_config("recordings_dir"), url.split("/stream_recording/", 1)[1])
            pm = self.cache.get(url)
            if pm is None:
                pm = QPixmap(path)
                if pm.isNull():
                    return
                self._store(url, pm)
            widget.set_pixmap(pm)
            return
        pm = self.cache.get(url)
        if pm is not None:
            self.cache.move_to_end(url)
            widget.set_pixmap(pm)
            return
        if url in self.pending:
            self.pending[url].append(widget)
            return
        self.pending[url] = [widget]
        req = QNetworkRequest(QUrl(url))
        req.setRawHeader(b"User-Agent", b"Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36")
        req.setRawHeader(b"Referer", b"https://kick.com/")
        req.setAttribute(QNetworkRequest.Attribute.RedirectPolicyAttribute, QNetworkRequest.RedirectPolicy.NoLessSafeRedirectPolicy)
        reply = self.nam.get(req)
        reply.finished.connect(lambda r=reply, u=url: self._done(r, u))

    def _store(self, url, pm):
        self.cache[url] = pm
        while len(self.cache) > 600:
            self.cache.popitem(last=False)

    def _done(self, reply, url):
        widgets = self.pending.pop(url, [])
        try:
            if reply.error() == QNetworkReply.NetworkError.NoError:
                pm = QPixmap()
                if pm.loadFromData(bytes(reply.readAll())) and not pm.isNull():
                    self._store(url, pm)
                    for w in widgets:
                        if alive(w):
                            w.set_pixmap(pm)
        finally:
            reply.deleteLater()


class ThumbWidget(QWidget):
    """16:9 thumbnail with duration badge and optional status tag, painted by hand."""

    def __init__(self, label="", duration="", tag=None, parent=None):
        super().__init__(parent)
        self.label, self.duration, self.tag = label, duration, tag
        self.pm = None
        self._scaled = None
        self._scaled_for = None
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)

    def set_pixmap(self, pm):
        self.pm = pm
        self._scaled = None
        self.update()

    def paintEvent(self, _e):
        p = QPainter(self)
        r = self.rect()
        p.fillRect(r, QColor("#0f1215"))
        if self.pm is not None and not self.pm.isNull() and r.width() > 0 and r.height() > 0:
            if self._scaled is None or self._scaled_for != r.size():
                sc = self.pm.scaled(r.size(), Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                x, y = (sc.width() - r.width()) // 2, (sc.height() - r.height()) // 2
                self._scaled = sc.copy(x, y, r.width(), r.height())
                self._scaled_for = r.size()
            p.drawPixmap(0, 0, self._scaled)
        else:
            p.setPen(QColor("#4b5563"))
            p.drawText(r, int(Qt.AlignmentFlag.AlignCenter), self.label)
        f = QFont(self.font())
        f.setPointSizeF(max(7.0, f.pointSizeF() - 1.5))
        p.setFont(f)
        fm = p.fontMetrics()
        if self.duration:
            tw = fm.horizontalAdvance(self.duration) + 12
            box = QRect(r.width() - tw - 6, r.height() - fm.height() - 10, tw, fm.height() + 4)
            p.fillRect(box, QColor(0, 0, 0, 215))
            p.setPen(QColor("#ffffff"))
            p.drawText(box, int(Qt.AlignmentFlag.AlignCenter), self.duration)
        if self.tag:
            text, color = self.tag
            f2 = QFont(f)
            f2.setBold(True)
            p.setFont(f2)
            tw = p.fontMetrics().horizontalAdvance(text) + 12
            box = QRect(6, 6, tw, p.fontMetrics().height() + 4)
            p.fillRect(box, QColor(color))
            p.setPen(QColor("#ffffff"))
            p.drawText(box, int(Qt.AlignmentFlag.AlignCenter), text)


class AvatarLabel(QLabel):
    def __init__(self, size=26):
        super().__init__()
        self._size = size
        self.setFixedSize(size, size)
        self.setStyleSheet(f"background:#0f1215; border-radius:{size // 2}px;")

    def set_pixmap(self, pm):
        sc = pm.scaled(self._size, self._size, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
        out = QPixmap(self._size, self._size)
        out.fill(Qt.GlobalColor.transparent)
        p = QPainter(out)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        from PySide6.QtGui import QPainterPath
        path = QPainterPath()
        path.addEllipse(0, 0, self._size, self._size)
        p.setClipPath(path)
        p.drawPixmap((self._size - sc.width()) // 2, (self._size - sc.height()) // 2, sc)
        p.end()
        self.setPixmap(out)


# ----------------------------------------------------------------------------
# Media cards, grid and pager
# ----------------------------------------------------------------------------
class MediaCard(QFrame):
    clicked = Signal(object, str)
    creatorClicked = Signal(str)
    streamerClicked = Signal(str)

    def __init__(self, item, kind, show_streamer=False):
        super().__init__()
        self.item, self.kind = item, kind
        self.setObjectName("clipcard" if kind == "clip" else "vodcard")
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        v = QVBoxLayout(self)
        v.setContentsMargins(1, 1, 1, 1)
        v.setSpacing(0)

        tag = None
        if kind == "clip":
            label = "CLIP"
        else:
            local = item.get("source_type") == "local_recording"
            label = "LOCAL MP4 VOD" if local else "KICK VOD"
            st = item.get("rec_status")
            if local:
                if st == "recording":
                    tag = ("● RECORDING LIVE", "#ef4444")
                elif st == "converting":
                    tag = ("CONVERTING MP4", "#ca8a04")
                elif st == "completed_ts":
                    tag = ("LOCAL TS", "#16a34a")
                else:
                    tag = ("LOCAL MP4", "#16a34a")
            elif item.get("is_live"):
                tag = ("LIVE / RECORDING", "#ef4444")

        self.thumb = ThumbWidget(label, fmt_duration(item.get("duration")), tag)
        v.addWidget(self.thumb)

        info = QWidget()
        il = QVBoxLayout(info)
        il.setContentsMargins(10, 10, 10, 10)
        il.setSpacing(6)
        title = item.get("title") or ("Untitled Clip" if kind == "clip" else "Untitled VOD")
        il.addWidget(ElidedLabel(title, "font-weight:600; font-size:14px; color:#e5e7eb;"))

        row = QHBoxLayout()
        row.setSpacing(8)
        left = QVBoxLayout()
        left.setSpacing(2)
        grey = "color:#9ca3af; font-size:12px;"
        if kind == "clip":
            if show_streamer:
                s = styled_label(f'<a href="s" style="text-decoration:underline;"><b>{esc(item.get("channel_slug") or "Unknown")}</b></a>', grey, rich=True)
                s.setTextInteractionFlags(Qt.TextInteractionFlag.LinksAccessibleByMouse)
                s.linkActivated.connect(lambda _l: self.streamerClicked.emit(item.get("channel_slug") or ""))
                s.setCursor(Qt.CursorShape.PointingHandCursor)
                left.addWidget(s)
            c = styled_label(f'Clipped by: <a href="c" style="text-decoration:underline;"><b>{esc(item.get("creator_username") or "Unknown")}</b></a>', grey, rich=True)
            c.setTextInteractionFlags(Qt.TextInteractionFlag.LinksAccessibleByMouse)
            c.linkActivated.connect(lambda _l: self.creatorClicked.emit(item.get("creator_username") or ""))
            left.addWidget(c)
        else:
            if item.get("source_type") == "local_recording":
                left.addWidget(styled_label("Source: <b>Local MP4</b>", grey, rich=True))
            else:
                left.addWidget(styled_label(f"Views: <b>{esc(item.get('views') or 0)}</b>", grey, rich=True))
        row.addLayout(left, 1)
        date = styled_label(fmt_dt(item.get("created_at")), grey)
        date.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignTop)
        row.addWidget(date)
        il.addLayout(row)
        v.addWidget(info)

        _images.request(item.get("thumbnail_url") or "", self.thumb)

    def set_card_width(self, w):
        self.setFixedWidth(w)
        self.thumb.setFixedHeight(max(40, int((w - 2) * 9 / 16)))

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and self.rect().contains(e.position().toPoint()):
            self.clicked.emit(self.item, self.kind)
        super().mouseReleaseEvent(e)


class Pager(QWidget):
    def __init__(self, page, total_pages, total, unit, on_prev, on_next):
        super().__init__()
        h = QHBoxLayout(self)
        h.setContentsMargins(0, 10, 0, 0)
        start = 0 if total == 0 else (page - 1) * PAGE_SIZE + 1
        end = min(total, page * PAGE_SIZE)
        h.addWidget(styled_label(
            f"Showing <b>{start}–{end}</b> of <b>{total}</b> {unit} (Page <b>{page}</b> of <b>{total_pages}</b>)",
            "color:#9ca3af; font-size:13px;", rich=True))
        h.addStretch()
        prev = QPushButton(f"Previous {PAGE_SIZE}")
        prev.setObjectName("pager")
        prev.setEnabled(page > 1)
        prev.clicked.connect(on_prev)
        nxt = QPushButton(f"Next {PAGE_SIZE}")
        nxt.setObjectName("pagerNext")
        nxt.setProperty("class", "pager")
        nxt.setEnabled(page < total_pages)
        nxt.clicked.connect(on_next)
        h.addWidget(prev)
        h.addWidget(nxt)

    @staticmethod
    def needed(total, total_pages):
        return not (total <= PAGE_SIZE and total_pages <= 1)


class CardGrid(QWidget):
    """Responsive grid of fixed-column MediaCards with an optional footer (pager)."""

    def __init__(self, min_card_w=260, gap=15):
        super().__init__()
        self.min_w, self.gap = min_card_w, gap
        self.grid = QGridLayout(self)
        self.grid.setContentsMargins(0, 0, 0, 0)
        self.grid.setSpacing(gap)
        self.cards, self.footer, self.message = [], None, None
        self._last = None

    def _detach_all(self):
        while self.grid.count():
            self.grid.takeAt(0)

    def _drop(self):
        self._detach_all()
        for w in self.cards:
            w.setParent(None)
            w.deleteLater()
        for w in (self.footer, self.message):
            if w is not None:
                w.setParent(None)
                w.deleteLater()
        self.cards, self.footer, self.message = [], None, None

    def set_message(self, text):
        self._drop()
        self.message = styled_label(text, "color:#9ca3af; font-size:13px;")
        self.grid.addWidget(self.message, 0, 0)
        self._last = None

    def set_cards(self, cards, footer=None):
        self._drop()
        self.cards, self.footer = list(cards), footer
        self._last = None
        self._relayout(force=True)

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self._relayout()

    def _relayout(self, force=False):
        if not self.cards:
            return
        avail = max(self.width(), self.min_w)
        cols = max(1, (avail + self.gap) // (self.min_w + self.gap))
        card_w = max(120, (avail - (cols - 1) * self.gap) // cols)
        if not force and self._last == (cols, card_w):
            return
        self._last = (cols, card_w)
        self._detach_all()
        for c in range(40):
            self.grid.setColumnStretch(c, 0)
        for i, card in enumerate(self.cards):
            card.set_card_width(card_w)
            self.grid.addWidget(card, i // cols, i % cols)
            card.show()
        if self.footer is not None:
            self.grid.addWidget(self.footer, (len(self.cards) + cols - 1) // cols, 0, 1, cols)
            self.footer.show()
        self.grid.setColumnStretch(cols, 1)


# ----------------------------------------------------------------------------
# Embedded browser pieces (Kick's own player/chat need a real browser engine)
# ----------------------------------------------------------------------------
_web_profile = None


def get_web_profile():
    global _web_profile
    if _web_profile is None:
        _web_profile = QWebEngineProfile("kick_archive", QCoreApplication.instance())
        ua = re.sub(r"\s*QtWebEngine/[\d.]+", "", _web_profile.httpUserAgent())
        _web_profile.setHttpUserAgent(ua)
        s = _web_profile.settings()
        s.setAttribute(QWebEngineSettings.WebAttribute.PlaybackRequiresUserGesture, False)
        s.setAttribute(QWebEngineSettings.WebAttribute.FullScreenSupportEnabled, True)
    return _web_profile


def make_web_view(parent=None):
    view = QWebEngineView(parent)
    view.setPage(QWebEnginePage(get_web_profile(), view))
    view.setStyleSheet("background:#000;")
    return view


# ----------------------------------------------------------------------------
# Native video player (QtMultimedia / FFmpeg).  The embedded Chromium that ships
# with PySide6 has no H.264/AAC decoder, so Kick video cannot play inside it.
# ----------------------------------------------------------------------------
def fetch_hls_variants(url):
    """Read an HLS master playlist and return its quality levels (empty if it is a plain media playlist)."""
    r = curl_requests.get(url, impersonate="chrome", timeout=15,
                          headers={"Referer": "https://kick.com/", "Origin": "https://kick.com"})
    lines = r.text.splitlines()
    out = []
    for i, line in enumerate(lines):
        if not line.startswith("#EXT-X-STREAM-INF"):
            continue
        res = re.search(r"RESOLUTION=(\d+)x(\d+)", line)
        bw = re.search(r"BANDWIDTH=(\d+)", line)
        uri = next((x.strip() for x in lines[i + 1:] if x.strip() and not x.startswith("#")), None)
        if not uri:
            continue
        bwv = int(bw.group(1)) if bw else 0
        name = (f"{res.group(2)}p" if res else "stream") + (f" ({bwv / 1e6:.1f} Mbps)" if bwv else "")
        out.append({"name": name, "url": urljoin(url, uri), "bw": bwv})
    out.sort(key=lambda x: x["bw"], reverse=True)
    return out


def fmt_ms(ms):
    s = max(0, int(ms // 1000))
    h, m, sec = s // 3600, (s % 3600) // 60, s % 60
    return f"{h}:{m:02d}:{sec:02d}" if h else f"{m}:{sec:02d}"


class ClickVideo(QVideoWidget):
    clicked = Signal()
    doubleClicked = Signal()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.clicked.emit()
        super().mouseReleaseEvent(e)

    def mouseDoubleClickEvent(self, e):
        self.doubleClicked.emit()


class PlayerPane(QWidget):
    """Video area + transport controls for clips, VODs, local recordings and live HLS."""
    resumeRequested = Signal()

    def __init__(self, live=False, browser_slug=None):
        super().__init__()
        self.is_live_pane = live
        self.browser_slug = browser_slug
        self._url = ""
        self._live = False
        self._retries = 0
        self._token = 0
        self._variants = []
        self._pending_seek = None
        self._dragging = False

        v = QVBoxLayout(self)
        v.setContentsMargins(0, 0, 0, 0)
        v.setSpacing(6)

        self.overlay_bar = QFrame()
        self.overlay_bar.setObjectName("overlaybar")
        ob = QHBoxLayout(self.overlay_bar)
        ob.setContentsMargins(12, 6, 12, 6)
        self.overlay_title = ElidedLabel("Clip Preview", "font-weight:700; font-size:12px;")
        self.overlay_meta = styled_label("", "color:#9ca3af; font-size:11px;")
        resume = QPushButton("Resume Live")
        resume.setObjectName("close")
        resume.clicked.connect(self.resumeRequested.emit)
        ob.addWidget(self.overlay_title, 1)
        ob.addWidget(self.overlay_meta)
        ob.addWidget(resume)
        self.overlay_bar.hide()
        v.addWidget(self.overlay_bar)

        self.video = ClickVideo()
        self.video.setMinimumHeight(300)
        self.video.setStyleSheet("background:#000;")
        self.video.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        v.addWidget(self.video, 1)

        self.player = QMediaPlayer(self)
        self.audio = QAudioOutput(self)
        self.audio.setVolume(0.8)
        self.player.setAudioOutput(self.audio)
        self.player.setVideoOutput(self.video)

        # transport
        tr = QHBoxLayout()
        tr.setSpacing(8)
        self.play_btn = QPushButton("Pause")
        self.play_btn.setObjectName("pager")
        self.play_btn.setFixedWidth(70)
        self.slider = QSlider(Qt.Orientation.Horizontal)
        self.slider.setRange(0, 0)
        self.time_lbl = styled_label("0:00 / 0:00", "color:#9ca3af; font-size:12px;")
        self.mute_btn = QPushButton("Mute")
        self.mute_btn.setObjectName("pager")
        self.vol = QSlider(Qt.Orientation.Horizontal)
        self.vol.setRange(0, 100)
        self.vol.setValue(80)
        self.vol.setFixedWidth(90)
        self.fs_btn = QPushButton("Fullscreen")
        self.fs_btn.setObjectName("pager")
        for w in (self.play_btn, self.slider, self.time_lbl, self.mute_btn, self.vol, self.fs_btn):
            tr.addWidget(w, 1 if w is self.slider else 0)
        v.addLayout(tr)

        self.status = styled_label(
            "", "padding:8px 12px; border-radius:6px; background:#1c2024; border:1px solid #2e3438; color:#cbd5e1;", wrap=True)
        self.status.hide()
        v.addWidget(self.status)

        ctl = QHBoxLayout()
        ctl.setSpacing(8)
        self.jump_btn = QPushButton("Jump to Live")
        self.jump_btn.setObjectName("livejump")
        self.jump_btn.hide()
        self.copy_btn = QPushButton("Copy Direct .m3u8 URL")
        self.copy_btn.setObjectName("copy")
        self.browser_btn = QPushButton("Open on Kick in Browser")
        self.browser_btn.setObjectName("copy")
        self.browser_btn.setVisible(bool(browser_slug))
        self.quality = QComboBox()
        self.quality.hide()
        ctl.addWidget(self.jump_btn)
        ctl.addWidget(self.copy_btn)
        ctl.addWidget(self.browser_btn)
        ctl.addWidget(self.quality)
        ctl.addStretch()
        v.addLayout(ctl)

        # wiring
        self.play_btn.clicked.connect(self.toggle_pause)
        self.video.clicked.connect(self.toggle_pause)
        self.video.doubleClicked.connect(self.toggle_fullscreen)
        self.fs_btn.clicked.connect(self.toggle_fullscreen)
        self.mute_btn.clicked.connect(self._toggle_mute)
        self.vol.valueChanged.connect(lambda x: self.audio.setVolume(x / 100.0))
        self.slider.sliderPressed.connect(lambda: setattr(self, "_dragging", True))
        self.slider.sliderReleased.connect(self._seek_released)
        self.slider.sliderMoved.connect(lambda ms: self.time_lbl.setText(f"{fmt_ms(ms)} / {fmt_ms(self.player.duration())}"))
        self.jump_btn.clicked.connect(self.jump_to_live)
        self.copy_btn.clicked.connect(self.copy_url)
        self.browser_btn.clicked.connect(lambda: QDesktopServices.openUrl(QUrl(f"https://kick.com/{quote(self.browser_slug)}")))
        self.quality.activated.connect(lambda _i: self._pick_quality(self.quality.currentData()))
        self.player.positionChanged.connect(self._on_position)
        self.player.durationChanged.connect(self._on_duration)
        self.player.playbackStateChanged.connect(self._on_state)
        self.player.mediaStatusChanged.connect(self._on_media_status)
        self.player.errorOccurred.connect(self._on_error)

    # ---- UI helpers
    def set_status(self, text, error=False):
        if not text:
            self.status.hide()
            return
        self.status.setStyleSheet(
            "padding:8px 12px; border-radius:6px; background:#1c2024; border:1px solid #2e3438; "
            f"color:{'#f87171' if error else '#cbd5e1'};")
        self.status.setText(text)
        self.status.show()

    def show_overlay(self, title, meta):
        self.overlay_title.setFullText(title)
        self.overlay_meta.setText(meta)
        self.overlay_bar.show()

    def hide_overlay(self):
        self.overlay_bar.hide()

    def _reset(self, live):
        self._token += 1
        self._variants = []
        self._retries = 0
        self._pending_seek = None
        self._live = live
        self.quality.hide()
        self.quality.clear()
        self.jump_btn.setVisible(bool(live))
        self.slider.setEnabled(not live)
        self.set_status("")

    # ---- playback entry points
    def play_url(self, url, live=False):
        self._reset(live)
        self._url = url or ""
        self.copy_btn.setVisible(True)
        if not url:
            self.player.stop()
            self.set_status("No playable URL available for this item.", True)
            return
        self.player.setSource(QUrl(url))
        self.player.play()
        if ".m3u8" in url:
            tok = self._token
            run_bg(lambda: fetch_hls_variants(url), lambda vs: self._got_variants(tok, vs))

    def play_local(self, path):
        self._reset(False)
        self._url = path
        self.copy_btn.hide()
        self.player.setSource(QUrl.fromLocalFile(path))
        self.player.play()

    def stop(self):
        self._token += 1
        try:
            self.player.stop()
            self.player.setSource(QUrl())
        except Exception:
            pass

    # ---- quality levels
    def _got_variants(self, tok, variants):
        if tok != self._token or not alive(self) or len(variants) < 2:
            return
        self._variants = variants
        self.quality.blockSignals(True)
        self.quality.clear()
        self.quality.addItem("Quality: Auto", -1)
        for i, vr in enumerate(variants):
            self.quality.addItem(vr["name"], i)
        self.quality.blockSignals(False)
        self.quality.show()

    def _pick_quality(self, idx):
        url = self._url if idx is None or idx < 0 else self._variants[idx]["url"]
        pos = self.player.position() if not self._live else None
        self._pending_seek = pos
        self.player.setSource(QUrl(url))
        self.player.play()

    # ---- transport
    def toggle_pause(self):
        if self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self.player.pause()
        else:
            self.player.play()

    def toggle_fullscreen(self):
        self.video.setFullScreen(not self.video.isFullScreen())

    def _toggle_mute(self):
        m = not self.audio.isMuted()
        self.audio.setMuted(m)
        self.mute_btn.setText("Unmute" if m else "Mute")

    def jump_to_live(self):
        d = self.player.duration()
        if d > 0:
            self.player.setPosition(max(0, d - 3000))
        self.player.play()

    def _seek_released(self):
        self._dragging = False
        self.player.setPosition(self.slider.value())

    def _on_position(self, ms):
        if not self._dragging:
            self.slider.setValue(ms)
        if self._live:
            self.time_lbl.setText("LIVE")
        else:
            self.time_lbl.setText(f"{fmt_ms(ms)} / {fmt_ms(self.player.duration())}")

    def _on_duration(self, ms):
        self.slider.setRange(0, max(0, ms))

    def _on_state(self, st):
        self.play_btn.setText("Pause" if st == QMediaPlayer.PlaybackState.PlayingState else "Play")

    def _on_media_status(self, st):
        MS = QMediaPlayer.MediaStatus
        if st in (MS.LoadedMedia, MS.BufferedMedia) and self._pending_seek:
            pos, self._pending_seek = self._pending_seek, None
            self.player.setPosition(pos)
        if st in (MS.BufferedMedia, MS.BufferingMedia):
            self._retries = 0
            self.set_status("")
        elif st == MS.EndOfMedia and self._live:
            self._retry("stream ended")

    def _on_error(self, _err, msg):
        if self._live and self._retries < 5:
            self._retry(msg or "playback error")
        else:
            self.set_status(f"Could not play this stream: {msg or 'unknown error'}. "
                            "Use \"Copy Direct .m3u8 URL\" and open it in VLC.", True)

    def _retry(self, why):
        self._retries += 1
        self.set_status(f"Reconnecting ({why}), attempt {self._retries}/5...")
        tok, url = self._token, self._url
        def go():
            if tok == self._token and alive(self):
                self.player.setSource(QUrl(url))
                self.player.play()
        QTimer.singleShot(2000, go)

    def copy_url(self):
        if not self._url:
            return
        QGuiApplication.clipboard().setText(self._url)
        old = self.copy_btn.text()
        self.copy_btn.setText("Copied!")
        QTimer.singleShot(1500, lambda: alive(self.copy_btn) and self.copy_btn.setText(old))


# ----------------------------------------------------------------------------
# Live view = latest clips | player | chat   (used inline and in the pop-out)
# ----------------------------------------------------------------------------
class MiniClip(QFrame):
    clicked = Signal(int)

    def __init__(self, clip, idx):
        super().__init__()
        self.idx = idx
        self.setObjectName("miniclip")
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip(clip.get("title") or "Clip")
        h = QHBoxLayout(self)
        h.setContentsMargins(6, 6, 6, 6)
        h.setSpacing(10)
        self.thumb = ThumbWidget("CLIP", fmt_duration(clip.get("duration")))
        self.thumb.setFixedSize(128, 72)
        h.addWidget(self.thumb)
        col = QVBoxLayout()
        col.setSpacing(2)
        col.addStretch()
        col.addWidget(ElidedLabel(clip.get("title") or "Untitled Clip", "font-weight:600; font-size:12px;"))
        col.addWidget(ElidedLabel(f"By: {clip.get('creator_username') or 'Unknown'}", "color:#cbd5e1; font-size:11px;"))
        col.addWidget(styled_label(fmt_dt(clip.get("created_at")) or "Unknown time", "color:#9ca3af; font-size:11px;"))
        col.addStretch()
        h.addLayout(col, 1)
        _images.request(clip.get("thumbnail_url") or "", self.thumb)

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and self.rect().contains(e.position().toPoint()):
            self.clicked.emit(self.idx)
        super().mouseReleaseEvent(e)


class LiveView(QWidget):
    def __init__(self, win, slug):
        super().__init__()
        self.win, self.slug = win, slug
        self.clips = []
        self.setMinimumHeight(520)
        h = QHBoxLayout(self)
        h.setContentsMargins(0, 0, 0, 0)
        h.setSpacing(14)

        self.recent = QFrame()
        self.recent.setObjectName("panel")
        self.recent.setFixedWidth(295)
        rl = QVBoxLayout(self.recent)
        rl.setContentsMargins(12, 12, 12, 12)
        rl.addWidget(styled_label("Latest 5 Clips", f"color:{GREEN}; font-weight:700; font-size:14px;"))
        self.recent_meta = styled_label("Updates automatically", "color:#9ca3af; font-size:11px;", wrap=True)
        rl.addWidget(self.recent_meta)
        self.recent_list = QVBoxLayout()
        self.recent_list.setSpacing(8)
        rl.addLayout(self.recent_list)
        rl.addStretch()

        self.player = PlayerPane(live=True, browser_slug=slug)
        self.player.resumeRequested.connect(self.resume)

        self.chat = QFrame()
        self.chat.setObjectName("panel")
        self.chat.setFixedWidth(320)
        cl = QVBoxLayout(self.chat)
        cl.setContentsMargins(12, 12, 12, 12)
        cl.addWidget(styled_label("Streamer Chat", f"color:{GREEN}; font-weight:700; font-size:14px;"))
        self.chat_web = make_web_view(self.chat)
        cl.addWidget(self.chat_web, 1)

        h.addWidget(self.recent)
        h.addWidget(self.player, 1)
        h.addWidget(self.chat)

    def start(self):
        self.chat_web.load(QUrl(f"https://kick.com/popout/{quote(self.slug)}/chat"))
        self.start_player()
        self.refresh_recent()

    def start_player(self):
        info = self.win.live.get(self.slug) or {}
        url = info.get("playback_url") or ""
        self.player.play_url(url, live=True)
        if not url:
            self.player.set_status("No direct .m3u8 playback URL is known for this stream yet.", True)

    def resume(self):
        self.player.hide_overlay()
        self.start_player()

    def refresh_recent(self):
        self.win.fetch_clip_page(slug=self.slug, page=1, page_size=5, cacheable=False, cb=self._got_recent)

    def _got_recent(self, entry):
        if not alive(self):
            return
        clips = (entry or {}).get("clips", [])[:5]
        ids = [c.get("clip_id") for c in clips]
        self.recent_meta.setText(f"Showing {len(clips)} newest for {self.slug} • Auto-updates every {self.win.poll_interval}s")
        if ids == [c.get("clip_id") for c in self.clips] and self.recent_list.count() > 0:
            return
        self.clips = clips
        clear_layout(self.recent_list)
        if not clips:
            self.recent_list.addWidget(styled_label(f"No saved clips for {self.slug} yet.", "color:#9ca3af; font-size:12px;"))
            return
        for i, c in enumerate(clips):
            mc = MiniClip(c, i)
            mc.clicked.connect(self.open_clip)
            self.recent_list.addWidget(mc)

    def open_clip(self, idx):
        if idx >= len(self.clips):
            return
        c = self.clips[idx]
        self.player.show_overlay(c.get("title") or "Untitled Clip",
                                 f"By {c.get('creator_username') or 'Unknown'} • {fmt_dt(c.get('created_at'))}")
        self.player.play_url(c.get("video_url") or "", live=False)

    def stop(self):
        self.player.stop()
        try:
            self.chat_web.setUrl(QUrl("about:blank"))
        except Exception:
            pass


class LivePanel(QFrame):
    """Inline live area that expands inside a streamer card."""

    def __init__(self, win, slug):
        super().__init__()
        self.win, self.slug = win, slug
        self.setObjectName("livepanel")
        v = QVBoxLayout(self)
        v.setContentsMargins(0, 0, 0, 0)
        v.setSpacing(12)
        top = QHBoxLayout()
        col = QVBoxLayout()
        col.setSpacing(2)
        self.title = styled_label("", "font-size:15px; font-weight:700; color:#fff;")
        self.meta = styled_label("", "color:#9ca3af; font-size:12px;")
        col.addWidget(self.title)
        col.addWidget(self.meta)
        top.addLayout(col, 1)
        pop = QPushButton("Pop Out")
        pop.setObjectName("copy")
        pop.clicked.connect(lambda: win.pop_out_live(slug))
        col_btn = QPushButton("Collapse")
        col_btn.setObjectName("close")
        col_btn.clicked.connect(lambda: win.close_section(slug))
        top.addWidget(pop)
        top.addWidget(col_btn)
        v.addLayout(top)
        self.view = LiveView(win, slug)
        v.addWidget(self.view)
        self.update_info(win.live.get(slug) or {})

    def start(self):
        self.view.start()

    def update_info(self, info):
        self.title.setText(f"LIVE: {self.slug} — {info.get('title') or 'Live Stream'}")
        self.meta.setText(live_meta_text(self.slug, info))

    def stop(self):
        self.view.stop()


def live_meta_text(slug, info):
    ch = info.get("chatters")
    chat = f" | Active chatters: {ch}" if ch is not None else ""
    return f"Channel: {slug} | Viewers: {info.get('viewers') or 0}{chat} | Went live: {fmt_dt(info.get('started_at')) or 'unknown'}"


# ----------------------------------------------------------------------------
# Dialogs
# ----------------------------------------------------------------------------
def dialog_header(title_widget, close_cb, extra_widgets=()):
    h = QHBoxLayout()
    h.addWidget(title_widget, 1)
    for w in extra_widgets:
        h.addWidget(w)
    b = QPushButton("Close")
    b.setObjectName("close")
    b.clicked.connect(close_cb)
    h.addWidget(b)
    return h


class PlayerDialog(QDialog):
    """Pop-up player for a saved clip / VOD / local recording, or a pop-out of a live stream."""

    def __init__(self, win, item=None, kind=None, live_slug=None):
        super().__init__(win)
        self.win, self.live_slug, self.item, self.kind = win, live_slug, item, kind
        self.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose, True)
        self.view = None
        self.pane = None
        v = QVBoxLayout(self)
        v.setContentsMargins(20, 16, 20, 16)

        if live_slug:
            info = win.live.get(live_slug) or {}
            self.setWindowTitle(f"LIVE: {live_slug}")
            self.title = styled_label(f"LIVE: {live_slug} — {info.get('title') or ''}", "font-weight:700; font-size:14px;")
            v.addLayout(dialog_header(self.title, self.close))
            self.view = LiveView(win, live_slug)
            v.addWidget(self.view, 1)
            self.meta = styled_label(live_meta_text(live_slug, info), "color:#9ca3af; font-size:12px;", wrap=True)
            v.addWidget(self.meta)
            self.resize(1560, 800)
            self.view.start()
            return

        title = item.get("title") or "Untitled"
        self.setWindowTitle(title)
        v.addLayout(dialog_header(ElidedLabel(title, "font-weight:700; font-size:14px;"), self.close))
        self.pane = PlayerPane(live=False)
        self.pane.video.setMinimumHeight(460)
        v.addWidget(self.pane, 1)

        is_local = item.get("source_type") == "local_recording"
        created = fmt_dt(item.get("created_at")) or item.get("created_at") or "unknown"
        if kind == "clip":
            meta = f"Channel: {item.get('channel_slug')} | Clipped by: {item.get('creator_username')} | Created: {created}"
        elif is_local:
            meta = f"Channel: {item.get('channel_slug')} | Went live: {created} | Local File: recordings/{item.get('file_name')}"
        else:
            meta = f"Channel: {item.get('channel_slug')} | VOD UUID: {item.get('vod_uuid')} | Went live: {created}"
        self.meta = styled_label(meta, "color:#9ca3af; font-size:12px;", wrap=True)
        self.meta.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
        v.addWidget(self.meta)

        if is_local:
            path = os.path.join(get_config("recordings_dir"), item.get("file_name") or "")
            row = QHBoxLayout()
            save = QPushButton("Save a Copy…")
            save.setObjectName("copy")
            save.clicked.connect(lambda: self.save_copy(path))
            sysplay = QPushButton("Open in System Player")
            sysplay.setObjectName("copy")
            sysplay.clicked.connect(lambda: QDesktopServices.openUrl(QUrl.fromLocalFile(os.path.abspath(path))))
            row.addWidget(save)
            row.addWidget(sysplay)
            row.addStretch()
            v.addLayout(row)
            if not os.path.exists(path):
                self.pane.set_status("The recording file could not be found on disk.", True)
            elif path.lower().endswith(".ts"):
                self.pane.set_status("This recording stayed in .ts format (MP4 remux failed). Use 'Open in System Player'.")
            else:
                self.pane.play_local(os.path.abspath(path))
        else:
            url = item.get("video_url") if kind == "clip" else item.get("source_url")
            self.pane.play_url(url or "", live=False)
        self.resize(980, 760)

    def save_copy(self, path):
        if not os.path.exists(path):
            return
        dest, _ = QFileDialog.getSaveFileName(self, "Save a copy", os.path.basename(path))
        if dest:
            run_bg(lambda: shutil.copy2(path, dest),
                   on_done=lambda _r: self.win.statusBar().showMessage(f"Saved copy to {dest}", 6000),
                   on_error=lambda e: QMessageBox.warning(self, "Save failed", str(e)))

    def update_live(self):
        if self.live_slug and alive(self.meta):
            info = self.win.live.get(self.live_slug)
            if info:
                self.meta.setText(live_meta_text(self.live_slug, info))

    def closeEvent(self, e):
        if self.view:
            self.view.stop()
        if self.pane:
            self.pane.stop()
        super().closeEvent(e)


class ChattersDialog(QDialog):
    def __init__(self, win, slug):
        super().__init__(win)
        self.slug, self.data = slug, None
        self.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose, True)
        self.setWindowTitle(f"Active Chatters - {slug}")
        self.resize(640, 700)
        v = QVBoxLayout(self)
        refresh = QPushButton("Refresh")
        refresh.clicked.connect(self.refresh)
        self.title = styled_label(f"Active Chatters - {slug}", "font-weight:700; font-size:14px;")
        v.addLayout(dialog_header(self.title, self.close, [refresh]))
        self.filter = QLineEdit()
        self.filter.setPlaceholderText("Filter names...")
        self.filter.textChanged.connect(self.render)
        v.addWidget(self.filter)
        self.scroll = QScrollArea()
        self.scroll.setWidgetResizable(True)
        self.body = QWidget()
        self.bl = QVBoxLayout(self.body)
        self.bl.setAlignment(Qt.AlignmentFlag.AlignTop)
        self.scroll.setWidget(self.body)
        v.addWidget(self.scroll, 1)
        self.refresh()

    def _msg(self, text):
        clear_layout(self.bl)
        self.bl.addWidget(styled_label(text, "color:#9ca3af;", wrap=True))

    def refresh(self):
        self._msg("Loading...")
        run_bg(lambda: fetch_active_chatters_detail(self.slug), self._loaded, self._failed)

    def _failed(self, e):
        if alive(self):
            self._msg(str(e) or "Could not load the active chatter list.")

    def _loaded(self, data):
        if alive(self):
            self.data = data
            self.render()

    def render(self):
        if not self.data:
            return
        q = self.filter.text().strip().lower()
        self.title.setText(f"Active Chatters - {self.data['streamer']} ({self.data['total_count']})")
        clear_layout(self.bl)
        shown, avatars = 0, 0
        for g in self.data["groups"]:
            users = [u for u in g["users"] if not q or q in u["username"].lower() or q in u["slug"].lower()]
            if not users:
                continue
            shown += len(users)
            self.bl.addWidget(styled_label(f"{g['label'].upper()} ({len(users)})",
                                           "color:#9ca3af; font-size:12px; font-weight:bold; margin-top:10px;"))
            for u in users:
                row = QWidget()
                rh = QHBoxLayout(row)
                rh.setContentsMargins(8, 3, 8, 3)
                av = AvatarLabel(26)
                rh.addWidget(av)
                name = styled_label(f'<a href="https://kick.com/{esc(quote(u["slug"]))}" style="text-decoration:none;">{esc(u["username"])}</a>',
                                    "font-size:13px;", rich=True)
                name.setOpenExternalLinks(True)
                rh.addWidget(name, 1)
                self.bl.addWidget(row)
                if u["profile_picture"] and avatars < 250:
                    avatars += 1
                    _images.request(u["profile_picture"], av)
        if shown == 0:
            self._msg("No chatters match that filter." if q else "No active chatters right now.")


class ManageDialog(QDialog):
    def __init__(self, win):
        super().__init__(win)
        self.win = win
        self.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose, True)
        self.setWindowTitle("Manage Tracked Streamers")
        self.resize(660, 640)
        v = QVBoxLayout(self)
        self.title = styled_label("", "font-weight:700; font-size:14px;")
        v.addLayout(dialog_header(self.title, self.close))
        add = QHBoxLayout()
        self.inp = QLineEdit()
        self.inp.setPlaceholderText("Enter username or kick.com/slug...")
        self.inp.returnPressed.connect(self.add)
        btn = QPushButton("Add Streamer")
        btn.setObjectName("sync")
        btn.clicked.connect(self.add)
        add.addWidget(self.inp, 1)
        add.addWidget(btn)
        v.addLayout(add)
        self.msg = styled_label("", f"color:{GREEN}; font-size:12px;", wrap=True)
        v.addWidget(self.msg)
        self.scroll = QScrollArea()
        self.scroll.setWidgetResizable(True)
        self.body = QWidget()
        self.bl = QVBoxLayout(self.body)
        self.bl.setAlignment(Qt.AlignmentFlag.AlignTop)
        self.scroll.setWidget(self.body)
        v.addWidget(self.scroll, 1)
        self.reload()
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.reload)
        self.timer.start(5000)

    def say(self, text, error=False):
        self.msg.setStyleSheet(f"color:{'#f87171' if error else GREEN}; font-size:12px;")
        self.msg.setText(text)

    def reload(self):
        run_bg(get_streamer_details, self._render)

    def _render(self, details):
        if not alive(self):
            return
        cfg = get_config()
        self.title.setText(f"Manage Tracked Streamers (Max {cfg['max_streamers']} • Global Poll: {cfg['poll_interval_seconds']}s)")
        self.win.set_streamer_count(len(details))
        clear_layout(self.bl)
        if not details:
            self.bl.addWidget(styled_label("No streamers tracked yet. Add one above!", "color:#9ca3af;"))
            return
        for s in details:
            row = QFrame()
            row.setObjectName("streamerrow")
            h = QHBoxLayout(row)
            h.setContentsMargins(14, 10, 14, 10)
            col = QVBoxLayout()
            col.setSpacing(2)
            badge = ""
            if s["is_banned"]:
                badge = ' <span style="color:#fca5a5; background:#7f1d1d;"> BANNED </span>'
            elif s["is_live"]:
                badge = f' <span style="color:#000; background:{GREEN};"> LIVE </span>'
            col.addWidget(styled_label(f"<b>{esc(s['slug'])}</b>{badge}", "font-size:14px;", rich=True))
            col.addWidget(styled_label(
                f"{s['clip_count']} clips • {s['vod_count']} VODs • Poll every {s['poll_interval']}s • "
                f"{'History Backfilled ✓' if s['backfilled'] else 'Backfilling History...'}",
                "color:#9ca3af; font-size:12px;"))
            h.addLayout(col, 1)
            rm = QPushButton("Remove")
            rm.setObjectName("remove")
            rm.clicked.connect(lambda _c=False, sl=s["slug"]: self.remove(sl))
            h.addWidget(rm)
            self.bl.addWidget(row)

    def add(self):
        raw = self.inp.text().strip()
        if not raw:
            return
        self.say("Adding streamer and starting sync...")
        run_bg(lambda: add_streamer(raw), self._added, lambda e: self.say(str(e), True) if alive(self) else None)

    def _added(self, slug):
        if not alive(self):
            return
        self.inp.clear()
        self.say(f'Added "{slug}"! Fetching historical clips & VODs in background...')
        self.reload()
        self.win.reload_soon()

    def remove(self, slug):
        def done(_r):
            if alive(self):
                self.say(f'Stopped tracking "{slug}" (existing saved clips/VODs kept in archive).')
                self.reload()
                self.win.on_streamer_removed(slug)
        run_bg(lambda: remove_streamer(slug), done)


class SettingsDialog(QDialog):
    def __init__(self, win):
        super().__init__(win)
        self.win = win
        self.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose, True)
        self.setWindowTitle("Settings (config.json)")
        self.resize(700, 720)
        v = QVBoxLayout(self)
        v.addLayout(dialog_header(styled_label("Poller Settings (config.json)", "font-weight:700; font-size:14px;"), self.close))
        self.msg = styled_label("", f"color:{GREEN}; font-size:12px;", wrap=True)
        v.addWidget(self.msg)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        body = QWidget()
        bl = QVBoxLayout(body)
        bl.setAlignment(Qt.AlignmentFlag.AlignTop)
        scroll.setWidget(body)
        v.addWidget(scroll, 1)

        cfg = get_config()
        self.controls = {}
        groups = OrderedDict()
        for m in CONFIG_META:
            groups.setdefault(m["group"], []).append(m)
        for gname, items in groups.items():
            bl.addWidget(styled_label(gname.upper(), f"color:{GREEN}; font-size:12px; font-weight:700; margin-top:8px;"))
            for m in items:
                row = QFrame()
                row.setObjectName("settingrow")
                h = QHBoxLayout(row)
                h.setContentsMargins(14, 10, 14, 10)
                col = QVBoxLayout()
                col.setSpacing(2)
                col.addWidget(styled_label(m["label"], "font-weight:600; font-size:13px;"))
                col.addWidget(styled_label(m["desc"], "color:#9ca3af; font-size:11px;", wrap=True))
                h.addLayout(col, 1)
                val = cfg.get(m["key"])
                if m["type"] == "bool":
                    w = QCheckBox()
                    w.setChecked(bool(val))
                elif m["type"] == "int":
                    w = QSpinBox()
                    w.setRange(m.get("min", 0), m.get("max", 2147483647))
                    w.setValue(int(val))
                    w.setFixedWidth(130)
                    w.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
                else:
                    w = QLineEdit(str(val))
                    w.setFixedWidth(220)
                self.controls[m["key"]] = (m["type"], w)
                h.addWidget(w)
                bl.addWidget(row)

        foot = QHBoxLayout()
        foot.addWidget(styled_label("Changes save to config.json and apply immediately.", "color:#fbbf24; font-size:11px;"), 1)
        save = QPushButton("Save Settings")
        save.setObjectName("sync")
        save.clicked.connect(self.save)
        foot.addWidget(save)
        v.addLayout(foot)

    def save(self):
        updates = {}
        for key, (typ, w) in self.controls.items():
            updates[key] = w.isChecked() if typ == "bool" else (w.value() if typ == "int" else w.text())

        def work():
            cfg = update_config(updates)
            init_db()  # make sure tables exist if db_file/recordings_dir changed
            return cfg

        run_bg(work, self._saved, lambda e: self.msg.setText(f"Could not save settings: {e}") if alive(self) else None)

    def _saved(self, cfg):
        self.win.on_config_changed(cfg)
        if alive(self):
            self.close()


# ----------------------------------------------------------------------------
# Streamer card
# ----------------------------------------------------------------------------
class StreamerCard(QFrame):
    def __init__(self, slug, win):
        super().__init__()
        self.setObjectName("card")
        self.slug, self.win = slug, win
        self.mode = None
        self.clip_page = 1
        self.vod_page = 1
        self._sig = None
        self._hdr_sig = None
        self.live_panel = None

        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.setSpacing(0)

        self.header = ClickableFrame()
        self.header.setObjectName("shead")
        self.header.setCursor(Qt.CursorShape.PointingHandCursor)
        self.header.clicked.connect(lambda: win.toggle_header(slug))
        hl = QHBoxLayout(self.header)
        hl.setContentsMargins(18, 12, 18, 12)
        hl.setSpacing(8)
        self.dot = QLabel()
        self.dot.setFixedSize(10, 10)
        self.name = styled_label(slug.lower(), "font-size:17px; font-weight:bold;")
        self.badges = QHBoxLayout()
        self.badges.setSpacing(6)
        self.clips_btn = QPushButton()
        self.clips_btn.setObjectName("secClips")
        self.clips_btn.clicked.connect(lambda: win.select_section(slug, "clips"))
        self.vods_btn = QPushButton()
        self.vods_btn.setObjectName("secVods")
        self.vods_btn.clicked.connect(lambda: win.select_section(slug, "vods"))
        hl.addWidget(self.dot)
        hl.addWidget(self.name)
        hl.addLayout(self.badges)
        hl.addStretch()
        hl.addWidget(self.clips_btn)
        hl.addWidget(self.vods_btn)
        outer.addWidget(self.header)

        self.body = QWidget()
        self.bl = QVBoxLayout(self.body)
        self.bl.setContentsMargins(20, 20, 20, 20)
        self.grid = CardGrid()
        self.bl.addWidget(self.grid)
        self.body.hide()
        outer.addWidget(self.body)

    # ---- header
    def update_header(self, force=False):
        w = self.win
        info = w.live.get(self.slug)
        banned = self.slug in w.banned
        st = w.backup_status.get(self.slug) or {}
        color = "green" if st.get("color") == "green" else "purple"
        tip = st.get("tooltip") or "Still retrieving clips/vods"
        clips, vods = w.clip_counts.get(self.slug, 0), w.vod_counts.get(self.slug, 0)
        sig = (bool(info), (info or {}).get("viewers"), banned, color, tip, clips, vods, self.mode)
        if sig == self._hdr_sig and not force:
            return
        self._hdr_sig = sig

        self.dot.setStyleSheet(
            f"background:{'#22c55e' if color == 'green' else '#a855f7'}; border-radius:5px;")
        self.dot.setToolTip(tip)

        clear_layout(self.badges)
        if banned:
            b = styled_label("BANNED", "background:#7f1d1d; color:#fca5a5; border:1px solid #ef4444; "
                                        "border-radius:4px; padding:2px 8px; font-size:11px; font-weight:800;")
            b.setToolTip("Channel appears banned or unavailable on Kick")
            self.badges.addWidget(b)
        if info:
            live = QPushButton("● LIVE")
            live.setObjectName("liveBadge")
            live.setCursor(Qt.CursorShape.PointingHandCursor)
            live.setToolTip(f"Expand live stream for {self.slug}")
            live.clicked.connect(lambda: self.win.select_section(self.slug, "live"))
            self.badges.addWidget(live)
            viewers = info.get("viewers")
            label = f"Views {int(viewers):,}" if viewers is not None else "Views"
            vb = QPushButton(label)
            vb.setObjectName("viewsBtn")
            vb.setCursor(Qt.CursorShape.PointingHandCursor)
            vb.setToolTip("Click to see the active chatter list")
            vb.clicked.connect(lambda: self.win.open_chatters(self.slug))
            self.badges.addWidget(vb)
        else:
            self.badges.addWidget(styled_label(
                "OFFLINE", "background:#2b3136; color:#6b7280; border-radius:4px; padding:2px 8px; font-size:11px; font-weight:bold;"))

        self.clips_btn.setText(f"Clips ({clips})")
        self.vods_btn.setText(f"VODs ({vods})")
        self.clips_btn.setProperty("active", "true" if self.mode == "clips" else "false")
        self.vods_btn.setProperty("active", "true" if self.mode == "vods" else "false")
        repolish(self.clips_btn)
        repolish(self.vods_btn)

    # ---- body
    def set_mode(self, mode):
        prev = self.mode
        self.mode = mode
        self._sig = None
        if prev == "live" and mode != "live":
            self._drop_live()
        self.body.setVisible(mode is not None)
        self.grid.setVisible(mode in ("clips", "vods"))
        if mode == "live":
            self.live_panel = LivePanel(self.win, self.slug)
            self.bl.addWidget(self.live_panel)
            self.live_panel.start()
        elif mode == "clips":
            self.grid.set_message(f"Loading page {self.clip_page} ({PAGE_SIZE} clips)...")
            self.refresh_clips()
        elif mode == "vods":
            self.build_vods()
        self.update_header(force=True)

    def _drop_live(self):
        if self.live_panel is not None:
            self.live_panel.stop()
            self.bl.removeWidget(self.live_panel)
            self.live_panel.setParent(None)
            self.live_panel.deleteLater()
            self.live_panel = None

    def refresh_body(self):
        if self.mode == "clips":
            self.refresh_clips()
        elif self.mode == "vods":
            self.build_vods()
        elif self.mode == "live" and self.live_panel is not None:
            self.live_panel.view.refresh_recent()

    def refresh_clips(self):
        page = self.clip_page
        self.win.fetch_clip_page(slug=self.slug, page=page, cb=lambda e: self.on_clips(e, page))

    def on_clips(self, entry, requested):
        if not alive(self) or self.mode != "clips" or requested != self.clip_page:
            return
        self.clip_page = entry["page"]
        sig = ("c", entry["page"], entry["total"], tuple(c.get("clip_id") for c in entry["clips"]))
        if sig == self._sig:
            return
        self._sig = sig
        if not entry["clips"]:
            self.grid.set_message(f"No clips saved for {self.slug}.")
            return
        cards = [self.win.make_card(c, "clip", False) for c in entry["clips"]]
        pager = None
        if Pager.needed(entry["total"], entry["total_pages"]):
            p = entry["page"]
            pager = Pager(p, entry["total_pages"], entry["total"], "clips",
                          lambda: self.go_clips(p - 1), lambda: self.go_clips(p + 1))
        self.grid.set_cards(cards, pager)

    def go_clips(self, page):
        self.clip_page = max(1, page)
        self.refresh_clips()

    def build_vods(self):
        vods = self.win.vods_for(self.slug)
        total = len(vods)
        pages = max(1, (total + PAGE_SIZE - 1) // PAGE_SIZE)
        self.vod_page = min(pages, max(1, self.vod_page))
        p = self.vod_page
        items = vods[(p - 1) * PAGE_SIZE:p * PAGE_SIZE]
        sig = ("v", p, total, tuple((v.get("vod_uuid"), v.get("rec_status"), v.get("duration"), v.get("thumbnail_url")) for v in items))
        if sig == self._sig:
            return
        self._sig = sig
        if not items:
            self.grid.set_message(f"No VODs saved for {self.slug}.")
            return
        cards = [self.win.make_card(v, "vod", False) for v in items]
        pager = None
        if Pager.needed(total, pages):
            pager = Pager(p, pages, total, "VODs", lambda: self.go_vods(p - 1), lambda: self.go_vods(p + 1))
        self.grid.set_cards(cards, pager)

    def go_vods(self, page):
        self.vod_page = max(1, page)
        self.build_vods()

    def shutdown(self):
        self._drop_live()


# ----------------------------------------------------------------------------
# Main window
# ----------------------------------------------------------------------------
class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Kick Clips & VODs Archive")
        self.resize(1400, 900)

        # state
        self.clip_counts, self.backup_status, self.vods = {}, {}, []
        self.vod_counts, self.live, self.banned, self.tracked = {}, {}, set(), []
        self.cards = {}
        self.expanded_live = None
        self.search_clip_page = 1
        self.search_vod_page = 1
        self._search_sig = None
        self.clip_cache, self._loading = {}, set()
        self.player_dialog = None
        self.poll_interval = get_config("poll_interval_seconds")
        self._full_loading = False

        root = QWidget()
        self.setCentralWidget(root)
        rv = QVBoxLayout(root)
        rv.setContentsMargins(20, 16, 20, 10)
        rv.setSpacing(12)

        # header
        hdr = QHBoxLayout()
        hdr.addWidget(styled_label("Kick Clips & VODs Archive", f"color:{GREEN}; font-size:24px; font-weight:bold;"))
        hdr.addStretch()
        tw = QFrame()
        tw.setObjectName("togglewrap")
        tl = QHBoxLayout(tw)
        tl.setContentsMargins(12, 4, 12, 4)
        self.auto_chk = QCheckBox("Auto-Record Live (No VOD)")
        self.auto_chk.setToolTip("When enabled, automatically records live streams with no saved VOD and converts them to MP4")
        self.auto_chk.setChecked(bool(get_config("auto_record_live")))
        self.auto_chk.toggled.connect(self.toggle_auto_record)
        tl.addWidget(self.auto_chk)
        hdr.addWidget(tw)
        self.field = QComboBox()
        for label, key in [("Search: Everything", "all"), ("Clipped by (contains)", "creator"),
                           ("Clipped by (exact)", "creator_exact"), ("Clip Title", "title"),
                           ("VOD Title", "vod_title"), ("Streamer", "channel")]:
            self.field.addItem(label, key)
        self.field.currentIndexChanged.connect(self.on_search_input)
        hdr.addWidget(self.field)
        self.search = QLineEdit()
        self.search.setPlaceholderText("Filter by creator, clip/VOD title, or streamer...")
        self.search.setFixedWidth(300)
        self.search.textChanged.connect(self.on_search_input)
        hdr.addWidget(self.search)
        self.manage_btn = QPushButton()
        self.manage_btn.clicked.connect(self.open_manage)
        hdr.addWidget(self.manage_btn)
        settings_btn = QPushButton("Settings")
        settings_btn.clicked.connect(self.open_settings)
        hdr.addWidget(settings_btn)
        sync_btn = QPushButton("Sync Now")
        sync_btn.setObjectName("sync")
        sync_btn.clicked.connect(self.sync_now)
        hdr.addWidget(sync_btn)
        rv.addLayout(hdr)
        line = QFrame()
        line.setFixedHeight(1)
        line.setStyleSheet("background:#1f2428;")
        rv.addWidget(line)

        # scrolling archive
        self.scroll = QScrollArea()
        self.scroll.setWidgetResizable(True)
        self.scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        content = QWidget()
        cv = QVBoxLayout(content)
        cv.setContentsMargins(0, 0, 8, 0)
        cv.setSpacing(0)
        self.cards_box = QWidget()
        self.cards_layout = QVBoxLayout(self.cards_box)
        self.cards_layout.setContentsMargins(0, 0, 0, 0)
        self.cards_layout.setSpacing(12)
        self.empty_lbl = styled_label("Loading saved archive...", "color:#9ca3af;")
        self.cards_layout.addWidget(self.empty_lbl)
        self.search_box = QWidget()
        self.search_layout = QVBoxLayout(self.search_box)
        self.search_layout.setContentsMargins(0, 0, 0, 0)
        self.search_layout.setSpacing(12)
        self.search_box.hide()
        cv.addWidget(self.cards_box)
        cv.addWidget(self.search_box)
        cv.addStretch(1)
        self.scroll.setWidget(content)
        rv.addWidget(self.scroll, 1)
        self.statusBar().setStyleSheet("color:#9ca3af;")

        self.search_timer = QTimer(self)
        self.search_timer.setSingleShot(True)
        self.search_timer.timeout.connect(self.update_view)
        self.data_timer = QTimer(self)
        self.data_timer.timeout.connect(self.load_data)
        self.live_timer = QTimer(self)
        self.live_timer.timeout.connect(self.refresh_light)
        self.live_timer.start(3000)
        self.set_streamer_count(len(get_streamers()))
        self.load_data()

    # ---- header helpers
    def set_streamer_count(self, n):
        self.manage_btn.setText(f"Manage Streamers ({n}/{get_config('max_streamers')})")

    def toggle_auto_record(self, on):
        run_bg(lambda: update_config({"auto_record_live": bool(on)}))

    def open_manage(self):
        ManageDialog(self).show()

    def open_settings(self):
        SettingsDialog(self).show()

    def sync_now(self):
        trigger_full_sync()
        self.statusBar().showMessage("Concurrent sync triggered!", 5000)
        QTimer.singleShot(3000, self.load_data)

    def reload_soon(self):
        QTimer.singleShot(2500, self.load_data)

    def on_config_changed(self, cfg):
        self.auto_chk.blockSignals(True)
        self.auto_chk.setChecked(bool(cfg.get("auto_record_live")))
        self.auto_chk.blockSignals(False)
        self.set_streamer_count(len(get_streamers()))
        self.statusBar().showMessage("Saved to config.json and applied live!", 5000)
        self.load_data()

    def on_streamer_removed(self, slug):
        if slug in self.cards and self.cards[slug].mode:
            self.close_section(slug)
        self.load_data()

    # ---- data loading
    def schedule_timer(self):
        sec = max(1, int(get_config("poll_interval_seconds") or 60))
        self.poll_interval = sec
        if self.data_timer.interval() != sec * 1000:
            self.data_timer.start(sec * 1000)

    def load_data(self):
        if self._full_loading:
            return
        self._full_loading = True
        self.schedule_timer()

        def done(state):
            self._full_loading = False
            self.apply_state(state, full=True)

        def fail(e):
            self._full_loading = False
            print(f"[ui] load failed: {e!r}")

        run_bg(fetch_full_state, done, fail)

    def refresh_light(self):
        run_bg(fetch_light_state, lambda s: self.apply_state(s, full=False))

    def apply_state(self, st, full):
        self.live = st["live"]
        self.banned = set(st["banned"])
        self.backup_status = st["backup"]
        self.tracked = st["tracked"]
        if full:
            self.clip_counts = st["clip_counts"]
            self.vods = st["vods"]
            counts = {}
            for v in self.vods:
                if v.get("channel_slug"):
                    counts[v["channel_slug"]] = counts.get(v["channel_slug"], 0) + 1
            self.vod_counts = counts
            self.clip_cache.clear()
        # live streamer that ended: collapse its panel
        if self.expanded_live and self.expanded_live not in self.live:
            self.close_section(self.expanded_live)
        if self.player_dialog and alive(self.player_dialog) and self.player_dialog.live_slug:
            self.player_dialog.update_live()
        if self.search.text().strip():
            if full:
                self.render_search()
        else:
            self.sync_cards()
            for card in self.cards.values():
                card.update_header()
                if full:
                    card.refresh_body()
                elif card.mode == "live" and card.live_panel is not None:
                    card.live_panel.update_info(self.live.get(card.slug) or {})
        if full:
            if self.player_dialog and alive(self.player_dialog) and self.player_dialog.view:
                self.player_dialog.view.refresh_recent()

    def known_streamers(self):
        s = set(self.clip_counts) | set(self.vod_counts) | set(self.live) | set(self.banned) | set(self.tracked)
        s |= {slug for slug, c in self.cards.items() if c.mode}
        return sorted(x for x in s if x)

    def sync_cards(self):
        slugs = self.known_streamers()
        for slug in list(self.cards):
            if slug not in slugs:
                card = self.cards.pop(slug)
                card.shutdown()
                if self.expanded_live == slug:
                    self.expanded_live = None
                card.setParent(None)
                card.deleteLater()
        for i, slug in enumerate(slugs):
            if slug not in self.cards:
                card = StreamerCard(slug, self)
                self.cards[slug] = card
                self.cards_layout.insertWidget(i, card)
                card.update_header(force=True)
        self.empty_lbl.setVisible(not slugs)
        if not slugs:
            self.empty_lbl.setText('No streamers or media found yet. Click "Manage Streamers" to add channels or wait for sync...')

    def vods_for(self, slug):
        return [v for v in self.vods if v.get("channel_slug") == slug]

    def fetch_clip_page(self, slug="", page=1, q="", field="all", page_size=PAGE_SIZE, cacheable=True, cb=None):
        key = (slug, q, field, page, page_size)
        if cacheable and key in self.clip_cache:
            if cb:
                cb(self.clip_cache[key])
            return
        if cacheable and key in self._loading:
            return
        self._loading.add(key)

        def done(entry):
            self._loading.discard(key)
            if cacheable:
                self.clip_cache[key] = entry
            if cb:
                cb(entry)

        def fail(e):
            self._loading.discard(key)
            print(f"[ui] clip query failed: {e!r}")

        run_bg(lambda: query_clips(slug, q, field, page, page_size), done, fail)

    # ---- sections
    def select_section(self, slug, section):
        card = self.cards.get(slug)
        if card is None:
            return
        if card.mode == section:
            self.close_section(slug)
            return
        if section == "live":
            if slug not in self.live:
                QMessageBox.information(self, "Not live", f"{slug} no longer appears to be live.")
                return
            if self.expanded_live and self.expanded_live != slug:
                self.close_section(self.expanded_live)
            self.expanded_live = slug
        elif card.mode == "live":
            self.expanded_live = None
        card.set_mode(section)

    def close_section(self, slug):
        card = self.cards.get(slug)
        if card is not None and card.mode:
            card.set_mode(None)
        if self.expanded_live == slug:
            self.expanded_live = None

    def toggle_header(self, slug):
        card = self.cards.get(slug)
        if card is None:
            return
        if card.mode:
            self.close_section(slug)
        else:
            self.select_section(slug, "clips")

    def pop_out_live(self, slug):
        self.close_section(slug)
        self.open_live_dialog(slug)

    # ---- dialogs / playback
    def _set_dialog(self, dlg):
        if self.player_dialog and alive(self.player_dialog):
            self.player_dialog.close()
        self.player_dialog = dlg
        dlg.show()

    def open_media(self, item, kind):
        if item.get("source_type") == "local_recording" and item.get("rec_status") in ("recording", "converting"):
            QMessageBox.information(self, "Still recording",
                                    "This live stream is still recording or converting to MP4. "
                                    "It will be playable here as soon as it finishes.")
            return
        self._set_dialog(PlayerDialog(self, item=item, kind=kind))

    def open_live_dialog(self, slug):
        if slug not in self.live:
            QMessageBox.information(self, "Not live", f"{slug} no longer appears to be live.")
            return
        self._set_dialog(PlayerDialog(self, live_slug=slug))

    def open_chatters(self, slug):
        ChattersDialog(self, slug).show()

    def make_card(self, item, kind, show_streamer):
        card = MediaCard(item, kind, show_streamer)
        card.clicked.connect(self.open_media)
        card.creatorClicked.connect(self.filter_by_creator)
        card.streamerClicked.connect(self.filter_by_streamer)
        return card

    # ---- search
    def filter_by_creator(self, name):
        self.field.blockSignals(True)
        self.field.setCurrentIndex(self.field.findData("creator_exact"))
        self.field.blockSignals(False)
        self.search.setText(name)
        self.scroll.verticalScrollBar().setValue(0)

    def filter_by_streamer(self, slug):
        self.field.blockSignals(True)
        self.field.setCurrentIndex(self.field.findData("channel"))
        self.field.blockSignals(False)
        self.search.setText(slug)
        self.scroll.verticalScrollBar().setValue(0)

    def clear_search(self):
        self.field.blockSignals(True)
        self.field.setCurrentIndex(0)
        self.field.blockSignals(False)
        self.search.clear()

    def on_search_input(self, *_a):
        self.search_clip_page = 1
        self.search_vod_page = 1
        self._search_sig = None
        self.search_timer.start(150)

    def update_view(self):
        q = self.search.text().strip()
        if not q:
            self.search_box.hide()
            self.cards_box.show()
            clear_layout(self.search_layout)
            self._search_sig = None
            self.sync_cards()
            for card in self.cards.values():
                card.update_header(force=True)
                card.refresh_body()
            return
        self.cards_box.hide()
        self.search_box.show()
        self.render_search()

    def matching_vods(self, q, field):
        q = q.lower()
        if field in ("creator", "creator_exact"):
            return []
        out = []
        for v in self.vods:
            title = (v.get("title") or "").lower()
            channel = (v.get("channel_slug") or "").lower()
            if field in ("vod_title", "title"):
                ok = q in title
            elif field == "channel":
                ok = q in channel
            else:
                ok = q in title or q in channel
            if ok:
                out.append(v)
        return out

    def render_search(self):
        q = self.search.text().strip()
        if not q:
            return
        field = self.field.currentData()
        vods = self.matching_vods(q, field)
        vod_total = len(vods)
        vod_pages = max(1, (vod_total + PAGE_SIZE - 1) // PAGE_SIZE)
        self.search_vod_page = min(vod_pages, max(1, self.search_vod_page))
        vp = self.search_vod_page
        vod_slice = vods[(vp - 1) * PAGE_SIZE:vp * PAGE_SIZE]

        entry = None
        if field != "vod_title":
            clip_page = self.search_clip_page
            entry = self.clip_cache.get(("", q.lower(), field, clip_page, PAGE_SIZE))
            if entry is None:
                self.fetch_clip_page(q=q.lower(), field=field, page=clip_page,
                                     cb=lambda e: alive(self) and self.search.text().strip() == q and self.render_search())
                if self._search_sig is None:
                    clear_layout(self.search_layout)
                    self.search_layout.addWidget(styled_label("Searching clips & VODs...", "color:#9ca3af;"))
                return

        sig = (q, field, entry["page"] if entry else 0, entry["total"] if entry else 0,
               tuple(c.get("clip_id") for c in entry["clips"]) if entry else (),
               vp, vod_total, tuple((v.get("vod_uuid"), v.get("rec_status"), v.get("duration")) for v in vod_slice))
        if sig == self._search_sig:
            return
        self._search_sig = sig
        clear_layout(self.search_layout)

        clips_total = entry["total"] if entry else 0
        if clips_total == 0 and vod_total == 0:
            msg = "No matching VOD titles found." if field == "vod_title" else "No matching clips or VODs found."
            self.search_layout.addWidget(self._summary_bar(msg))
            return

        if field == "vod_title":
            text = f"<b>{vod_total}</b> VOD{'' if vod_total == 1 else 's'} matched title (showing {PAGE_SIZE} per page)"
        else:
            parts = [f"<b>{clips_total}</b> clip{'' if clips_total == 1 else 's'}"]
            if field in ("all", "channel", "title"):
                parts.append(f"<b>{vod_total}</b> VOD{'' if vod_total == 1 else 's'}")
            text = " and ".join(parts) + f" matched (showing {PAGE_SIZE} per page)"
        self.search_layout.addWidget(self._summary_bar(text))

        if entry and entry["total"] > 0:
            p = entry["page"]
            cards = [self.make_card(c, "clip", True) for c in entry["clips"]]
            pager = None
            if Pager.needed(entry["total"], entry["total_pages"]):
                pager = Pager(p, entry["total_pages"], entry["total"], "clips",
                              lambda: self.go_search_clips(p - 1), lambda: self.go_search_clips(p + 1))
            self.search_layout.addWidget(self._grid_card(cards, pager))
        if vod_total > 0:
            cards = [self.make_card(v, "vod", False) for v in vod_slice]
            pager = None
            if Pager.needed(vod_total, vod_pages):
                pager = Pager(vp, vod_pages, vod_total, "VODs",
                              lambda: self.go_search_vods(vp - 1), lambda: self.go_search_vods(vp + 1))
            self.search_layout.addWidget(self._grid_card(cards, pager))

    def _summary_bar(self, text):
        f = QFrame()
        f.setObjectName("summary")
        h = QHBoxLayout(f)
        h.setContentsMargins(14, 10, 14, 10)
        h.addWidget(styled_label(text, "color:#cbd5e1; font-size:13px;", rich=True), 1)
        b = QPushButton("Clear search")
        b.clicked.connect(self.clear_search)
        h.addWidget(b)
        return f

    def _grid_card(self, cards, pager):
        f = QFrame()
        f.setObjectName("card")
        v = QVBoxLayout(f)
        v.setContentsMargins(20, 20, 20, 20)
        g = CardGrid()
        g.set_cards(cards, pager)
        v.addWidget(g)
        return f

    def go_search_clips(self, page):
        self.search_clip_page = max(1, page)
        self._search_sig = None
        self.render_search()

    def go_search_vods(self, page):
        self.search_vod_page = max(1, page)
        self._search_sig = None
        self.render_search()

    # ---- shutdown
    def closeEvent(self, e):
        with recordings_lock:
            active = [p for p in active_recordings.values() if p.poll() is None]
        if active:
            ans = QMessageBox.question(
                self, "Recording in progress",
                f"{len(active)} live recording(s) are running. Quitting will stop them "
                "(the partial .ts file is kept). Quit anyway?")
            if ans != QMessageBox.StandardButton.Yes:
                e.ignore()
                return
        if self.player_dialog and alive(self.player_dialog):
            self.player_dialog.close()
        for card in self.cards.values():
            card.shutdown()
        if active:
            stop_all_active_recordings()
        super().closeEvent(e)


def main():
    init_db()
    recover_stale_recordings()
    threading.Thread(target=start_background_loop, daemon=True).start()

    QCoreApplication.setAttribute(Qt.ApplicationAttribute.AA_ShareOpenGLContexts)
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    apply_dark_palette(app)
    app.setStyleSheet(QSS)
    app.setApplicationName("Kick Clips & VODs Archive")

    global _bridge, _images
    _bridge = _Bridge()
    _images = ImageLoader()

    win = MainWindow()
    win.show()
    print("Kick Clips & VODs Archive started.")
    print(f"Config File : {os.path.abspath(CONFIG_FILE)}")
    sys.exit(app.exec())


if __name__ == "__main__":
    main()