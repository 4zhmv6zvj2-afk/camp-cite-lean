#!/usr/bin/env python3
"""Cross-style citation question bank runner (Buckets 1-3); refuses private dirs in CI."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import selectors
import stat
import subprocess
import sys
import time
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from run_local_oracle import current_commit_sha, is_ci_env, normalize_quotes  # noqa: E402

ROOT = SCRIPTS_DIR.parent
STYLES = ("harvard_ctr", "apa7", "harvard_au")
OFFICIAL_SUBDIRS = (("ctr13", "harvard_ctr"), ("apa7", "apa7"), ("unsw", "harvard_au"))
HUMAN_SUBDIR = "cross-style-human"
DEFAULT_BANK_REL = Path("Tests") / "CrossStyleSyntheticBank.json"
DEFAULT_LOCAL_REL = Path("local-oracle") / "cross-style"
DEFAULT_ATTESTATION_REL = Path("local-oracle") / "cross-style-attestation.json"
PRIVATE_DIR_NAMES = frozenset({"local-oracle", "local-references"})
_OS_SYMLINK_PREFIXES = (Path("/var"), Path("/tmp"), Path("/etc"))
MAX_JSON_BYTES = 8 * 1024 * 1024
MAX_CLI_STDOUT_BYTES = 2 * 1024 * 1024
CLI_TIMEOUT_SECONDS = 30
BUCKET_LABELS = {
    "public_synthetic": "public synthetic cross-style bank",
    "private_official_guide": "official guide",
    "private_human_verified": "human-verified (not from official guide)",
}
_SHARED_KEYS = ("creators", "editors", "date", "title", "translatedTitle", "containerTitle", "edition", "volume", "issue", "locator", "publisher", "publisherPlace", "jurisdiction", "doi", "url", "accessedDate", "inTextOnly")
_CTR_KEYS = ("series", "identifier", "translator", "originalLanguage", "narrator", "illustrator", "reprintNote", "formatTag", "medium", "recipient", "description", "venue", "eventDate", "collectionName")
_APA_AU_KEYS = ("translators", "otherContributors", "hasEtAl", "titlePreserveCase", "shortTitle", "containerPreserveCase", "supplement", "articleNumber", "institution", "archive", "archiveId", "reportNumber", "version", "genre", "descriptors", "handle", "partLabel", "conferenceName", "conferenceLocation", "legalCitation", "court", "arxivId", "isDynamicWeb", "secondaryOnly")
_CTR_FALLBACKS = (("description", "genre"), ("collectionName", "archive"), ("venue", "conferenceLocation"), ("publisher", "institution"))
_STYLE_EXTRA = {"apa7": ("originalDate", "originalTitle", "volumeTitle", "volumeTitlePreserveCase", "collectionTitle", "isOngoing"), "harvard_au": ("conferenceDate",)}


def resolve_cli(root: Path, cli_arg: Path | None) -> Path:
    env_cli = os.environ.get("CAMP_CITE_CLI_PATH", "").strip()
    if cli_arg is not None:
        raw_path, explicit = cli_arg, True
    elif env_cli:
        raw_path, explicit = Path(env_cli), True
    else:
        raw_path, explicit = root / ".lake" / "build" / "bin" / "camp-cite-cli", False
    raw_str = str(raw_path)
    if explicit and os.sep not in raw_str and (os.altsep is None or os.altsep not in raw_str):
        raise ValueError("CLI path must be an explicit file path, not a bare command name.")
    if ".." in raw_path.parts:
        raise ValueError("CLI path must not contain '..' traversal segments.")
    resolved = raw_path.resolve()
    if not resolved.is_file() or not os.access(resolved, os.X_OK):
        raise ValueError("CLI path must reference an existing executable file.")
    return resolved


def _reject_unsafe_path(path: Path, label: str) -> None:
    if ".." in path.parts:
        raise ValueError(f"{label} must not contain '..' traversal segments.")
    cur = path if path.is_absolute() else (Path.cwd() / path)
    while True:
        is_os_link = cur in _OS_SYMLINK_PREFIXES and _safe_lstat_uid(cur) == 0
        if cur.is_symlink() and not is_os_link:
            raise ValueError(f"{label} must not contain symlinks.")
        if cur == cur.parent:
            break
        cur = cur.parent


def _safe_lstat_uid(path: Path) -> int | None:
    try:
        return path.lstat().st_uid
    except OSError:
        return None


def _is_private_bank_path(bank_path: Path, root: Path) -> bool:
    if any(part in PRIVATE_DIR_NAMES for part in bank_path.parts):
        return True
    bank_res = bank_path.resolve()
    return any(bank_res.is_relative_to((root / name).resolve()) for name in PRIVATE_DIR_NAMES)


def _iter_safe_json_files(base: Path, subdir: Path) -> list[Path]:
    if not subdir.exists() and not subdir.is_symlink():
        return []
    if subdir.is_symlink():
        raise ValueError("private subdirectory must not be a symlink.")
    if not subdir.is_dir():
        return []
    base_res, files = base.resolve(), []
    for dirpath, dirnames, filenames in os.walk(subdir, followlinks=False):
        dp = Path(dirpath)
        dirnames.sort()
        if any((dp / d).is_symlink() for d in dirnames):
            raise ValueError("private directory must not contain symlinks.")
        for fname in sorted(filenames):
            cand = dp / fname
            if cand.is_symlink():
                raise ValueError("private directory must not contain symlinks.")
            if fname.endswith(".json"):
                if not cand.resolve().is_relative_to(base_res):
                    raise ValueError("private file escapes local-dir.")
                files.append(cand)
    return files


def _read_safe_text(path: Path) -> str:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, flags)
    with os.fdopen(fd, "rb") as fh:
        if not stat.S_ISREG(os.fstat(fh.fileno()).st_mode):
            raise ValueError("input path must be a regular file.")
        data = fh.read(MAX_JSON_BYTES + 1)
    if len(data) > MAX_JSON_BYTES:
        raise ValueError("input file exceeds maximum allowed size.")
    return data.decode("utf-8")


def adapt_record(source: dict[str, object], card_id: str, style: str, section: str, overrides: dict[str, object] | None = None) -> dict[str, object]:
    merged = {**source, **(overrides or {})}
    rec: dict[str, object] = {"id": card_id, "section": section, **{k: merged[k] for k in _SHARED_KEYS if k in merged}}
    if style == "harvard_ctr":
        rec.update({k: merged[k] for k in _CTR_KEYS if k in merged})
        alt = next((merged[k] for k in ("partLabel", "reportNumber", "legalCitation", "archiveId") if k in merged), None)
        if "identifier" not in rec and alt is not None:
            rec["identifier"] = alt
        for dst, src in _CTR_FALLBACKS:
            if dst not in rec and src in merged:
                rec[dst] = merged[src]
        if "edition" not in rec and "version" in merged:
            ver = str(merged["version"])
            rec["edition"] = f"Version {ver}" if ver[:1].isdigit() else merged["version"]
        if "editors" not in rec and section == "G22.3a" and isinstance(merged.get("otherContributors"), list):
            rec["editors"] = [{**c, "role": "editor"} for c in merged["otherContributors"] if isinstance(c, dict)]
        if "containerTitle" in rec and section == "G33.3a":
            rec.setdefault("description", rec.pop("containerTitle"))
        if "creators" not in rec and "publisher" in rec and section == "G24.2":
            rec["creators"] = [{"kind": "organisation", "name": rec["publisher"]}]
        if "formatTag" not in rec and section == "G2.2":
            rec["formatTag"] = "preprint"
        return rec
    rec.update({k: merged[k] for k in (*_APA_AU_KEYS, *_STYLE_EXTRA[style]) if k in merged})
    if "containerTitle" not in rec and "medium" in merged:
        rec["containerTitle"] = merged["medium"]
    if "version" not in rec and style == "apa7" and "edition" in merged and section.startswith("10.10_"):
        rec["version"] = str(merged["edition"]).removeprefix("Version ").strip()
    return rec


def _fail_msg(prefix: str, msg: str) -> int:
    print(f"run_cross_style_bank: {prefix} - {msg}", file=sys.stderr)
    return 2


def _run_cli_json(cli_bin: Path, payload: dict[str, object]) -> tuple[dict[str, object] | None, str]:
    raw_in, deadline = memoryview(json.dumps(payload, ensure_ascii=False).encode("utf-8")), time.monotonic() + CLI_TIMEOUT_SECONDS
    try:
        proc = subprocess.Popen([str(cli_bin)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env={})
    except OSError:
        return None, "cli_exec_error"
    assert proc.stdin is not None and proc.stdout is not None
    in_fd, out_fd, sent, buf, sel = proc.stdin.fileno(), proc.stdout.fileno(), 0, bytearray(), selectors.DefaultSelector()
    for fd in (in_fd, out_fd):
        os.set_blocking(fd, False)
    sel.register(in_fd, selectors.EVENT_WRITE, "in")
    sel.register(out_fd, selectors.EVENT_READ, "out")
    err_code = ""
    try:
        while sel.get_map() and not err_code:
            rem = deadline - time.monotonic()
            events = sel.select(rem) if rem > 0 else []
            if not events:
                err_code = "cli_timeout"
                break
            for key, _ in events:
                if key.data == "in":
                    try:
                        sent += os.write(in_fd, raw_in[sent:])
                    except BlockingIOError:
                        continue
                    except OSError:
                        sent = len(raw_in)
                    if sent >= len(raw_in):
                        sel.unregister(in_fd)
                        proc.stdin.close()
                elif not (chunk := os.read(out_fd, min(65536, MAX_CLI_STDOUT_BYTES + 1 - len(buf)))):
                    sel.unregister(out_fd)
                else:
                    buf.extend(chunk)
                    if len(buf) > MAX_CLI_STDOUT_BYTES:
                        err_code = "cli_output_too_large"
                        break
        if err_code:
            proc.kill()
            proc.wait()
            return None, err_code
        rc = proc.wait(timeout=max(0.1, deadline - time.monotonic()))
    except subprocess.TimeoutExpired:
        proc.kill()
        proc.wait()
        return None, "cli_timeout"
    finally:
        sel.close()
        if not proc.stdin.closed:
            proc.stdin.close()
        proc.stdout.close()
    if rc != 0:
        return None, f"cli_exit_{rc}"
    try:
        parsed = json.loads(buf.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        return None, "invalid_cli_json"
    return (parsed, "") if isinstance(parsed, dict) else (None, "cli_output_not_object")


def _extract_italics(entry: object) -> list[object]:
    runs = entry.get("runs", []) if isinstance(entry, dict) else []
    return [r.get("text") for r in runs if isinstance(r, dict) and r.get("style") == "italic"]


def _check_card_style(cli_bin: Path, card: dict[str, object], style: str, spec: dict[str, object]) -> tuple[str, str]:
    if spec.get("unsupported") is True:
        return "unsupported", str(spec.get("reason", "unsupported"))
    if not isinstance(card.get("source"), dict):
        raise TypeError("card source must be an object.")
    cid, section = str(card["id"]), str(spec["section"])
    overrides = spec.get("overrides") if isinstance(spec.get("overrides"), dict) else None
    req: dict[str, object] = {
        "schemaVersion": 1, "style": style,
        "records": [adapt_record(card["source"], cid, style, section, overrides)],
        "clusters": spec.get("clusters", card.get("clusters", [])),
    }
    if "listAllAuthorsInRefs" in spec:
        req["listAllAuthorsInRefs"] = spec["listAllAuthorsInRefs"]
    plan, err = _run_cli_json(cli_bin, req)
    if plan is None:
        return "fail", err
    if plan.get("verdict") != str(spec.get("expectedVerdict", "ready")):
        return "fail", "verdict_mismatch"
    bib_entry = next((b for b in plan.get("bibliography", []) if isinstance(b, dict) and b.get("recordId") == cid), None)
    bib_plain = normalize_quotes(str(bib_entry.get("plain", ""))) if isinstance(bib_entry, dict) else ""
    if any(normalize_quotes(str(n)) not in bib_plain for n in spec.get("bibSubstrings", [])):
        return "fail", "bib_substring_missing"
    cl_text = " | ".join(normalize_quotes(str(c.get("plain", ""))) for c in plan.get("renderedClusters", []) if isinstance(c, dict))
    if any(normalize_quotes(str(n)) not in cl_text for n in spec.get("inTextSubstrings", [])):
        return "fail", "intext_substring_missing"
    if "expectedItalics" in spec and _extract_italics(bib_entry) != spec["expectedItalics"]:
        return "fail", "italic_runs_mismatch"
    return "pass", ""


def _check_oracle_case(cli_bin: Path, case: dict[str, object]) -> tuple[str, str]:
    if not isinstance(case.get("input"), dict):
        raise TypeError("case input must be an object.")
    plan, err = _run_cli_json(cli_bin, case["input"])
    if plan is None:
        return "fail", err
    if plan.get("verdict") != str(case.get("expectedVerdict", "ready")):
        return "fail", "verdict_mismatch"
    for exp_key, plan_key, id_key, reason in (("expectedBibliography", "bibliography", "recordId", "bibliography_mismatch"), ("expectedClusters", "renderedClusters", "id", "cluster_mismatch")):
        if exp_key in case and {e[id_key]: normalize_quotes(e["plain"]) for e in plan.get(plan_key, [])} != {k: normalize_quotes(v) for k, v in case[exp_key].items()}:
            return "fail", reason
    if "expectedItalicRuns" in case and {e["recordId"]: _extract_italics(e) for e in plan.get("bibliography", [])} != case["expectedItalicRuns"]:
        return "fail", "italic_runs_mismatch"
    return "pass", ""


def _new_bucket(key: str) -> dict[str, object]:
    return {"label": BUCKET_LABELS[key], "present": False, "total": 0, "passed": 0, "failed": 0, "unsupported": 0, "byStyle": {s: {"passed": 0, "failed": 0, "unsupported": 0} for s in STYLES}, "failedIds": [], "unsupportedIds": []}


def _record(bucket: dict[str, object], item_id: str, style: str, outcome: str, reason: str, digest: hashlib._Hash) -> None:
    bucket["present"], bucket["total"] = True, int(bucket["total"]) + 1
    st = bucket["byStyle"][style]
    if outcome == "pass":
        bucket["passed"], st["passed"] = int(bucket["passed"]) + 1, st["passed"] + 1
    elif outcome == "unsupported":
        bucket["unsupported"], st["unsupported"] = int(bucket["unsupported"]) + 1, st["unsupported"] + 1
        bucket["unsupportedIds"].append({"id": item_id, "style": style})
    else:
        bucket["failed"], st["failed"] = int(bucket["failed"]) + 1, st["failed"] + 1
        bucket["failedIds"].append({"id": item_id, "style": style, "reason": reason})
    digest.update(f"{bucket['label']}|{item_id}|{style}|{outcome}|{reason}\n".encode("utf-8"))


def _eval_file(cli_bin: Path, path: Path, bucket: dict[str, object], digest: hashlib._Hash, default_style: str | None = None) -> None:
    data = json.loads(_read_safe_text(path))
    if not isinstance(data, dict):
        raise ValueError("unrecognized bank format.")
    if isinstance(data.get("cards"), list):
        for card in data["cards"]:
            styles_map = card["styles"]
            for style in STYLES:
                if style in styles_map:
                    _record(bucket, str(card["id"]), style, *_check_card_style(cli_bin, card, style, styles_map[style]), digest)
    elif isinstance(data.get("cases"), list) and default_style is not None:
        for case in data["cases"]:
            _record(bucket, str(case["id"]), default_style, *_check_oracle_case(cli_bin, case), digest)
    else:
        raise ValueError("unrecognized bank format.")


def _write_attestation(out_path: Path, payload: dict[str, object]) -> None:
    out_path.parent.mkdir(parents=True, exist_ok=True)
    flags = os.O_WRONLY | os.O_CREAT | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(out_path, flags, 0o600)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError("attestation path must be a regular file.")
        if hasattr(os, "fchmod"):
            os.fchmod(fd, 0o600)
        os.ftruncate(fd, 0)
    except Exception:
        os.close(fd)
        raise
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2) + "\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for flag, kw in (("--root", {"type": Path, "default": ROOT}), ("--cli", {"type": Path}), ("--bank", {"type": Path}), ("--local-dir", {"type": Path}), ("--write-attestation", {"action": "store_true"}), ("--attestation-out", {"type": Path})):
        parser.add_argument(flag, **kw)
    args = parser.parse_args(argv)

    root = args.root.resolve()
    default_local = root / DEFAULT_LOCAL_REL
    in_ci = is_ci_env(os.environ)
    bank_path = args.bank or (root / DEFAULT_BANK_REL)
    att_out = args.attestation_out or (root / DEFAULT_ATTESTATION_REL)
    if in_ci and (args.local_dir is not None or args.write_attestation or default_local.exists() or default_local.is_symlink() or _is_private_bank_path(bank_path, root)):
        return _fail_msg("REFUSED", "private local-oracle cross-style banks must never run in CI.")
    try:
        cli_bin, local_dir = resolve_cli(root, args.cli), None
        _reject_unsafe_path(bank_path, "--bank")
        if not in_ci:
            cand = args.local_dir if args.local_dir is not None else default_local
            _reject_unsafe_path(cand, "--local-dir")
            local_dir = cand if cand.exists() else None
        if args.write_attestation:
            _reject_unsafe_path(att_out, "--attestation-out")
    except ValueError as exc:
        return _fail_msg("REFUSED", str(exc))
    if not bank_path.is_file():
        return _fail_msg("ERROR", "public synthetic bank not found.")
    digest, buckets = hashlib.sha256(), {k: _new_bucket(k) for k in BUCKET_LABELS}
    try:
        _eval_file(cli_bin, bank_path, buckets["public_synthetic"], digest)
        if local_dir is not None:
            for sub_name, style in OFFICIAL_SUBDIRS:
                for path in _iter_safe_json_files(local_dir, local_dir / sub_name):
                    _eval_file(cli_bin, path, buckets["private_official_guide"], digest, default_style=style)
            for path in _iter_safe_json_files(local_dir, local_dir / HUMAN_SUBDIR):
                _eval_file(cli_bin, path, buckets["private_human_verified"], digest)
        if args.write_attestation:
            _write_attestation(att_out, {"schemaVersion": 1, "commitSha": current_commit_sha(root), "generatedAtUtc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "cliBinary": cli_bin.name, "summarySha256": digest.hexdigest(), "buckets": buckets, "redactionNotice": "Contains redacted IDs, counts, reason codes, and digest only; zero verbatim handbook text."})
    except (json.JSONDecodeError, UnicodeDecodeError, TypeError, KeyError, AttributeError):
        return _fail_msg("REFUSED", "malformed bank schema or invalid JSON.")
    except ValueError as exc:
        return _fail_msg("REFUSED", str(exc))
    except OSError:
        return _fail_msg("REFUSED", "failed to read or write bank file.")

    print("=== Cross-Style Citation Question Bank Summary ===")
    for key in ("public_synthetic", "private_official_guide", "private_human_verified"):
        b = buckets[key]
        if not b["present"]:
            print(f"- {b['label']}: not present (skipped)")
            continue
        parts = [f"{s} {b['byStyle'][s]['passed']}p/{b['byStyle'][s]['failed']}f/{b['byStyle'][s]['unsupported']}u" for s in STYLES]
        print(f"- {b['label']}: {b['passed']} passed, {b['failed']} failed, {b['unsupported']} unsupported (total {b['total']}) [{', '.join(parts)}]")
        for fail in b["failedIds"]:
            print(f"  - FAIL {fail['id']} ({fail['style']}): {fail['reason']}")
    if args.write_attestation:
        print(f"- Attestation written (mode 0600): {att_out.name}")
    return 1 if any(int(b["failed"]) > 0 for b in buckets.values()) else 0


if __name__ == "__main__":
    raise SystemExit(main())
