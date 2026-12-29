#!/usr/bin/env python3
"""Cross-style citation question bank runner (Buckets 1-3); refuses private dirs in CI."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import subprocess
import sys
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
BUCKET_LABELS = {
    "public_synthetic": "public synthetic cross-style bank",
    "private_official_guide": "official guide",
    "private_human_verified": "human-verified (not from official guide)",
}
_SHARED_KEYS = (
    "creators", "editors", "date", "title", "translatedTitle", "containerTitle",
    "edition", "volume", "issue", "locator", "publisher", "publisherPlace",
    "jurisdiction", "doi", "url", "accessedDate", "inTextOnly",
)
_CTR_KEYS = (
    "series", "identifier", "translator", "originalLanguage", "narrator",
    "illustrator", "reprintNote", "formatTag", "medium", "recipient",
    "description", "venue", "eventDate", "collectionName",
)
_APA_AU_KEYS = (
    "translators", "otherContributors", "hasEtAl", "titlePreserveCase", "shortTitle",
    "containerPreserveCase", "supplement", "articleNumber", "institution", "archive",
    "archiveId", "reportNumber", "version", "genre", "descriptors", "handle",
    "partLabel", "conferenceName", "conferenceLocation", "legalCitation", "court",
    "arxivId", "isDynamicWeb", "secondaryOnly",
)
_STYLE_EXTRA = {
    "apa7": ("originalDate", "originalTitle", "volumeTitle", "volumeTitlePreserveCase", "collectionTitle", "isOngoing"),
    "harvard_au": ("conferenceDate",),
}


def resolve_cli(root: Path, cli_arg: Path | None) -> Path:
    if cli_arg is not None:
        return cli_arg
    env_cli = os.environ.get("CAMP_CITE_CLI_PATH", "").strip()
    return Path(env_cli) if env_cli else root / ".lake" / "build" / "bin" / "camp-cite-cli"


def _reject_unsafe_path(path: Path, label: str, root: Path | None = None) -> None:
    if ".." in path.parts:
        raise ValueError(f"{label} must not contain '..' traversal segments.")
    if path.is_symlink():
        raise ValueError(f"{label} must not be a symlink.")
    if root is not None:
        cur, root_res = path, root.resolve()
        while cur != cur.parent:
            if cur.is_symlink():
                raise ValueError(f"{label} contains a symlink component: {cur.name}.")
            if cur.parent.resolve() == root_res:
                break
            cur = cur.parent


def _iter_safe_json_files(base: Path, subdir: Path) -> list[Path]:
    if not subdir.exists() and not subdir.is_symlink():
        return []
    if subdir.is_symlink():
        raise ValueError(f"private subdirectory '{subdir.name}' must not be a symlink.")
    if not subdir.is_dir():
        return []
    base_res, files = base.resolve(), []
    for dirpath, dirnames, filenames in os.walk(subdir, followlinks=False):
        dp = Path(dirpath)
        dirnames.sort()
        for dname in dirnames:
            if (dp / dname).is_symlink():
                raise ValueError(f"private directory contains a symlink: {dname}.")
        for fname in sorted(filenames):
            if not fname.endswith(".json"):
                continue
            cand = dp / fname
            if cand.is_symlink():
                raise ValueError(f"private file must not be a symlink: {fname}.")
            if not cand.resolve().is_relative_to(base_res):
                raise ValueError(f"private file escapes local-dir: {fname}.")
            files.append(cand)
    return files


def adapt_record(source: dict[str, object], card_id: str, style: str, section: str, overrides: dict[str, object] | None = None) -> dict[str, object]:
    merged = {**source, **(overrides or {})}
    rec: dict[str, object] = {"id": card_id, "section": section}
    for key in _SHARED_KEYS:
        if key in merged:
            rec[key] = merged[key]
    if style == "harvard_ctr":
        for key in _CTR_KEYS:
            if key in merged:
                rec[key] = merged[key]
        if "identifier" not in rec:
            alt = next((merged[k] for k in ("partLabel", "reportNumber", "legalCitation", "archiveId") if k in merged), None)
            if alt is not None:
                rec["identifier"] = alt
        if "description" not in rec and "genre" in merged:
            rec["description"] = merged["genre"]
        if "edition" not in rec and "version" in merged:
            ver = str(merged["version"])
            rec["edition"] = f"Version {ver}" if ver[:1].isdigit() else merged["version"]
        if "collectionName" not in rec and "archive" in merged:
            rec["collectionName"] = merged["archive"]
        if "venue" not in rec and "conferenceLocation" in merged:
            rec["venue"] = merged["conferenceLocation"]
        if "editors" not in rec and section == "G22.3a" and isinstance(merged.get("otherContributors"), list):
            rec["editors"] = [{**c, "role": "editor"} for c in merged["otherContributors"] if isinstance(c, dict)]
        if "containerTitle" in rec and section == "G33.3a":
            rec.setdefault("description", rec.pop("containerTitle"))
        if "creators" not in rec and "publisher" in rec and section == "G24.2":
            rec["creators"] = [{"kind": "organisation", "name": rec["publisher"]}]
        if "formatTag" not in rec and section == "G2.2":
            rec["formatTag"] = "preprint"
        if "publisher" not in rec and "institution" in merged:
            rec["publisher"] = merged["institution"]
        return rec
    for key in (*_APA_AU_KEYS, *_STYLE_EXTRA[style]):
        if key in merged:
            rec[key] = merged[key]
    if "containerTitle" not in rec and "medium" in merged:
        rec["containerTitle"] = merged["medium"]
    if "version" not in rec and style == "apa7" and "edition" in merged and section.startswith("10.10_"):
        rec["version"] = str(merged["edition"]).removeprefix("Version ").strip()
    return rec


def _run_cli_json(cli_bin: Path, payload: dict[str, object]) -> tuple[dict[str, object] | None, str]:
    proc = subprocess.run(
        [str(cli_bin)], input=json.dumps(payload, ensure_ascii=False),
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    if proc.returncode != 0:
        return None, f"cli_exit_{proc.returncode}"
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None, "invalid_cli_json"
    return (parsed, "") if isinstance(parsed, dict) else (None, "cli_output_not_object")


def _check_card_style(cli_bin: Path, card: dict[str, object], style: str, spec: dict[str, object]) -> tuple[str, str]:
    if spec.get("unsupported") is True:
        return "unsupported", str(spec.get("reason", "unsupported"))
    cid, section = str(card["id"]), str(spec["section"])
    overrides = spec.get("overrides") if isinstance(spec.get("overrides"), dict) else None
    req: dict[str, object] = {
        "schemaVersion": 1, "style": style,
        "records": [adapt_record(dict(card["source"]), cid, style, section, overrides)],
        "clusters": spec.get("clusters", card.get("clusters", [])),
    }
    if "listAllAuthorsInRefs" in spec:
        req["listAllAuthorsInRefs"] = spec["listAllAuthorsInRefs"]
    plan, err = _run_cli_json(cli_bin, req)
    if plan is None:
        return "fail", err
    exp_verdict = str(spec.get("expectedVerdict", "ready"))
    if plan.get("verdict") != exp_verdict:
        return "fail", f"verdict_mismatch:{plan.get('verdict')}!={exp_verdict}"
    bib_list = plan.get("bibliography", [])
    bib_entry = next((b for b in bib_list if b.get("recordId") == cid), None) if isinstance(bib_list, list) else None
    bib_plain = normalize_quotes(str(bib_entry.get("plain", ""))) if isinstance(bib_entry, dict) else ""
    if any(normalize_quotes(str(n)) not in bib_plain for n in spec.get("bibSubstrings", [])):
        return "fail", "bib_substring_missing"
    cl_list = plan.get("renderedClusters", [])
    cl_text = " | ".join(normalize_quotes(str(c.get("plain", ""))) for c in cl_list if isinstance(c, dict))
    if any(normalize_quotes(str(n)) not in cl_text for n in spec.get("inTextSubstrings", [])):
        return "fail", "intext_substring_missing"
    if "expectedItalics" in spec:
        runs = bib_entry.get("runs", []) if isinstance(bib_entry, dict) else []
        if [r.get("text") for r in runs if isinstance(r, dict) and r.get("style") == "italic"] != spec["expectedItalics"]:
            return "fail", "italic_runs_mismatch"
    return "pass", ""


def _check_oracle_case(cli_bin: Path, case: dict[str, object]) -> tuple[str, str]:
    plan, err = _run_cli_json(cli_bin, dict(case["input"]))
    if plan is None:
        return "fail", err
    exp_verdict = str(case.get("expectedVerdict", "ready"))
    if plan.get("verdict") != exp_verdict:
        return "fail", f"verdict_mismatch:{plan.get('verdict')}!={exp_verdict}"
    if "expectedBibliography" in case:
        got = {e["recordId"]: normalize_quotes(e["plain"]) for e in plan.get("bibliography", [])}
        if got != {k: normalize_quotes(v) for k, v in case["expectedBibliography"].items()}:
            return "fail", "bibliography_mismatch"
    if "expectedClusters" in case:
        got = {c["id"]: normalize_quotes(c["plain"]) for c in plan.get("renderedClusters", [])}
        if got != {k: normalize_quotes(v) for k, v in case["expectedClusters"].items()}:
            return "fail", "cluster_mismatch"
    if "expectedItalicRuns" in case:
        got_it = {e["recordId"]: [r["text"] for r in e.get("runs", []) if r.get("style") == "italic"] for e in plan.get("bibliography", [])}
        if got_it != case["expectedItalicRuns"]:
            return "fail", "italic_runs_mismatch"
    return "pass", ""


def _new_bucket(key: str) -> dict[str, object]:
    return {
        "label": BUCKET_LABELS[key], "present": False, "total": 0, "passed": 0, "failed": 0, "unsupported": 0,
        "byStyle": {s: {"passed": 0, "failed": 0, "unsupported": 0} for s in STYLES},
        "failedIds": [], "unsupportedIds": [],
    }


def _record(bucket: dict[str, object], item_id: str, style: str, outcome: str, reason: str, digest: hashlib._Hash) -> None:
    bucket["present"] = True
    bucket["total"] = int(bucket["total"]) + 1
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
    data = json.loads(path.read_text(encoding="utf-8"))
    if "cards" in data:
        for card in data["cards"]:
            styles_map = card.get("styles", {})
            for style in STYLES:
                if style in styles_map:
                    _record(bucket, str(card["id"]), style, *_check_card_style(cli_bin, card, style, styles_map[style]), digest)
    elif "cases" in data and default_style is not None:
        for case in data["cases"]:
            _record(bucket, str(case["id"]), default_style, *_check_oracle_case(cli_bin, case), digest)
    else:
        raise ValueError(f"Unrecognized bank format in {path.name}.")


def _write_attestation(out_path: Path, payload: dict[str, object]) -> None:
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    try:
        os.write(fd, (json.dumps(payload, indent=2) + "\n").encode("utf-8"))
    finally:
        os.close(fd)
    if os.name == "posix":
        os.chmod(out_path, 0o600)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--cli", type=Path, default=None)
    parser.add_argument("--bank", type=Path, default=None)
    parser.add_argument("--local-dir", type=Path, default=None)
    parser.add_argument("--write-attestation", action="store_true")
    parser.add_argument("--attestation-out", type=Path, default=None)
    args = parser.parse_args(argv)

    root = args.root.resolve()
    default_local = root / DEFAULT_LOCAL_REL
    in_ci = is_ci_env(os.environ)
    if in_ci and (args.local_dir is not None or args.write_attestation or default_local.exists() or default_local.is_symlink()):
        print("run_cross_style_bank: REFUSED - private local-oracle cross-style banks must never run in CI.", file=sys.stderr)
        return 2
    cli_bin = resolve_cli(root, args.cli)
    if not cli_bin.exists():
        print(f"run_cross_style_bank: ERROR - CLI binary not found at {cli_bin}. Run 'lake build' first.", file=sys.stderr)
        return 2
    bank_path = args.bank or (root / DEFAULT_BANK_REL)
    if not bank_path.is_file():
        print(f"run_cross_style_bank: ERROR - public synthetic bank not found at {bank_path}.", file=sys.stderr)
        return 2

    local_dir: Path | None = None
    att_out = args.attestation_out or (root / DEFAULT_ATTESTATION_REL)
    try:
        if not in_ci:
            cand = args.local_dir if args.local_dir is not None else default_local
            _reject_unsafe_path(cand, "--local-dir", root if args.local_dir is None else None)
            local_dir = cand if cand.exists() else None
        if args.write_attestation:
            _reject_unsafe_path(att_out, "--attestation-out", root if args.attestation_out is None else None)
    except ValueError as exc:
        print(f"run_cross_style_bank: REFUSED - {exc}", file=sys.stderr)
        return 2

    digest = hashlib.sha256()
    buckets = {k: _new_bucket(k) for k in BUCKET_LABELS}
    try:
        _eval_file(cli_bin, bank_path, buckets["public_synthetic"], digest)
        if local_dir is not None:
            for sub_name, style in OFFICIAL_SUBDIRS:
                for path in _iter_safe_json_files(local_dir, local_dir / sub_name):
                    _eval_file(cli_bin, path, buckets["private_official_guide"], digest, default_style=style)
            for path in _iter_safe_json_files(local_dir, local_dir / HUMAN_SUBDIR):
                _eval_file(cli_bin, path, buckets["private_human_verified"], digest)
    except (ValueError, json.JSONDecodeError, OSError) as exc:
        print(f"run_cross_style_bank: REFUSED - {exc}", file=sys.stderr)
        return 2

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
        _write_attestation(att_out, {
            "schemaVersion": 1, "commitSha": current_commit_sha(root),
            "generatedAtUtc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "cliBinary": cli_bin.name, "summarySha256": digest.hexdigest(), "buckets": buckets,
            "redactionNotice": "Contains redacted IDs, counts, reason codes, and digest only; zero verbatim handbook text.",
        })
        print(f"- Attestation written (mode 0600): {att_out.name}")
    return 1 if any(int(b["failed"]) > 0 for b in buckets.values()) else 0


if __name__ == "__main__":
    raise SystemExit(main())
