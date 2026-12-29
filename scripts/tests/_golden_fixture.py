"""Shared synthetic golden-vector fixture writer for traceability gate unit tests."""

from __future__ import annotations

import json
from pathlib import Path


def write_golden_file(
    root: Path,
    rel_path: str,
    vectors: list[tuple[str, list[str]]],
    style: str | None = None,
) -> Path:
    path = root / rel_path
    path.parent.mkdir(parents=True, exist_ok=True)
    vec_objs = []
    for name, sections in vectors:
        inp: dict[str, object] = {
            "schemaVersion": 1,
            "records": [{"id": f"r{i}", "section": sec} for i, sec in enumerate(sections)],
            "clusters": [],
        }
        if style is not None:
            inp["style"] = style
        vec_objs.append(
            {
                "name": name,
                "category": "synthetic",
                "input": inp,
                "expectedVerdict": "ready",
                "expectedClusters": [],
                "expectedBibliography": [],
                "expectedDiagnosticCodes": [],
            }
        )
    path.write_text(json.dumps({"schemaVersion": 1, "vectors": vec_objs}, indent=2), encoding="utf-8")
    return path
