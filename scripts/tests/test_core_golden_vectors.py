#!/usr/bin/env python3
"""Unit and negative mutation-killing tests for Gate 8b (scripts/check_core_golden_vectors.py)."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import check_core_golden_vectors as cgv  # noqa: E402


def _sample_vector(name: str = "sample_book") -> dict[str, object]:
    return {
        "name": name,
        "category": "books",
        "input": {"schemaVersion": 1, "records": [], "clusters": []},
        "expectedVerdict": "ready",
        "expectedClusters": [
            {"id": "cl_1", "plain": "(Patel, 2024)", "expectedItalics": []}
        ],
        "expectedBibliography": [
            {
                "recordId": "b1",
                "plain": "Patel, R. (2024) Coastal design. Harbour Press.",
                "expectedItalics": ["Coastal design"],
            },
            {
                "recordId": "b2",
                "plain": "Silva, M. (2024) Tidal flows. Harbour Press.",
                "expectedItalics": ["Tidal flows"],
            },
        ],
        "expectedDiagnosticCodes": [],
    }


def _matching_plan() -> dict[str, object]:
    return {
        "verdict": "ready",
        "renderedClusters": [
            {"id": "cl_1", "runs": [{"style": "plain", "text": "(Patel, 2024)"}], "plain": "(Patel, 2024)"}
        ],
        "bibliography": [
            {
                "recordId": "b1",
                "runs": [
                    {"style": "plain", "text": "Patel, R. (2024) "},
                    {"style": "italic", "text": "Coastal design"},
                    {"style": "plain", "text": ". Harbour Press."},
                ],
                "plain": "Patel, R. (2024) Coastal design. Harbour Press.",
            },
            {
                "recordId": "b2",
                "runs": [
                    {"style": "plain", "text": "Silva, M. (2024) "},
                    {"style": "italic", "text": "Tidal flows"},
                    {"style": "plain", "text": ". Harbour Press."},
                ],
                "plain": "Silva, M. (2024) Tidal flows. Harbour Press.",
            },
        ],
        "diagnostics": [],
    }


def _write_repo(tmp: Path, payload: object) -> tuple[Path, Path]:
    vec_file = tmp / "Tests" / "CoreGoldenVectors.json"
    vec_file.parent.mkdir(parents=True, exist_ok=True)
    vec_file.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    cli_bin = tmp / ".lake" / "build" / "bin" / "camp-cite-cli"
    cli_bin.parent.mkdir(parents=True, exist_ok=True)
    cli_bin.write_text("", encoding="utf-8")
    return tmp, cli_bin


class TestCoreGoldenVectorsGate(unittest.TestCase):
    def test_passes_on_real_repo(self) -> None:
        cli_bin = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"
        self.assertTrue(cli_bin.is_file(), f"camp-cite-cli binary missing at {cli_bin}; run 'lake build' first")
        errors, n_vectors, n_categories = cgv.validate_vectors(ROOT, cli_bin)
        self.assertEqual(errors, [], f"Real repo golden vectors failed: {errors}")
        self.assertGreaterEqual(n_vectors, 25)
        self.assertGreaterEqual(n_categories, 10)

    def test_apa_golden_vectors_pass_on_real_repo(self) -> None:
        cli_bin = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"
        self.assertTrue(cli_bin.is_file(), f"camp-cite-cli binary missing at {cli_bin}; run 'lake build' first")
        errors, n_vectors, n_categories = cgv.validate_vectors(
            ROOT, cli_bin, Path("Tests") / "APAGoldenVectors.json"
        )
        self.assertEqual(errors, [], f"APA golden vectors failed: {errors}")
        self.assertGreaterEqual(n_vectors, 40)
        self.assertGreaterEqual(n_categories, 10)

    def test_harvard_au_golden_vectors_pass_on_real_repo(self) -> None:
        cli_bin = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"
        self.assertTrue(cli_bin.is_file(), f"camp-cite-cli binary missing at {cli_bin}; run 'lake build' first")
        errors, n_vectors, n_categories = cgv.validate_vectors(
            ROOT, cli_bin, Path("Tests") / "HarvardAUGoldenVectors.json"
        )
        self.assertEqual(errors, [], f"Harvard AU golden vectors failed: {errors}")
        self.assertGreaterEqual(n_vectors, 60)
        self.assertGreaterEqual(n_categories, 15)

    def test_ctr13_leaf_golden_vectors_pass_on_real_repo(self) -> None:
        cli_bin = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"
        self.assertTrue(cli_bin.is_file(), f"camp-cite-cli binary missing at {cli_bin}; run 'lake build' first")
        errors, n_vectors, n_categories = cgv.validate_vectors(
            ROOT, cli_bin, Path("Tests") / "CTR13LeafVectors.json"
        )
        self.assertEqual(errors, [], f"CTR 13th leaf golden vectors failed: {errors}")
        self.assertGreaterEqual(n_vectors, 140)
        self.assertGreaterEqual(n_categories, 25)

    def test_fails_closed_when_vector_file_missing_or_invalid_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            errors, _, _ = cgv.validate_vectors(root)
            self.assertTrue(any("missing" in e for e in errors), errors)

            vec_file = root / "Tests" / "CoreGoldenVectors.json"
            vec_file.parent.mkdir(parents=True)
            vec_file.write_text("{not json", encoding="utf-8")
            errors2, _, _ = cgv.validate_vectors(root)
            self.assertTrue(any("invalid JSON" in e for e in errors2), errors2)

    def test_fails_closed_on_malformed_vectors(self) -> None:
        bad_payloads = [
            ({"schemaVersion": 2, "vectors": [_sample_vector()]}, "schemaVersion"),
            ({"schemaVersion": 1, "vectors": []}, "non-empty list"),
            ({"schemaVersion": 1, "vectors": [_sample_vector("dup"), _sample_vector("dup")]}, "duplicate vector name"),
            (
                {
                    "schemaVersion": 1,
                    "vectors": [{**_sample_vector(), "expectedVerdict": "unknown"}],
                },
                "expectedVerdict",
            ),
            (
                {
                    "schemaVersion": 1,
                    "vectors": [
                        {
                            **_sample_vector(),
                            "expectedBibliography": [{"recordId": "b1", "plain": "x"}],
                        }
                    ],
                },
                "expectedItalics",
            ),
        ]
        for payload, expected_substr in bad_payloads:
            with self.subTest(expected=expected_substr), tempfile.TemporaryDirectory() as tmp:
                root, cli = _write_repo(Path(tmp), payload)
                errors, _, _ = cgv.validate_vectors(root, cli)
                self.assertTrue(any(expected_substr in e for e in errors), errors)

    def test_fails_closed_on_output_mutations(self) -> None:
        mutations: list[tuple[str, dict[str, object], str]] = []

        # 1. Plain text mismatch
        p_plain = _matching_plan()
        p_plain["renderedClusters"] = [
            {"id": "cl_1", "runs": [{"style": "plain", "text": "(Patel, 2025)"}], "plain": "(Patel, 2025)"}
        ]
        mutations.append(("plain_mismatch", p_plain, "plain text mismatch"))

        # 2. Bibliography order swapped
        p_order = _matching_plan()
        p_order["bibliography"] = list(reversed(p_order["bibliography"]))  # type: ignore[arg-type]
        mutations.append(("bib_order_swapped", p_order, "bibliography order/IDs mismatch"))

        # 3. Italic runs mismatch (title accidentally plain)
        p_ital = _matching_plan()
        p_ital["bibliography"][0] = {  # type: ignore[index]
            "recordId": "b1",
            "runs": [{"style": "plain", "text": "Patel, R. (2024) Coastal design. Harbour Press."}],
            "plain": "Patel, R. (2024) Coastal design. Harbour Press.",
        }
        mutations.append(("italic_mismatch", p_ital, "italic runs mismatch"))

        # 4. Runs concatenation disagrees with plain
        p_concat = _matching_plan()
        p_concat["renderedClusters"] = [
            {"id": "cl_1", "runs": [{"style": "plain", "text": "(Patel)"}], "plain": "(Patel, 2024)"}
        ]
        mutations.append(("runs_concat_mismatch", p_concat, "runs concatenation mismatch"))

        # 5. Verdict mismatch
        p_verdict = _matching_plan()
        p_verdict["verdict"] = "refused"
        mutations.append(("verdict_mismatch", p_verdict, "verdict mismatch"))

        # 6. Diagnostics mismatch
        p_diag = _matching_plan()
        p_diag["diagnostics"] = [{"code": "MISSING_TITLE", "severity": "error", "message": "x"}]
        mutations.append(("diagnostics_mismatch", p_diag, "diagnostics mismatch"))

        for label, bad_plan, expected_substr in mutations:
            with self.subTest(mutation=label), tempfile.TemporaryDirectory() as tmp:
                root, cli = _write_repo(Path(tmp), {"schemaVersion": 1, "vectors": [_sample_vector()]})
                fake_proc = subprocess.CompletedProcess(
                    [str(cli)], 0, stdout=json.dumps(bad_plan), stderr=""
                )
                with mock.patch.object(cgv, "run_cli", return_value=fake_proc):
                    errors, _, _ = cgv.validate_vectors(root, cli)
                self.assertTrue(any(expected_substr in e for e in errors), f"{label}: {errors}")

    def test_fails_closed_on_cli_error_and_uses_utf8(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, cli = _write_repo(Path(tmp), {"schemaVersion": 1, "vectors": [_sample_vector()]})
            fail_proc = subprocess.CompletedProcess([str(cli)], 1, stdout="", stderr="boom")
            with mock.patch.object(cgv, "run_cli", return_value=fail_proc):
                errors, _, _ = cgv.validate_vectors(root, cli)
            self.assertTrue(any("exited with 1" in e for e in errors), errors)

        ok_proc = subprocess.CompletedProcess(["cli"], 0, stdout="{}", stderr="")
        with mock.patch.object(cgv.subprocess, "run", return_value=ok_proc) as run_mock:
            cgv.run_cli(Path("camp-cite-cli"), "{}")
        self.assertEqual(run_mock.call_args.kwargs.get("encoding"), "utf-8")


if __name__ == "__main__":
    unittest.main()
