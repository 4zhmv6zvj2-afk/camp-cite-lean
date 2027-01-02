#!/usr/bin/env python3
"""Mutation-killing tests for notes, superscripts, and unexpected-notes enforcement across all 4 harnesses."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import check_core_golden_vectors as cgv  # noqa: E402
import check_wire_contract as cwc  # noqa: E402
import notes_checks as nc  # noqa: E402
import run_cross_style_bank as csb  # noqa: E402
import test_integrity_lean as til  # noqa: E402

NOTE_PLAIN = "R. Patel, Coastal Design, 2nd ed., p. 4."
BIB_PLAIN = "Patel, R. Coastal Design, 2nd ed."


def _make_plan_cli(path: Path, plan: object) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload_file = path.with_suffix(".plan.json")
    payload_file.write_text(json.dumps(plan, ensure_ascii=False), encoding="utf-8")
    path.write_text(
        f"#!{sys.executable}\n"
        "import pathlib, sys\n"
        "sys.stdin.read()\n"
        f"sys.stdout.write(pathlib.Path({str(payload_file)!r}).read_text(encoding='utf-8'))\n",
        encoding="utf-8",
    )
    path.chmod(0o755)
    return path


def _note_obj(
    *,
    number: object = 1,
    cluster_id: str = "cl_1",
    plain: str = NOTE_PLAIN,
    runs: list[dict[str, str]] | None = None,
) -> dict[str, object]:
    default_runs = [
        {"style": "plain", "text": "R. Patel, "},
        {"style": "italic", "text": "Coastal Design"},
        {"style": "plain", "text": ", 2"},
        {"style": "superscript", "text": "nd"},
        {"style": "plain", "text": " ed., p. 4."},
    ]
    return {"number": number, "clusterId": cluster_id, "runs": default_runs if runs is None else runs, "plain": plain}


def _valid_notes_plan() -> dict[str, object]:
    return {
        "verdict": "ready",
        "renderedClusters": [{"id": "cl_1", "runs": [{"style": "superscript", "text": "1"}], "plain": "1"}],
        "bibliography": [
            {
                "recordId": "r1",
                "runs": [
                    {"style": "plain", "text": "Patel, R. "},
                    {"style": "italic", "text": "Coastal Design"},
                    {"style": "plain", "text": ", 2"},
                    {"style": "superscript", "text": "nd"},
                    {"style": "plain", "text": " ed."},
                ],
                "plain": BIB_PLAIN,
            }
        ],
        "notes": [_note_obj()],
        "diagnostics": [],
    }


def _valid_golden_vector() -> dict[str, object]:
    return {
        "name": "note_book",
        "category": "notes",
        "input": {"schemaVersion": 1, "records": [], "clusters": []},
        "expectedVerdict": "ready",
        "expectedClusters": [{"id": "cl_1", "plain": "1", "expectedItalics": [], "expectedSuperscripts": ["1"]}],
        "expectedBibliography": [
            {"recordId": "r1", "plain": BIB_PLAIN, "expectedItalics": ["Coastal Design"], "expectedSuperscripts": ["nd"]}
        ],
        "expectedNotes": [
            {
                "number": 1,
                "clusterId": "cl_1",
                "plain": NOTE_PLAIN,
                "expectedItalics": ["Coastal Design"],
                "expectedSuperscripts": ["nd"],
            }
        ],
        "expectedDiagnosticCodes": [],
    }


class TestWireContractNotes(unittest.TestCase):
    def _write_schema(self, root: Path, vec: dict[str, object]) -> str:
        rel = "contracts/test-wire-schema.json"
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps({"schemaVersion": 1, "bounds": {}, "goldenValidVectors": [vec], "goldenRejectionVectors": []}),
            encoding="utf-8",
        )
        return rel

    def test_valid_notes_passes_and_mutations_fail(self) -> None:
        base_vec = {
            "name": "v_notes",
            "input": {"schemaVersion": 1},
            "expectedVerdict": "ready",
            "expectedClusters": {"cl_1": "1"},
            "expectedBibliography": {"r1": BIB_PLAIN},
            "expectedNotes": [{"number": 1, "clusterId": "cl_1", "plain": NOTE_PLAIN}],
            "expectedDiagnosticCodes": [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rel = self._write_schema(root, base_vec)
            cli = _make_plan_cli(root / "cli_ok", _valid_notes_plan())
            errs, nv, _ = cwc.validate_schema_file(root, rel, cli)
            self.assertEqual(errs, [], errs)
            self.assertEqual(nv, 1)

            mutations: tuple[tuple[str, object], ...] = (
                ("wrong_plain", {**_valid_notes_plan(), "notes": [_note_obj(plain="wrong")]}),
                ("wrong_number", {**_valid_notes_plan(), "notes": [_note_obj(number=2)]}),
                ("bool_number", {**_valid_notes_plan(), "notes": [_note_obj(number=True)]}),
                ("wrong_cluster", {**_valid_notes_plan(), "notes": [_note_obj(cluster_id="cl_9")]}),
                ("missing_notes", {k: v for k, v in _valid_notes_plan().items() if k != "notes"}),
                ("notes_not_list", {**_valid_notes_plan(), "notes": "bad"}),
                ("note_not_dict", {**_valid_notes_plan(), "notes": ["bad"]}),
            )
            for label, bad_plan in mutations:
                with self.subTest(case=label):
                    bad_cli = _make_plan_cli(root / f"cli_{label}", bad_plan)
                    bad_errs, _, _ = cwc.validate_schema_file(root, rel, bad_cli)
                    self.assertTrue(any("notes" in e.lower() for e in bad_errs), f"{label}: {bad_errs}")

    def test_unexpected_notes_rejected_when_omitted_or_empty(self) -> None:
        base_plan = {k: v for k, v in _valid_notes_plan().items() if k != "notes"}
        for exp_case, extra in (("omitted", {}), ("empty", {"expectedNotes": []})):
            for bad_notes in ([], [{"number": 1, "clusterId": "cl_1", "plain": "x"}]):
                with self.subTest(exp=exp_case, notes=bad_notes), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    vec = {
                        "name": "v_no_notes",
                        "input": {"schemaVersion": 1},
                        "expectedVerdict": "ready",
                        "expectedClusters": {"cl_1": "1"},
                        "expectedBibliography": {"r1": BIB_PLAIN},
                        "expectedDiagnosticCodes": [],
                        **extra,
                    }
                    rel = self._write_schema(root, vec)
                    cli = _make_plan_cli(root / "cli", {**base_plan, "notes": bad_notes})
                    errs, _, _ = cwc.validate_schema_file(root, rel, cli)
                    self.assertTrue(any("unexpected" in e.lower() and "notes" in e.lower() for e in errs), errs)

    def test_wire_rejects_unused_run_expectation_keys(self) -> None:
        for bad_key, bad_val in (("expectedSuperscripts", ["nd"]), ("expectedItalics", ["Coastal Design"])):
            with self.subTest(key=bad_key), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                vec = {
                    "name": "v_wire_extra",
                    "input": {"schemaVersion": 1},
                    "expectedVerdict": "ready",
                    "expectedClusters": {"cl_1": "1"},
                    "expectedBibliography": {"r1": BIB_PLAIN},
                    "expectedNotes": [{"number": 1, "clusterId": "cl_1", "plain": NOTE_PLAIN, bad_key: bad_val}],
                    "expectedDiagnosticCodes": [],
                }
                rel = self._write_schema(root, vec)
                cli = _make_plan_cli(root / "cli", _valid_notes_plan())
                errs, _, _ = cwc.validate_schema_file(root, rel, cli)
                self.assertTrue(any(bad_key in e for e in errs), errs)


class TestCoreGoldenVectorsNotesAndSuperscripts(unittest.TestCase):
    def _run_with(self, vec: dict[str, object], plan: object) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            vfile = root / "Tests" / "CoreGoldenVectors.json"
            vfile.parent.mkdir(parents=True)
            vfile.write_text(json.dumps({"schemaVersion": 1, "vectors": [vec]}), encoding="utf-8")
            cli = _make_plan_cli(root / "cli", plan)
            errs, _, _ = cgv.validate_vectors(root, cli)
            return errs

    def test_valid_notes_and_superscripts_pass(self) -> None:
        self.assertEqual(self._run_with(_valid_golden_vector(), _valid_notes_plan()), [])

    def test_notes_and_superscript_mutations_fail(self) -> None:
        plain_bib_runs = [
            {"style": "plain", "text": "Patel, R. "},
            {"style": "italic", "text": "Coastal Design"},
            {"style": "plain", "text": ", 2nd ed."},
        ]
        no_sup_note_runs = [
            {"style": "plain", "text": "R. Patel, "},
            {"style": "italic", "text": "Coastal Design"},
            {"style": "plain", "text": ", 2nd ed., p. 4."},
        ]
        no_ital_note_runs = [
            {"style": "plain", "text": "R. Patel, Coastal Design, 2"},
            {"style": "superscript", "text": "nd"},
            {"style": "plain", "text": " ed., p. 4."},
        ]
        cases: tuple[tuple[str, dict[str, object], str], ...] = (
            ("cluster_sup_mismatch", {**_valid_notes_plan(), "renderedClusters": [{"id": "cl_1", "runs": [{"style": "plain", "text": "1"}], "plain": "1"}]}, "superscript"),
            ("bib_sup_mismatch", {**_valid_notes_plan(), "bibliography": [{"recordId": "r1", "runs": plain_bib_runs, "plain": BIB_PLAIN}]}, "superscript"),
            ("note_sup_mismatch", {**_valid_notes_plan(), "notes": [_note_obj(runs=no_sup_note_runs)]}, "superscript"),
            ("note_italic_mismatch", {**_valid_notes_plan(), "notes": [_note_obj(runs=no_ital_note_runs)]}, "italic"),
            ("note_concat_mismatch", {**_valid_notes_plan(), "notes": [_note_obj(runs=[{"style": "plain", "text": "short"}])]}, "concatenation"),
            ("note_number_mismatch", {**_valid_notes_plan(), "notes": [_note_obj(number=2)]}, "number"),
            ("note_bool_number", {**_valid_notes_plan(), "notes": [_note_obj(number=True)]}, "number"),
            ("note_cluster_mismatch", {**_valid_notes_plan(), "notes": [_note_obj(cluster_id="cl_2")]}, "clusterId"),
            ("note_plain_mismatch", {**_valid_notes_plan(), "notes": [_note_obj(plain="Wrong.")]}, "plain"),
            ("notes_not_list", {**_valid_notes_plan(), "notes": {}}, "notes"),
            ("note_not_dict", {**_valid_notes_plan(), "notes": [123]}, "notes"),
        )
        for label, bad_plan, needle in cases:
            with self.subTest(case=label):
                errs = self._run_with(_valid_golden_vector(), bad_plan)
                self.assertTrue(any(needle in e for e in errs), f"{label}: {errs}")

    def test_unexpected_notes_and_malformed_shapes_rejected(self) -> None:
        base_vec = {k: v for k, v in _valid_golden_vector().items() if k != "expectedNotes"}
        base_plan = {k: v for k, v in _valid_notes_plan().items() if k != "notes"}
        self.assertEqual(self._run_with(base_vec, base_plan), [])
        for vec_variant in (base_vec, {**base_vec, "expectedNotes": []}):
            for bad_notes in ([], _valid_notes_plan()["notes"]):
                with self.subTest(has_key="expectedNotes" in vec_variant, n=len(bad_notes)):  # type: ignore[arg-type]
                    errs = self._run_with(vec_variant, {**base_plan, "notes": bad_notes})
                    self.assertTrue(any("unexpected" in e.lower() and "notes" in e.lower() for e in errs), errs)
        bad_shapes = (
            ({**base_vec, "expectedNotes": "bad"}, "expectedNotes"),
            ({**base_vec, "expectedClusters": [{"id": "cl_1", "plain": "1", "expectedItalics": [], "expectedSuperscripts": "1"}]}, "expectedSuperscripts"),
        )
        for bad_vec, needle in bad_shapes:
            with self.subTest(shape=needle):
                errs = self._run_with(bad_vec, base_plan)
                self.assertTrue(any(needle in e for e in errs), errs)


class TestCrossStyleBankNotes(unittest.TestCase):
    def test_card_notes_and_unexpected_notes(self) -> None:
        card = {
            "id": "c_note",
            "source": {"title": [{"kind": "plainWord", "text": "Coastal"}]},
            "clusters": [{"id": "cl_1", "mode": "parenthetical", "items": [{"recordId": "c_note"}]}],
        }
        plan_ok = _valid_notes_plan()
        plan_ok["bibliography"][0]["recordId"] = "c_note"  # type: ignore[index]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cli_ok = _make_plan_cli(root / "cli_ok", plan_ok)
            spec_ok = {"section": "G1.1", "noteSubstrings": ["Coastal Design", "p. 4."], "expectedNoteItalics": [["Coastal Design"]]}
            self.assertEqual(csb._check_card_style(cli_ok, card, "harvard_ctr", spec_ok), ("pass", ""))
            self.assertEqual(csb._check_card_style(cli_ok, card, "harvard_ctr", {**spec_ok, "noteSubstrings": ["Absent"]}), ("fail", "note_substring_missing"))
            self.assertEqual(csb._check_card_style(cli_ok, card, "harvard_ctr", {**spec_ok, "expectedNoteItalics": [["Wrong"]]}), ("fail", "note_italic_runs_mismatch"))
            self.assertEqual(csb._check_card_style(cli_ok, card, "harvard_ctr", {"section": "G1.1"}), ("fail", "unexpected_notes"))
            cli_empty = _make_plan_cli(root / "cli_empty", {**plan_ok, "notes": []})
            self.assertEqual(csb._check_card_style(cli_empty, card, "harvard_ctr", {"section": "G1.1"}), ("fail", "unexpected_notes"))
            cli_bad = _make_plan_cli(root / "cli_bad", {**plan_ok, "notes": "bad"})
            self.assertEqual(csb._check_card_style(cli_bad, card, "harvard_ctr", spec_ok), ("fail", "notes_malformed"))

    def test_oracle_case_notes_and_unexpected_notes(self) -> None:
        plan_ok = _valid_notes_plan()
        plan_ok["notes"] = [_note_obj(plain="R. Patel, \u2018Coastal Design\u2019, p. 4.")]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cli_ok = _make_plan_cli(root / "cli_ok", plan_ok)
            case_ok = {
                "id": "o1",
                "input": {"schemaVersion": 1},
                "expectedNotes": [{"number": 1, "clusterId": "cl_1", "plain": "R. Patel, 'Coastal Design', p. 4."}],
                "expectedNoteItalicRuns": [["Coastal Design"]],
            }
            self.assertEqual(csb._check_oracle_case(cli_ok, case_ok), ("pass", ""))
            self.assertEqual(
                csb._check_oracle_case(cli_ok, {**case_ok, "expectedNotes": [{"number": 2, "clusterId": "cl_1", "plain": "R. Patel, 'Coastal Design', p. 4."}]}),
                ("fail", "notes_mismatch"),
            )
            self.assertEqual(csb._check_oracle_case(cli_ok, {**case_ok, "expectedNoteItalicRuns": [["Other"]]}), ("fail", "note_italic_runs_mismatch"))
            self.assertEqual(csb._check_oracle_case(cli_ok, {"id": "o2", "input": {"schemaVersion": 1}}), ("fail", "unexpected_notes"))
            cli_bad = _make_plan_cli(root / "cli_bad", {**plan_ok, "notes": ["bad"]})
            self.assertEqual(csb._check_oracle_case(cli_bad, case_ok), ("fail", "notes_malformed"))

    def test_malformed_note_runs_returns_notes_malformed(self) -> None:
        card = {
            "id": "c_note",
            "source": {"title": [{"kind": "plainWord", "text": "Coastal"}]},
            "clusters": [{"id": "cl_1", "mode": "parenthetical", "items": [{"recordId": "c_note"}]}],
        }
        base_plan = _valid_notes_plan()
        base_plan["bibliography"][0]["recordId"] = "c_note"  # type: ignore[index]
        card_spec = {"section": "G1.1", "expectedNoteItalics": [["Coastal Design"]]}
        oracle_case = {
            "id": "o_runs",
            "input": {"schemaVersion": 1},
            "expectedNoteItalicRuns": [["Coastal Design"]],
        }
        bad_notes: tuple[tuple[str, dict[str, object]], ...] = (
            ("null_runs", {"number": 1, "clusterId": "c", "plain": "x", "runs": None}),
            ("non_list_runs", {"number": 1, "clusterId": "c", "plain": "x", "runs": "bad"}),
            ("non_dict_run_item", {"number": 1, "clusterId": "c", "plain": "x", "runs": ["bad"]}),
            ("missing_runs", {"number": 1, "clusterId": "c", "plain": "x"}),
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for label, note in bad_notes:
                with self.subTest(case=label):
                    cli = _make_plan_cli(root / f"cli_{label}", {**base_plan, "notes": [note]})
                    self.assertEqual(csb._check_card_style(cli, card, "harvard_ctr", card_spec), ("fail", "notes_malformed"))
                    self.assertEqual(csb._check_oracle_case(cli, oracle_case), ("fail", "notes_malformed"))
        self.assertEqual(nc.extract_styled_runs({"runs": None}, "italic"), [])
        self.assertEqual(nc.extract_styled_runs({"runs": "bad"}, "italic"), [])


class TestIntegrityGateNotesSupport(unittest.TestCase):
    def test_accepts_notes_only_assertions_and_rejects_empty(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Tests").mkdir()
            (root / "Tests" / "CoreGoldenVectors.json").write_text(
                json.dumps(
                    {
                        "schemaVersion": 1,
                        "vectors": [
                            {"name": "notes_only_ok", "expectedClusters": [], "expectedBibliography": [], "expectedDiagnosticCodes": [], "expectedNotes": [{"number": 1, "clusterId": "c1", "plain": "Note."}]},
                            {"name": "all_empty_bad", "expectedClusters": [], "expectedBibliography": [], "expectedDiagnosticCodes": [], "expectedNotes": []},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            (root / "Tests" / "CrossStyleSyntheticBank.json").write_text(
                json.dumps(
                    {
                        "schemaVersion": 1,
                        "cards": [
                            {"id": "notes_sub_ok", "styles": {"harvard_ctr": {"section": "G1.1", "noteSubstrings": ["Patel"]}}},
                            {"id": "notes_ital_ok", "styles": {"harvard_ctr": {"section": "G1.1", "expectedNoteItalics": [["Title"]]}}},
                            {"id": "notes_empty_bad", "styles": {"harvard_ctr": {"section": "G1.1", "noteSubstrings": [""]}}},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errs, checked = til.check_golden_vectors(root)
            joined = "\n".join(errs)
            self.assertEqual(checked, 5)
            self.assertNotIn("notes_only_ok", joined)
            self.assertNotIn("notes_sub_ok", joined)
            self.assertNotIn("notes_ital_ok", joined)
            self.assertIn("all_empty_bad", joined)
            self.assertIn("notes_empty_bad", joined)


if __name__ == "__main__":
    unittest.main()
