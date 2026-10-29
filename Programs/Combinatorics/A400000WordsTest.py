#!/usr/bin/env python3
"""Bounded regression and mutation tests; run python3 -B A400000WordsTest.py.

Independent small-terrain oracle uses Fraction slopes, not integer cross-product
code from the checker. Complete retained words are checked once, including all
supplied trial rows; no expensive test is silently skipped. No work at import.
"""
from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import A400000Words as words


HERE = Path(__file__).resolve().parent


def rational_sources(terrain, t, h):
    """Independent all-intermediate-point slope comparison, exact rationals."""
    answer = []
    for source in range(t):
        endpoint_slope = Fraction(h - terrain[source], t - source)
        intermediate_slopes = [Fraction(terrain[k] - terrain[source], k - source)
                               for k in range(source + 1, t)]
        if all(slope <= endpoint_slope for slope in intermediate_slopes):
            answer.append(source)
    return answer


def rational_repeat(terrain):
    """Separate repeat oracle: immutable histories, recompute slopes per level."""
    history = ()
    N = R = 0
    trace = []
    for t in range(1, len(terrain)):
        choices = []
        for h in range(terrain[t]):
            candidates = set(rational_sources(terrain, t, h)) - set(choices)
            choices.append(min(candidates))
        past = {j for earlier in history for j in earlier}
        core = min(choices)
        new = sum(j not in past for j in choices if j != core)
        repeat = sum(j in past for j in choices if j != core)
        N += new
        R += repeat
        trace.append((choices, core, new, repeat))
        history = history + (tuple(choices),)
    return N, R, trace


def tiny_record(word=(0, 1), kind="full-leastness"):
    """Expected numbers for the hand-computable one-endpoint example only."""
    return dict(id="tiny", kind=kind,
                source=dict(original_path="/fixture/tiny.json", bytes=1, sha256="0"*64,
                            schema_keys=["word"], conversion="Hand-computed test fixture."),
                word=list(word), expected_summary=dict(H=0, L=1, S=1,
                    Dminus=0, Dselected=0, selected_equality=True,
                    unit_lowering=True, underchoice=True, full_leastness=True),
                expected_rows=[dict(t=1, counts=[1, 1])], metadata={})


def document(record):
    return dict(schema="a400000-words-v1", metadata={}, records=[record])


class LiteralGeometryTests(unittest.TestCase):
    def test_adjacent_and_empty_intermediates(self):
        self.assertEqual(words.visible_sources([3, 0], 1, 0), [0])
        self.assertIsNone(words.visibility_obstruction([3, 0], 1, 0, 0))
        self.assertEqual(words.visible_count([0, 0], 1, 10**100), 1)

    def test_exact_tie_and_blocker(self):
        # Source 0, k=1: 2*1 = 0+2 at h=2 (collinear visible).
        self.assertEqual(words.visible_sources([0, 1, 0], 2, 2), [0, 1])
        self.assertEqual(words.visible_sources([0, 1, 0], 2, 1), [1])
        self.assertEqual(words.visibility_obstruction([0, 1, 0], 2, 1, 0),
                         dict(k=1, lhs=2, rhs=1))

    def test_arbitrary_terrain_no_certificate_bound(self):
        self.assertEqual(words.visible_sources([10, 100, 0], 2, 190), [0, 1])
        self.assertEqual(words.visible_sources([10, 100, 0], 2, 189), [1])
        with self.assertRaises(words.ValidationError):
            words.validate_word([10, 100, 0], certificate=True)

    def test_arbitrary_precision(self):
        scale = 10**100
        self.assertEqual(words.visible_sources([0, scale, 0], 2, 2*scale), [0, 1])
        self.assertEqual(words.visible_sources([0, scale, 0], 2, 2*scale-1), [1])

    def test_exhaustive_small_fraction_oracle(self):
        cases = 0
        for terrain in product(range(3), repeat=4):
            for t in range(1, 4):
                for h in range(5):
                    expected = rational_sources(terrain, t, h)
                    self.assertEqual(words.visible_sources(terrain, t, h), expected,
                                     (terrain, t, h))
                    self.assertEqual(words.visible_count(terrain, t, h), len(expected))
                    cases += 1
        self.assertEqual(cases, 1215)

    def test_geometry_invalid_domains(self):
        for terrain, t, h in [([], 1, 0), ([False, 1], 1, 0), ([0, 1.0], 1, 0),
                               ([0, -1], 1, 0), ([0, 1], True, 0), ([0, 1], 1, False),
                               ([0, 1], 0, 0), ([0, 1], 2, 0), ([0, 1], 1, -1)]:
            with self.subTest(terrain=terrain, t=t, h=h), self.assertRaises(words.ValidationError):
                words.visible_sources(terrain, t, h)
        for j in [True, -1, 1, 1.0]:
            with self.subTest(j=j), self.assertRaises(words.ValidationError):
                words.visibility_obstruction([0, 1], 1, 0, j)


class BoundaryAndPropertyTests(unittest.TestCase):
    def test_empty_endpoint_range(self):
        result = words.analyze_word([7], repeat=True)
        self.assertEqual(result["rows"], [])
        s = result["summary"]
        self.assertEqual((s["L"], s["S"], s["Dminus"], s["Dselected"], s["N"], s["R"]),
                         (0, 0, 0, 0, 0, 0))
        self.assertTrue(s["full_leastness"])
        self.assertTrue(s["underchoice"])
        self.assertIsNone(s["minimum_lower_surplus"])
        self.assertEqual(result["execution"]["literal_inequalities_tested"], 0)

    def test_zero_height_convention(self):
        result = words.analyze_word([0, 0])
        s = result["summary"]
        self.assertEqual((s["required_lower_trials"], s["Dminus"], s["Dselected"]), (0, 0, 1))
        self.assertTrue(s["underchoice"])
        self.assertTrue(s["lower_fixed_point_exclusion"])
        self.assertFalse(s["selected_equality"])
        self.assertFalse(s["unit_lowering"])
        self.assertFalse(s["full_leastness"])
        self.assertIsNone(result["rows"][0]["lastlower_sources"])
        with self.assertRaisesRegex(words.ValidationError, "no minimum core"):
            words.analyze_word([0, 0], repeat=True)

    def test_signed_defects_not_truncated(self):
        s = words.analyze_word([0, 5])["summary"]
        self.assertEqual((s["Dminus"], s["Dselected"]), (-4, -4))
        self.assertFalse(s["underchoice"])
        self.assertEqual(s["first_underchoice_failure"], dict(t=1, chosen=5, h=1, count=1))

    def test_true_full_leastness(self):
        result = words.check_record(tiny_record())
        self.assertTrue(result["summary"]["full_leastness"])
        self.assertEqual(result["execution"]["checked_lower_trials"], 1)

    def test_full_leastness_not_implied_by_underchoice(self):
        s = words.analyze_word([0, 1, 1, 1])["summary"]
        self.assertTrue(s["underchoice"])
        self.assertFalse(s["selected_equality"])
        self.assertFalse(s["full_leastness"])
        self.assertEqual(s["first_selected_failure"], dict(t=3, chosen=1, count=2))

    def test_limits_are_failures_not_partial_validation(self):
        for kw in [dict(max_endpoints=0), dict(max_trials=1), dict(max_trials=True),
                   dict(repeat=1), dict(trial_maxima=[False]), dict(trial_maxima=[]),
                   dict(trial_maxima=[0])]:
            with self.subTest(kw=kw), self.assertRaises(words.ValidationError):
                words.analyze_word([0, 1], **kw)

    def test_no_early_exit_on_failed_lower_property(self):
        result = words.analyze_word([0, 5])
        self.assertEqual(result["rows"][0]["counts"], [1]*6)
        self.assertEqual(result["execution"]["checked_lower_trials"], 5)
        self.assertTrue(result["execution"]["complete"])

    def test_estimate_independent_arithmetic(self):
        # t=1: 2 trials * 1 source * 0 intermediates. t=2: 3 trials,
        # 2 sources, only source0 has one intermediate. Hence bound=3.
        self.assertEqual(words.workload([0, 1, 2]),
                         dict(trial_evaluations=5, source_evaluations=8,
                              inequality_upper_bound=3))
        result = words.analyze_word([0, 1, 2])
        self.assertEqual(result["execution"]["literal_inequalities_tested"], 3)


class SchemaAndMutationTests(unittest.TestCase):
    def reject(self, mutate, *, pattern=None):
        rec = tiny_record()
        mutate(rec)
        if pattern:
            with self.assertRaisesRegex(words.ValidationError, pattern):
                words.check_record(rec)
        else:
            with self.assertRaises(words.ValidationError):
                words.check_record(rec)

    def test_json_duplicate_keys(self):
        for text in ['{"x":1,"x":2}', '{"outer":{"t":1,"t":2}}']:
            with self.assertRaisesRegex(words.ValidationError, "duplicate key"):
                words.parse_json(text)

    def test_json_bad_syntax_and_constants(self):
        for text in ['{', 'NaN', 'Infinity', '-Infinity', b'\xff']:
            with self.subTest(text=text), self.assertRaises(words.ValidationError):
                words.parse_json(text)

    def test_bool_float_and_string_numeric_mutations(self):
        for invalid in [True, False, 1.0, "1", None]:
            with self.subTest(invalid=invalid):
                self.reject(lambda r: r["word"].__setitem__(1, invalid))
                self.reject(lambda r: r["expected_rows"][0]["counts"].__setitem__(0, invalid))
                self.reject(lambda r: r["expected_summary"].__setitem__("S", invalid))
                self.reject(lambda r: r["expected_rows"][0].__setitem__("t", invalid))
                self.reject(lambda r: r["source"].__setitem__("bytes", invalid))
        self.reject(lambda r: r["expected_summary"].__setitem__("full_leastness", 1))

    def test_missing_and_unknown_fields(self):
        self.reject(lambda r: r.pop("word"), pattern="missing fields")
        self.reject(lambda r: r.__setitem__("surprise", 1), pattern="unknown fields")
        self.reject(lambda r: r["expected_rows"][0].pop("counts"), pattern="missing fields")
        self.reject(lambda r: r["expected_summary"].__setitem__("unverified_total", 1))
        self.reject(lambda r: r.__setitem__("kind", "canonical-without-checking"))

    def test_lengths_ranges_and_schema(self):
        self.reject(lambda r: r.__setitem__("word", []))
        self.reject(lambda r: r["word"].__setitem__(1, 2))
        self.reject(lambda r: r.__setitem__("expected_rows", []))
        self.reject(lambda r: r["expected_rows"][0].__setitem__("counts", []))
        self.reject(lambda r: r["expected_rows"][0].__setitem__("counts", [1, 1, 1]))
        self.reject(lambda r: r["expected_rows"][0].__setitem__("t", 2))
        self.reject(lambda r: r["source"].__setitem__("sha256", "no hash"))
        self.reject(lambda r: r["source"].__setitem__("preserved_copy", "../escape.json"))
        self.reject(lambda r: r["source"].__setitem__("schema_keys", ["word", "word"]))
        doc = document(tiny_record())
        doc["schema"] = "unexpected"
        with self.assertRaises(words.ValidationError):
            words.validate_document(doc)

    def test_duplicate_record_word_source_and_endpoint(self):
        for mutation in [lambda r: None,
                         lambda r: r.__setitem__("id", "different"),
                         lambda r: (r.__setitem__("id", "different"), r.__setitem__("word", [1, 1]))]:
            doc = document(tiny_record())
            duplicate = deepcopy(doc["records"][0])
            mutation(duplicate)
            doc["records"].append(duplicate)
            with self.assertRaises(words.ValidationError):
                words.validate_document(doc)
        # Distinct rows with the same meaning-bearing endpoint.
        rec = tiny_record(word=(0, 1, 1))
        rec["expected_summary"] = dict(L=2, S=2)
        rec["expected_rows"] = [dict(t=1, counts=[1]), dict(t=1, counts=[1])]
        with self.assertRaisesRegex(words.ValidationError, "duplicate/out-of-range"):
            words.check_record(rec)

    def test_inconsistent_derived_and_geometric_totals(self):
        for key in ["H", "L", "S"]:
            self.reject(lambda r, key=key: r["expected_summary"].__setitem__(key, 9), pattern="contradicts word")
        self.reject(lambda r: r["expected_summary"].__setitem__("Dminus", 1), pattern="summary.Dminus")
        self.reject(lambda r: r["expected_summary"].__setitem__("Dselected", -1), pattern="summary.Dselected")
        self.reject(lambda r: r["expected_summary"].__setitem__("selected_equality", False))
        self.reject(lambda r: r["expected_rows"][0]["counts"].__setitem__(0, 0), pattern="endpoint 1, trial 0")
        self.reject(lambda r: r["expected_rows"][0]["counts"].__setitem__(1, 2), pattern="count > number")

    def test_certificate_kind_semantic_failure(self):
        rec = tiny_record(word=(0, 0))
        rec["expected_summary"] = dict(H=0, L=1, S=0)
        rec["expected_rows"] = [dict(t=1, counts=[1])]
        with self.assertRaisesRegex(words.ValidationError, "requires full_leastness"):
            words.check_record(rec)

    def test_additional_metadata_is_not_verified_fact(self):
        rec = tiny_record()
        rec["metadata"] = {"producer_label": "not a proof", "descriptive_number": False}
        self.assertTrue(words.check_record(rec)["summary"]["full_leastness"])

    def test_repeat_mutations(self):
        doc = words.load_document(HERE / "A400000Words.json")
        base = next(r for r in doc["records"] if r["id"] == "repeat38")
        def check_mutation(mutate, pattern):
            rec = deepcopy(base)
            mutate(rec)
            with self.assertRaisesRegex(words.ValidationError, pattern):
                words.check_record(rec)
        check_mutation(lambda r: r["expected_rows"][2].__setitem__("chosen_at_levels", [1, 1]), "duplicate chosen")
        check_mutation(lambda r: r["expected_rows"][2].__setitem__("chosen_at_levels", [False, 1]), "expected integer")
        check_mutation(lambda r: r["expected_rows"][2].__setitem__("core", 2), "not minimum")
        check_mutation(lambda r: r["expected_rows"][2].__setitem__("new_noncore", 2), "partition total")
        # Both sources are visible at h=1 but the least eligible rule fixes order.
        check_mutation(lambda r: r["expected_rows"][4].__setitem__("chosen_at_levels", [4, 3]), "chosen_at_levels")
        # Consistent per-row partition sizes, wrong historical classification.
        def wrong_history(r):
            r["expected_rows"][2]["new_noncore"] = 0
            r["expected_rows"][2]["repeat_noncore"] = 1
        check_mutation(wrong_history, "new_noncore")
        check_mutation(lambda r: r["expected_summary"].__setitem__("R", 38), "summary.R")


class RetainedWordsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = words.load_document(HERE / "A400000Words.json")
        cls.results = {rec["id"]: words.check_record(rec) for rec in cls.doc["records"]}

    def test_complete_five_words(self):
        self.assertEqual(set(self.results), {"equality39", "underchoice109", "lastlower241", "selected564", "repeat38"})
        expected = {"equality39": (39, 121), "underchoice109": (109, 328),
                    "lastlower241": (241, 731), "selected564": (564, 1748), "repeat38": (38, 98)}
        for id, (L, trials) in expected.items():
            with self.subTest(id=id):
                execution = self.results[id]["execution"]
                self.assertTrue(execution["complete"])
                self.assertEqual(execution["checked_endpoints"], L)
                self.assertEqual(execution["checked_lower_trials"], trials)
                self.assertLessEqual(execution["literal_inequalities_tested"], execution["inequality_upper_bound"])

    def test_refutations_are_distinct(self):
        self.assertEqual(self.results["equality39"]["summary"]["base_excess"], 4)
        self.assertEqual(self.results["underchoice109"]["summary"]["base_excess"], 1)
        self.assertEqual(self.results["lastlower241"]["summary"]["lastlower_excess"], 1)
        self.assertEqual(self.results["selected564"]["summary"]["selected_excess"], 1)
        s = self.results["repeat38"]["summary"]
        self.assertEqual((s["H"], s["L"], s["R"], s["Dminus"]), (0, 38, 39, 0))
        self.assertEqual(s["repeat_excess"], 1)
        self.assertEqual((s["lastlower_excess"], s["selected_excess"]), (-16, -20))
        self.assertEqual(s["S"], s["L"] + s["N"] + s["R"])

    def test_equality_word_not_least(self):
        s = self.results["equality39"]["summary"]
        self.assertTrue(s["selected_equality"])
        self.assertTrue(s["unit_lowering"])
        self.assertFalse(s["underchoice"])
        self.assertFalse(s["full_leastness"])
        self.assertEqual(s["first_smaller_fixed_point"], dict(t=14, chosen=4, h=1, count=1))

    def test_repeat_independent_fraction_oracle(self):
        terrain = next(r["word"] for r in self.doc["records"] if r["id"] == "repeat38")
        N, R, trace = rational_repeat(terrain)
        self.assertEqual((N, R), (21, 39))
        result = self.results["repeat38"]
        for row, (choices, core, new, repeat) in zip(result["rows"], trace):
            self.assertEqual((row["chosen_at_levels"], row["core"], row["new_noncore"], row["repeat_noncore"]),
                             (choices, core, new, repeat))
        # At endpoint 3 source 1 is the core and excluded; source 2 is new.
        self.assertEqual(result["rows"][2]["new_sources"], [2])
        # At endpoint 7, source 5 repeats even though its earlier use was as
        # endpoint 6's CORE: global usage must include earlier cores as well.
        self.assertEqual(result["rows"][5]["core"], 5)
        self.assertEqual(result["rows"][6]["repeat_sources"], [5])

    def test_l564_original_byte_identity_and_content(self):
        record = next(r for r in self.doc["records"] if r["id"] == "selected564")
        verified = words.check_preserved_copy(record["source"], HERE)
        self.assertEqual(verified["bytes"], 99539)
        self.assertEqual(verified["sha256"], "2cced75944368b98a063e934b2aa2a34ab60d8c5fe081f093cf832342a64b8a1")
        original = words.parse_json((HERE / record["source"]["preserved_copy"]).read_bytes())
        self.assertEqual(original["word"], record["word"])
        self.assertEqual([row["counts"] for row in original["rows"]],
                         [row["counts"] for row in record["expected_rows"]])
        # Derived original selected-defect table checked against recomputed rows.
        actual = [dict(t=r["t"], b=r["b"], F_selected=r["counts"][r["b"]],
                       defect=r["counts"][r["b"]]-r["b"])
                  for r in self.results["selected564"]["rows"] if r["counts"][r["b"]] > r["b"]]
        self.assertEqual(original["selected_defects"], actual)
        self.assertEqual(len(actual), 49)

    def test_preserved_copy_tamper(self):
        rec = next(r for r in self.doc["records"] if r["id"] == "selected564")
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, rec["source"]["preserved_copy"]).write_bytes(b"{}")
            with self.assertRaisesRegex(words.ValidationError, "bytes mismatch"):
                words.check_preserved_copy(rec["source"], directory)
            raw = bytearray((HERE / rec["source"]["preserved_copy"]).read_bytes())
            raw[-1] ^= 1  # Same length: byte count alone cannot detect tampering.
            Path(directory, rec["source"]["preserved_copy"]).write_bytes(raw)
            with self.assertRaisesRegex(words.ValidationError, "sha256 mismatch"):
                words.check_preserved_copy(rec["source"], directory)


class ImportAndCliTests(unittest.TestCase):
    def test_import_is_inert(self):
        # Read source BEFORE installing I/O/argv tripwires. Execute as an imported
        # module with a deliberately invalid argv. No work may touch these APIs.
        code = '''
import argparse, hashlib, json, pathlib, platform, re, sys, time
source = pathlib.Path(sys.argv[1]).read_text()
def forbidden(*args, **kwargs):
    raise RuntimeError("import attempted I/O or argument parsing")
import builtins
builtins.open = forbidden
pathlib.Path.read_text = forbidden
pathlib.Path.read_bytes = forbidden
pathlib.Path.write_text = forbidden
pathlib.Path.write_bytes = forbidden
argparse.ArgumentParser.parse_args = forbidden
sys.argv = ["imported", "--deliberately-invalid"]
exec(compile(source, "inert-module", "exec"), {"__name__": "inert_module", "__file__": "unused.py"})
'''
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run([sys.executable, "-B", "-c", code, str(HERE / "A400000Words.py")],
                                    cwd=directory, capture_output=True, text=True, timeout=20)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, "")
            self.assertEqual(result.stderr, "")
            self.assertEqual(list(Path(directory).iterdir()), [])

    def test_cli_success_estimate_and_failure(self):
        script = str(HERE / "A400000Words.py")
        success = subprocess.run([sys.executable, "-B", script, "--id", "repeat38"],
                                 capture_output=True, text=True, timeout=30)
        self.assertEqual(success.returncode, 0, success.stderr)
        report = json.loads(success.stdout)
        self.assertTrue(report["execution"]["complete"])
        self.assertEqual(report["summary"]["R"], 39)
        estimate = subprocess.run([sys.executable, "-B", script, "--estimate", "--id", "selected564"],
                                  capture_output=True, text=True, timeout=20)
        self.assertEqual(estimate.returncode, 0, estimate.stderr)
        self.assertEqual(json.loads(estimate.stdout)["estimate"]["trial_evaluations"], 2312)
        for options in [["--id", "unknown"], ["--id", "repeat38", "--max-trials", "1"],
                        ["--id", "repeat38", "--id", "repeat38"]]:
            failed = subprocess.run([sys.executable, "-B", script] + options,
                                    capture_output=True, text=True, timeout=20)
            self.assertEqual(failed.returncode, 1, failed.stdout)
            self.assertIn("validation failed:", failed.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
