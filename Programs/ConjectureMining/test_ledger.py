import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("ledger.py")
SPEC = importlib.util.spec_from_file_location("mining_ledger", MODULE_PATH)
assert SPEC and SPEC.loader
ledger = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = ledger
SPEC.loader.exec_module(ledger)


def claim(**updates):
    value = {
        "id": "Conjecture 1", "location": "p. 3", "kind": "conjecture",
        "statement": "For every n, something holds.", "status": "blocked",
        "lean_file": None, "lean_declaration": None, "notes": "Needs a lemma.",
    }
    value.update(updates)
    return value


def manifest(team="number-theory", claims=None):
    return {
        "round": 1,
        "team": team,
        "seeds": [{"oeis_id": "A000001", "url": "https://oeis.org/A000001", "novelty_evidence": "Compared against selected sources."}],
        "papers": [{
            "id": "arXiv:1234.5678", "title": "A paper", "url": "https://arxiv.org/abs/1234.5678",
            "selection_reason": "Directly discusses the seed.", "inventory_complete": True,
            "claims": claims if claims is not None else [claim()],
        }],
        "edges": [{"relation": "seed_paper", "nodes": ["A000001", "arXiv:1234.5678"], "evidence": "Paper mentions sequence."}],
        "frontier": [{"id": "next-1", "reason": "A citation remains.", "next_action": "Inspect the primary source."}],
        "checks": [{"command": "lake env lean X.lean", "result": "not run in fixture"}],
    }


class Fixture(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.repo = Path(self.temp.name)
        (self.repo / "Proofs").mkdir()

    def tearDown(self):
        self.temp.cleanup()

    def write_manifest(self, directory="NumberTheory", value=None):
        path = self.repo / "Proofs/Sorry/Mining" / directory / "manifest.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(value if value is not None else manifest()), encoding="utf-8")
        return path

    def run_validation(self):
        diagnostics = []
        manifests = ledger.discover(self.repo, diagnostics)
        ledger.validate(self.repo, manifests, diagnostics)
        ledger.duplicate_diagnostics(manifests, diagnostics)
        return manifests, diagnostics

    def test_absent_manifests_are_informational(self):
        manifests, diagnostics = self.run_validation()
        self.assertEqual([], manifests)
        self.assertEqual(3, sum(d.code == "absent" for d in diagnostics))
        self.assertFalse(any(d.severity == "error" for d in diagnostics))

    def test_valid_manifest_and_namespace_aware_declaration(self):
        lean = self.repo / "Proofs" / "Example.lean"
        lean.write_text("""/- theorem Fake.name : True := by trivial -/\nnamespace Mine\nsection\ntheorem result : True := by trivial\nend\nend Mine\n""", encoding="utf-8")
        self.write_manifest(value=manifest(claims=[claim(
            status="proved", lean_file="Proofs/Example.lean", lean_declaration="Mine.result")]))
        manifests, diagnostics = self.run_validation()
        self.assertEqual(1, len(manifests))
        self.assertFalse([d for d in diagnostics if d.severity == "error"], diagnostics)
        self.assertEqual(1, ledger.status_counts(manifests)["proved"])

    def test_comment_is_not_a_declaration(self):
        (self.repo / "Proofs/Fake.lean").write_text("-- theorem Mine.result : True := by trivial\n", encoding="utf-8")
        self.write_manifest(value=manifest(claims=[claim(
            status="formalized_sorry", lean_file="Proofs/Fake.lean", lean_declaration="Mine.result")]))
        _, diagnostics = self.run_validation()
        self.assertTrue(any(d.code == "declaration_not_found" for d in diagnostics))

    def test_strict_types_and_cross_field_requirements(self):
        value = manifest(claims=[claim(status="proved")])
        value["papers"][0]["inventory_complete"] = 1
        value["edges"] = {"not": "a list"}
        self.write_manifest(value=value)
        _, diagnostics = self.run_validation()
        codes = {d.code for d in diagnostics if d.severity == "error"}
        self.assertTrue({"type", "artifact_required"}.issubset(codes), diagnostics)

    def test_positive_rounds_are_accepted_but_bool_and_nonpositive_are_not(self):
        value = manifest()
        value["round"] = 4
        self.write_manifest(value=value)
        _, diagnostics = self.run_validation()
        self.assertFalse(any(d.code == "round" for d in diagnostics), diagnostics)

        for invalid in (True, 0, -1):
            with self.subTest(round=invalid):
                value["round"] = invalid
                self.write_manifest(value=value)
                _, diagnostics = self.run_validation()
                self.assertTrue(any(d.code == "round" for d in diagnostics), diagnostics)

    def test_malformed_enum_types_report_cli_errors_without_tracebacks(self):
        mutations = {
            "team": lambda value: value.__setitem__("team", []),
            "claim.kind": lambda value: value["papers"][0]["claims"][0].__setitem__("kind", []),
            "claim.status": lambda value: value["papers"][0]["claims"][0].__setitem__("status", []),
            "edge.relation": lambda value: value["edges"][0].__setitem__("relation", {}),
        }
        for field, mutate in mutations.items():
            with self.subTest(field=field):
                value = manifest()
                mutate(value)
                self.write_manifest(value=value)
                completed = subprocess.run(
                    [sys.executable, str(MODULE_PATH), "--repo", str(self.repo), "validate"],
                    text=True, capture_output=True, check=False)
                self.assertEqual(1, completed.returncode, completed)
                self.assertNotIn("Traceback", completed.stderr)
                self.assertIn("must be a nonempty string", completed.stdout)

    def test_traversal_and_symlink_escape_are_rejected(self):
        outside = self.repo / "Outside.lean"
        outside.write_text("theorem bad : True := by trivial\n", encoding="utf-8")
        self.write_manifest(value=manifest(claims=[claim(
            status="proved", lean_file="Proofs/../Outside.lean", lean_declaration="bad")]))
        _, diagnostics = self.run_validation()
        self.assertTrue(any(d.code == "lean_path" for d in diagnostics))

        self.temp.cleanup()
        self.temp = tempfile.TemporaryDirectory()
        self.repo = Path(self.temp.name)
        (self.repo / "Proofs").mkdir()
        external_dir = self.repo / "external"
        external_dir.mkdir()
        (external_dir / "Escape.lean").write_text("theorem bad : True := by trivial\n", encoding="utf-8")
        (self.repo / "Proofs/link").symlink_to(external_dir, target_is_directory=True)
        self.write_manifest(value=manifest(claims=[claim(
            status="proved", lean_file="Proofs/link/Escape.lean", lean_declaration="bad")]))
        _, diagnostics = self.run_validation()
        self.assertTrue(any(d.code == "lean_path" for d in diagnostics))

    def test_claim_identity_is_paper_local(self):
        value = manifest(claims=[claim(id="Problem 1")])
        second = dict(value["papers"][0])
        second["id"] = "doi:10.example/other"
        second["claims"] = [claim(id="Problem 1")]
        value["papers"].append(second)
        self.write_manifest(value=value)
        _, diagnostics = self.run_validation()
        self.assertFalse(any(d.code == "duplicate_claim" and d.severity == "error" for d in diagnostics), diagnostics)

    def test_shared_identities_are_diagnostics_and_records_are_retained(self):
        self.write_manifest(value=manifest())
        other = manifest(team="graphs")
        other["seeds"][0]["novelty_evidence"] = "A different bounded search."
        self.write_manifest("Graphs", other)
        manifests, diagnostics = self.run_validation()
        self.assertTrue(any(d.code == "duplicate_seed" and d.severity == "warning" for d in diagnostics))
        merged = ledger.merged_document(manifests)
        seed_node = next(n for n in merged["hypergraph"]["nodes"] if n["kind"] == "seed")
        self.assertEqual(2, len(seed_node["occurrences"]))

    def test_merge_is_deterministic(self):
        self.write_manifest(value=manifest())
        manifests, diagnostics = self.run_validation()
        self.assertFalse(any(d.severity == "error" for d in diagnostics))
        one = json.dumps(ledger.merged_document(manifests), sort_keys=True)
        two = json.dumps(ledger.merged_document(list(reversed(manifests))), sort_keys=True)
        self.assertEqual(one, two)

    def test_cli_refuses_merge_on_error(self):
        self.write_manifest(value=manifest(claims=[claim(status="proved")]))
        output = self.repo / "merged.json"
        completed = subprocess.run(
            [sys.executable, str(MODULE_PATH), "--repo", str(self.repo), "merge", "-o", str(output)],
            text=True, capture_output=True, check=False)
        self.assertEqual(1, completed.returncode)
        self.assertFalse(output.exists())
        self.assertIn("merge refused", completed.stderr)

    def test_duplicate_json_keys_are_rejected(self):
        path = self.repo / "Proofs/Sorry/Mining/NumberTheory/manifest.json"
        path.parent.mkdir(parents=True)
        path.write_text('{"round":1,"round":1}', encoding="utf-8")
        _, diagnostics = self.run_validation()
        self.assertTrue(any(d.code == "json" and "duplicate" in d.message for d in diagnostics))


if __name__ == "__main__":
    unittest.main()
