#!/usr/bin/env python3
"""Validate retained Round-2 evidence (not a replacement for Lean or source review)."""
import ast
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
manifest = json.loads((HERE / "manifest.json").read_text())
assert manifest["round"] == 2
assert len(manifest["seeds"]) == 2
assert len(manifest["papers"]) == 2
assert all(p["inventory_complete"] is True for p in manifest["papers"])
# Round-1 artifacts are retained byte-for-byte, not merely reinterpreted.
prior_hashes = {
    "EuclidMullin.lean": "9db78b3a8c3b2ff01c5f57606dc0efe236c5bdc3ba8df5991eb3b46f7d4f4fe6",
    "BookerSourceAudit.md": "1bb191a3a7da593e3e575a79b6bd63c90125099126d45a69e6fc67715ba64823",
    "LeanAudit.md": "dd2fcd4df99ed0ad869d654931fa79b4f1a3b2bab902864be15de25a3c864625",
    "SemanticReview.md": "9b8efbd1c1a854e6008f9ae5eae28a3b588712a3493eda7b0467fbbcfdd025ff",
    "Research.md": "10eb77bae6363834e11b34c571f46ac630d5d2b7b2a42c6a08cc1913ffd35736",
    "Experiments.py": "1232a6e7ba422c2c42d825922ed5faf38e0c6d818868fd9591d3e390b2559dcc",
    "Experiments.md": "571b702d3d43bb9d2febd28cdac2ab5309d36551e14474f115a5d11effa6e7cd",
}
for name, digest in prior_hashes.items():
    assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, name

# Round-1 provenance and frontier history are retained as exact semantic prefixes.
# Digests use canonical key ordering, UTF-8 and ensure_ascii=False; arrays keep order.
prior_ledger_prefixes = {'seeds': (2, '6b19a431c45ff1c4b0936f9f92d26fa257a6baf1b38f1045acdbb292ace04160'), 'papers': (1, '4a0a18cf599c1eabfdedbb8177723f13471c449618536f15321846c24a1717da'), 'edges': (15, '2b64126a73383209a90b4c0eb507d73e076b461f71f50ae57cf61f09e6f0114e'), 'frontier': (8, 'c7cf62e4050b86c84fb036948f6c5c27a1409ddf27e570a5b427c26be50cbfdb'), 'checks': (8, 'd398b84d22a7b364e242608bc6b1e697918f2b315468f072fc83682869bb93b0')}
for key, (length, digest) in prior_ledger_prefixes.items():
    retained = manifest[key][:length]
    assert hashlib.sha256(json.dumps(retained, sort_keys=True, ensure_ascii=False).encode()).hexdigest() == digest, key

# Validate every theorem's transitive printed axioms, not just warning totals.
expected = {
    "EuclidMullin.lean": ("ChuaBaseCompile.log", "EuclidMullinClaims", 11, 5),
    "ChuaSupport.lean": ("ChuaSupportCompile.log", "EuclidMullinClaims", 22, 0),
    "GraphClaims.lean": ("GraphCompile.log", "EuclidMullinGraphClaims", 13, 17),
}
proved_total = admitted_total = 0
all_records = {}
for source, (log_name, namespace, proved, admitted) in expected.items():
    text = (HERE / source).read_text()
    log = (HERE / log_name).read_text()
    assert "set_option autoImplicit false" in text, source
    assert not re.search(r"\berror:", log), log_name
    declarations = re.findall(r"^theorem\s+(\w+)", text, re.M)
    prints = re.findall(r"^#print axioms\s+(\w+)\s*$", text, re.M)
    assert len(declarations) == proved + admitted, (source, len(declarations))
    assert Counter(declarations) == Counter(prints), source
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    no_axiom_records = re.findall(r"'([^']+)' does not depend on any axioms", log)
    record_map = {name: set(re.findall(r"\w+(?:\.\w+)*", axioms)) for name, axioms in records}
    record_map.update({name: set() for name in no_axiom_records})
    assert len(record_map) == len(declarations), (log_name, len(record_map))
    assert set(record_map) == {namespace + "." + name for name in declarations}, source
    sorry_count = sum("sorryAx" in axioms for axioms in record_map.values())
    assert sorry_count == admitted, (source, sorry_count)
    for name, axioms in record_map.items():
        assert axioms <= {"propext", "Classical.choice", "Quot.sound", "sorryAx"}, (name, axioms)
    assert len(re.findall(r"warning: declaration uses `sorry`", log)) == admitted, log_name
    all_records.update(record_map)
    proved_total += proved
    admitted_total += admitted
    print(f"{source}: {proved} sorryAx-free proofs, {admitted} intentional admissions; all theorem axioms audited")

counts = Counter(c["status"] for p in manifest["papers"] for c in p["claims"])
assert counts == Counter({"formalized_sorry": 22, "blocked": 6, "duplicate": 3}), counts
for paper in manifest["papers"]:
    for claim in paper["claims"]:
        if claim["status"] == "formalized_sorry":
            assert "sorryAx" in all_records[claim["lean_declaration"]], claim["id"]
assert (proved_total, admitted_total) == (46, 22)
assert len({c["id"] for p in manifest["papers"] for c in p["claims"]}) == 31
assert Counter(c["status"] for c in manifest["papers"][1]["claims"]) == Counter(
    {"formalized_sorry": 17, "blocked": 6, "duplicate": 3})
# The writer delta is a supplementary handoff, not a second authoritative manifest.
delta = json.loads((HERE / "GraphLedgerAdditions.json").read_text())
assert delta["papers"] == manifest["papers"][1:]
formalizes = {tuple(e["nodes"]) for e in manifest["edges"] if e["relation"] == "formalizes"}
for paper in manifest["papers"]:
    for claim in paper["claims"]:
        if claim["status"] == "formalized_sorry":
            assert (claim["id"], claim["lean_declaration"]) in formalizes, claim["id"]
            assert (HERE.parents[3] / claim["lean_file"]).is_file(), claim["id"]
        elif claim["id"] == "booker-irvine2016:G12q":
            assert claim["lean_file"] is None and claim["lean_declaration"] is None

reviewed_hashes = {
    "GraphClaims.lean": "baec93dc5d5bf9154f8db40bbcd3fa7e918c598fb3e453a320b5ebbf8d283975",
    "GraphCompile.log": "38092beedc9dc6193d9543b414384a50a258c54faea222c5e5b347063bd796cb",
}
for name, digest in reviewed_hashes.items():
    assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, name
for report in ("GraphSemanticReview.md", "Round2Outcome.md"):
    assert (HERE / report).is_file(), report
    for digest in reviewed_hashes.values():
        assert digest in (HERE / report).read_text(), (report, digest)
assert not list(HERE.rglob("*.olean")), "generated .olean must be removed after Lean checks"

for script in HERE.glob("*.py"):
    ast.parse(script.read_text(), filename=str(script))
print(f"Cumulative: {proved_total} proved support declarations, {admitted_total} admitted source declarations")
print(f"Ledger: {dict(sorted(counts.items()))}; retained round1 hashes/prefixes, reviewed digests, links, Python syntax and cleanup PASS")
