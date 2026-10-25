#!/usr/bin/env python3
"""Round4 snapshot consistency gate, separate from Lean/source/proof verification.

Earlier validators intentionally remain untouched and snapshot-specific.
Round4Receipt.json pins reviewed code and final evidence expectations.
"""
import argparse
import ast
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--ledger-log', type=Path, default=HERE / 'Round4LedgerValidate.json',
                    help='current repository-wide ledger validation JSON (default: retained snapshot)')
parser.add_argument('--merged', type=Path, default=HERE / 'Round4LedgerMerge.json',
                    help='matching current repository-wide merged JSON (default: retained snapshot)')
args = parser.parse_args()
M = json.loads((HERE / 'manifest.json').read_text())
B = json.loads((HERE / 'Round4Baseline.json').read_text())
R = json.loads((HERE / 'Round4Receipt.json').read_text())
assert set(M) == {'round', 'team', 'seeds', 'papers', 'edges', 'frontier', 'checks'}
assert M['round'] == 4 and M['team'] == 'number-theory'
assert B['accepted_base'] == '16f3367578d54e0094526e478d6f6fdc22197f25'
for name, digest in B['artifact_sha256'].items():
    if name != 'manifest.json':
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, ('accepted-artifact', name)
for key, spec in B['manifest_prefixes'].items():
    prefix = M[key][:spec['length']]
    assert hashlib.sha256(json.dumps(prefix, sort_keys=True, ensure_ascii=False).encode()).hexdigest() == spec['sha256'], ('accepted-prefix', key)
D = json.loads((HERE / 'Round4SourceAdditions.json').read_text())
assert set(D) == set(M) and D['round'] == 4 and D['team'] == M['team']
for key, spec in B['manifest_prefixes'].items():
    assert M[key][spec['length']:spec['length'] + len(D[key])] == D[key], ('source-delta', key)
assert {key: len(M[key]) for key in B['manifest_prefixes']} == R['array_sizes']
assert len(M['papers']) == 4 and all(p['inventory_complete'] for p in M['papers'])
assert M['papers'][-1]['id'] == 'arXiv:1607.05267v1'
assert len(M['seeds']) == 2, 'No mathematically new OEIS seed this round'
all_records = {}
proved_total = admitted_total = 0
for module, expected in R['modules'].items():
    source = (HERE / (module + '.lean')).read_text()
    log = (HERE / ('Round4' + module + 'Compile.log')).read_text()
    assert 'set_option autoImplicit false' in source, module
    assert not re.search(r'\berror:', log), module
    names = re.findall(r'^(?:theorem|lemma)\s+(\w+)', source, re.M)
    prints = re.findall(r'^#print axioms\s+(\w+)\s*$', source, re.M)
    assert Counter(names) == Counter(prints), (module, 'declaration/print mismatch')
    assert len(set(names)) == len(names), module
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    record_map = {n: set(re.findall(r'\w+(?:\.\w+)*', axioms)) for n, axioms in records}
    record_map.update({n: set() for n in re.findall(r"'([^']+)' does not depend on any axioms", log)})
    assert Counter(n.rsplit('.', 1)[-1] for n in record_map) == Counter(names), module
    admitted = sum('sorryAx' in a for a in record_map.values())
    proved = len(names) - admitted
    assert [proved, admitted] == expected, (module, proved, admitted, expected)
    assert len(re.findall(r'warning: declaration uses `sorry`', log)) == admitted, module
    for name, axioms in record_map.items():
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}, (name, axioms)
    assert not (set(all_records) & set(record_map)), module
    all_records.update(record_map)
    proved_total += proved
    admitted_total += admitted
    print(module, ':', proved, 'sorryAx-free supports;', admitted, 'intentional admissions')
claims = [c for p in M['papers'] for c in p['claims']]
assert len({c['id'] for c in claims}) == len(claims)
assert dict(Counter(c['status'] for c in claims)) == R['claim_statuses']
assert len(claims) == R['claim_count']
formalizes = {tuple(e['nodes']) for e in M['edges'] if e['relation'] == 'formalizes'}
for c in claims:
    if c['status'] in {'formalized_sorry', 'proved'}:
        assert c['lean_declaration'] in all_records, c['id']
        assert ('sorryAx' in all_records[c['lean_declaration']]) == (c['status'] == 'formalized_sorry'), c['id']
        assert (c['id'], c['lean_declaration']) in formalizes, c['id']
        assert (ROOT / c['lean_file']).is_file(), c['id']
assert admitted_total == sum(c['status'] == 'formalized_sorry' for c in claims)
assert [proved_total, admitted_total] == R['totals']
for name in R['probes']:
    text = (HERE / name).read_text()
    assert 'error:' not in text and 'warning:' not in text, name
for name, digest in R['code_sha256'].items():
    assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, ('reviewed-code', name)
assert '4.33.0-rc1' in (HERE / 'Round4LeanVersion.log').read_text()
assert not list(HERE.rglob('*.olean')), 'remove temporary direct-compiler outputs'
for path in HERE.glob('*.py'):
    ast.parse(path.read_text(), filename=str(path))
ledger = json.loads(args.ledger_log.read_text())
assert ledger['diagnostics'] == [], ledger
merged = json.loads(args.merged.read_text())
manifest_paths = sorted('Proofs/Sorry/Mining/' + team + '/manifest.json'
                        for team in ['Enumerative', 'Graphs', 'NumberTheory'])
assert ledger['manifest_count'] == len(manifest_paths) == 3
assert merged['manifests'] == manifest_paths
assert merged['status_counts'] == ledger['status_counts']
merged_claims = [n for n in merged['hypergraph']['nodes'] if n['kind'] == 'claim']
local_merged = [o['record'] for n in merged_claims for o in n['occurrences']
                if o['manifest'] == 'Proofs/Sorry/Mining/NumberTheory/manifest.json']
assert sorted(local_merged, key=lambda c: c['id']) == sorted(claims, key=lambda c: c['id'])
actual_global_statuses = Counter(c['status'] for p in manifest_paths
    for paper in json.loads((ROOT / p).read_text())['papers'] for c in paper['claims'])
assert ledger['status_counts'] == {s: actual_global_statuses[s] for s in ledger['status_counts']}
print('Canonical repository-wide ledger: 3 manifests; empty diagnostics; merged NumberTheory claims exact')
assert 'Build completed successfully' in (HERE / 'Round4LakeBuild.log').read_text()
for name in R['human_evidence']:
    text = (HERE / name).read_text()
    assert 'PENDING' not in text, name
    print('Final evidence SHA256', name, hashlib.sha256((HERE / name).read_bytes()).hexdigest())
for name in ['manifest.json', 'Round4Receipt.json', 'Round4Validate.py', 'Round4ScopeAudit.py', 'Round4SourceAdditions.json']:
    print('Final evidence SHA256', name, hashlib.sha256((HERE / name).read_bytes()).hexdigest())
print('All accepted artifacts and cumulative array prefixes retained exactly')
print('Cumulative:', proved_total, 'sorryAx-free supports /', admitted_total, 'intentional admissions')
print('Inventory:', R['claim_count'], R['claim_statuses'])
print('Round4 evidence consistency PASS (not a substitute for source fidelity, elaboration, or universal proof)')
