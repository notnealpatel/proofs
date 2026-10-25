#!/usr/bin/env python3
"""Round-3 evidence consistency checks; not a substitute for Lean/source review.

Round2Validate.py intentionally remains the accepted snapshot-specific validator.
This script checks the updated cumulative ledger and the *new* compile/axiom logs.
"""
import ast
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
manifest = json.loads((HERE / 'manifest.json').read_text())
baseline = json.loads((HERE / 'Round3Baseline.json').read_text())
assert manifest['round'] == 3 and manifest['team'] == 'number-theory'
assert set(manifest) == {'round', 'team', 'seeds', 'papers', 'edges', 'frontier', 'checks'}
assert baseline['accepted_base'] == '717ac364c4ec1877ea21c1cd3777f1f8dce4541e'
for name, digest in baseline['artifact_sha256'].items():
    if name != 'manifest.json':
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, name
for key, item in baseline['manifest_prefixes'].items():
    retained = manifest[key][:item['length']]
    digest = hashlib.sha256(json.dumps(retained, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
    assert digest == item['sha256'], ('accepted-prefix', key)
assert len(manifest['papers']) == 3
assert manifest['papers'][2]['id'] == 'arXiv:1107.3318v2'
assert all(p['inventory_complete'] is True for p in manifest['papers'])
claims = [c for p in manifest['papers'] for c in p['claims']]
assert len({c['id'] for c in claims}) == len(claims), 'duplicate claim IDs'

# Final integrated logs, not historical writer logs, audit every theorem transitively.
modules = {
    'EuclidMullin': (11, 5),
    'ChuaSupport': (22, 0),
    'GraphClaims': (13, 17),
    'GraphSupport': (15, 0),
    'MullinSecondClaims': (8, 4),
}
all_records = {}
proved_total = admitted_total = 0
for module, (expected_proved, expected_admitted) in modules.items():
    source = HERE / (module + '.lean')
    assert source.is_file(), source
    text = source.read_text()
    log = (HERE / ('Round3' + module + 'Compile.log')).read_text()
    assert 'set_option autoImplicit false' in text, module
    assert not re.search(r'\berror:', log), module
    declarations = re.findall(r'^theorem\s+(\w+)', text, re.M)
    prints = re.findall(r'^#print axioms\s+(\w+)\s*$', text, re.M)
    assert Counter(declarations) == Counter(prints), (module, 'theorem/print mismatch')
    assert len(set(declarations)) == len(declarations), module
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    record_map = {n: set(re.findall(r'\w+(?:\.\w+)*', a)) for n, a in records}
    record_map.update({n: set() for n in re.findall(r"'([^']+)' does not depend on any axioms", log)})
    assert Counter(n.rsplit('.', 1)[-1] for n in record_map) == Counter(declarations), module
    admitted = sum('sorryAx' in a for a in record_map.values())
    proved = len(declarations) - admitted
    assert len(re.findall(r'warning: declaration uses `sorry`', log)) == admitted, module
    if expected_proved is not None:
        assert proved == expected_proved, (module, proved)
    if expected_admitted is not None:
        assert admitted == expected_admitted, (module, admitted)
    for name, axioms in record_map.items():
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}, (name, axioms)
    assert not (set(all_records) & set(record_map)), module
    all_records.update(record_map)
    proved_total += proved
    admitted_total += admitted
    print(f'{module}: {proved} sorryAx-free supports; {admitted} intentional source admissions')

formalizes = {tuple(e['nodes']) for e in manifest['edges'] if e['relation'] == 'formalizes'}
for claim in claims:
    if claim['status'] == 'formalized_sorry':
        assert 'sorryAx' in all_records[claim['lean_declaration']], claim['id']
        assert (claim['id'], claim['lean_declaration']) in formalizes, claim['id']
        assert (REPO / claim['lean_file']).is_file(), claim['id']
    elif claim['status'] == 'proved':
        assert claim['lean_declaration'] in all_records, claim['id']
        assert 'sorryAx' not in all_records[claim['lean_declaration']], claim['id']
assert admitted_total == sum(c['status'] == 'formalized_sorry' for c in claims)
assert proved_total == 69 and admitted_total == 26 and len(all_records) == 95
assert len(claims) == 51
assert Counter(c['status'] for c in claims) == {
    'formalized_sorry': 26, 'duplicate': 5, 'blocked': 20}
new_claims = manifest['papers'][2]['claims']
assert len(new_claims) == 20
assert Counter(c['status'] for c in new_claims) == {
    'formalized_sorry': 4, 'duplicate': 2, 'blocked': 14}
delta = json.loads((HERE / 'Round3SourceAdditions.json').read_text())
assert set(delta) == set(manifest) and delta['round'] == 3
assert delta['team'] == manifest['team']
for key in baseline['manifest_prefixes']:
    start = baseline['manifest_prefixes'][key]['length']
    assert manifest[key][start:start + len(delta[key])] == delta[key], ('writer-delta', key)
assert len(manifest['seeds']) == 2, 'No semantically duplicate OEIS seed may be counted new'
for name in ['Chua', 'GraphSupport', 'MullinSecond']:
    log = (HERE / f'Round3{name}ProbeCompile.log').read_text()
    assert 'error:' not in log and 'warning:' not in log, ('final-probe', name)
assert '4.33.0-rc1' in (HERE / 'Round3LeanVersion.log').read_text()
for module, digest in {
    'GraphSupport.lean': 'd9d2fd7f5ca02171c0d356d0e98032ad343a20e9349497bd96f8679ddab637fa',
    'MullinSecondClaims.lean': 'eb911c7ede2c01d76c3f94dc9669a356a3a5041bfbb5bd1b91f0ba469412f9f7',
}.items():
    assert hashlib.sha256((HERE / module).read_bytes()).hexdigest() == digest, ('reviewed-code', module)
assert not list(HERE.rglob('*.olean')), 'remove generated Lean artifacts after checks'
for script in HERE.glob('*.py'):
    ast.parse(script.read_text(), filename=str(script))
for name in ['Round3SourceReview.md', 'Round3Outcome.md', 'Round3Discovery.md', 'Round3SeedAudit.md']:
    assert (HERE / name).is_file(), name
ledger = json.loads((HERE / 'Round3LedgerValidate.log').read_text())
assert ledger['diagnostics'] == [], ledger
assert {key: len(manifest[key]) for key in baseline['manifest_prefixes']} == {
    'seeds': 2, 'papers': 3, 'edges': 53, 'frontier': 22, 'checks': 30}
review = (HERE / 'Round3SourceReview.md').read_text()
audit = (HERE / 'Round3SeedAudit.md').read_text()
outcome = (HERE / 'Round3Outcome.md').read_text()
assert 'qualified semantic pass' in review.lower()
assert 'Parent reconciliation' in review
assert 'superseded' in audit and '31,892,524' in audit and '31,957,468' in audit
assert 'not independently reproduced' in audit
assert 'PENDING' not in outcome and 'drafting checkpoint' not in outcome
for name in ['manifest.json', 'Round3Outcome.md', 'Round3SourceReview.md',
             'Round3SeedAudit.md', 'Round3Discovery.md', 'Round3Validate.py',
             'Round3ScopeAudit.py', 'Round3SourceAdditions.json']:
    print('Final evidence SHA256', name, hashlib.sha256((HERE / name).read_bytes()).hexdigest())
print('Accepted artifacts and all cumulative array prefixes retained exactly')
print(f'Cumulative: {proved_total} sorryAx-free supports / {admitted_total} intentional source admissions')
print('Ledger inventory:', dict(sorted(Counter(c['status'] for c in claims).items())))
print('Round3 evidence consistency PASS (separate from elaboration, source fidelity and universal proof)')
