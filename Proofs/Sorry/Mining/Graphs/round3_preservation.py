#!/usr/bin/env python3
"""Read-only round3 preservation/scope checks; emits evidence JSON to stdout."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

BASE = '38525c193b5a93778dde2b5f6411eeb44d1bdb8b'
PREFIX = 'Proofs/Sorry/Mining/Graphs/'
PRE_ACCOUNTING = '47f3bd93e0b33ec13fa66715a184b3cda8638b7d'
ROOT = Path(__file__).resolve().parents[4]

def jj(*args):
    return subprocess.check_output(['jj', '--ignore-working-copy', *args], cwd=ROOT)

def base_file(path):
    return jj('file', 'show', '-r', BASE, path)

paths = jj('file', 'list', '-r', BASE, PREFIX).decode().splitlines()
mutable = {PREFIX + n for n in ('README.md', 'Research.md', 'manifest.json')}
unchanged = []
for name in paths:
    if name not in mutable:
        assert (ROOT / name).read_bytes() == base_file(name), name
        unchanged.append(name)
old_readme = base_file(PREFIX + 'README.md')
readme = (ROOT / PREFIX / 'README.md').read_bytes()
assert old_readme in readme, 'accepted README not retained verbatim'
old_research = base_file(PREFIX + 'Research.md')
assert (ROOT / PREFIX / 'Research.md').read_bytes().startswith(old_research), 'accepted Research prefix changed'
old = json.loads(base_file(PREFIX + 'manifest.json'))
new = json.loads((ROOT / PREFIX / 'manifest.json').read_text())
for key in ('seeds', 'edges', 'checks'):
    assert new[key][:len(old[key])] == old[key], key
for i, paper in enumerate(old['papers']):
    current = new['papers'][i]
    for key, value in paper.items():
        if key != 'claims':
            assert current[key] == value, (i, key)
    for j, claim in enumerate(paper['claims']):
        for key, value in claim.items():
            if claim['id'] == 'BV-2013-HIST-IGC' and key == 'notes':
                assert current['claims'][j][key].startswith(value)
            else:
                assert current['claims'][j][key] == value, (i, j, key)
for i, item in enumerate(old['frontier']):
    for key, value in item.items():
        assert new['frontier'][i][key].startswith(value), (i, key)
counts = Counter(c['status'] for p in new['papers'] for c in p['claims'])
assert counts == {'formalized_sorry': 5, 'blocked': 17}, counts
new_claims = new['papers'][-1]['claims']
pre_accounting = json.loads(jj('file', 'show', '-r', PRE_ACCOUNTING, PREFIX + 'manifest.json'))
assert [c['statement'] for c in new_claims] == [c['statement'] for c in pre_accounting['papers'][-1]['claims']], 'GGR source statement fields changed'
assert len(new_claims) == 6 and all(c['status'] == 'blocked' for c in new_claims)
for claim in new_claims[:4]:
    assert claim['lean_file'] is None and claim['lean_declaration'] is None
    assert 'Partial artifact only:' in claim['notes']
assert not any(e['relation'] == 'formalizes' and 'GGR-1984-TORINO-42-2' in e['nodes'] for e in new['edges'])
summary = jj('diff', '--from', BASE, '--summary').decode().splitlines()
assert all(line[2:].startswith(PREFIX) for line in summary), summary
result = {
    'result': 'PASS', 'base': BASE,
    'accepted_files_byte_identical': unchanged,
    'accepted_readme_retained_verbatim': True,
    'accepted_research_retained_as_prefix': True,
    'accepted_seeds_claims_edges_checks_preserved': True,
    'accepted_frontier_text_retained_as_prefix': True,
    'allowed_prior_claim_note_append': 'BV-2013-HIST-IGC only',
    'graphs_source_status_counts': dict(counts),
    'round3_completed_original_source_formalizations': 0,
    'pre_accounting_snapshot': PRE_ACCOUNTING,
    'all_six_GGR_source_statement_fields_unchanged': True,
    'round3_blocked_original_claims': 6,
    'round3_partial_specialization_admissions_separately_audited': 4,
    'new_formalizes_edges_for_GGR': 0,
    'stored_working_copy_diff_summary_confined_to_graphs': summary,
    'scope_limitation': 'jj inspection uses --ignore-working-copy; fresh unsnapshotted writes are not discovered by that diff. All explicit writes in this round target Graphs; current contents of every accepted Graphs file are checked above.',
    'final_lean_sha256': hashlib.sha256((ROOT / PREFIX / 'GGR1984.lean').read_bytes()).hexdigest(),
}
print(json.dumps(result, indent=2))
