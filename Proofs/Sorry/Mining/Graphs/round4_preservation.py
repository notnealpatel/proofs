#!/usr/bin/env python3
"""Read-only round4 preservation, recovery-transition, and accounting checks.

The harness owns snapshots. jj inspection below uses --ignore-working-copy;
current bytes of all accepted Graphs files are checked directly against the
assigned base, but the stored diff cannot discover unsnapshotted other writes.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

BASE = '9136ec2c412520383e26745853f0e4c8fc1ba93b'
PREFIX = 'Proofs/Sorry/Mining/Graphs/'
ROOT = Path(__file__).resolve().parents[4]
RECOVERED = {
    'GGR84-HIST-THRESHOLD-GENERATORS': 'GGR1984.Projective.threshold_generator_count',
    'GGR84-HIST-THRESHOLD-TYPE': 'GGR1984.Projective.threshold_cohen_macaulay_type',
}

def jj(*args):
    return subprocess.check_output(['jj', '--ignore-working-copy', *args], cwd=ROOT)

def original(path):
    return jj('file', 'show', '-r', BASE, path)

paths = jj('file', 'list', '-r', BASE, PREFIX).decode().splitlines()
mutable = {PREFIX + n for n in ('README.md', 'Research.md', 'manifest.json',
                                  'GGR1984.lean', 'audit_round3_axioms.py')}
unchanged = []
for path in paths:
    if path not in mutable:
        assert (ROOT / path).read_bytes() == original(path), path
        unchanged.append(path)
# Parent-authorized integration fix: canonical Sorry library has srcDir=Proofs.
old_lean = original(PREFIX + 'GGR1984.lean')
assert (ROOT / PREFIX / 'GGR1984.lean').read_bytes() == old_lean.replace(
    b'import \xc2\xabProofs\xc2\xbb.Sorry.Mining.Graphs.MonomialGraphs',
    b'import Sorry.Mining.Graphs.MonomialGraphs', 1)
old_audit = original(PREFIX + 'audit_round3_axioms.py')
assert (ROOT / PREFIX / 'audit_round3_axioms.py').read_bytes() == old_audit.replace(
    b"env['LEAN_PATH'] = str(ROOT) + (':' + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')\ncommand = ['lake', 'env', 'lean', '-DautoImplicit=false']",
    b"# Resolve Lake's package environment once, then prepend temporary imports AFTER\n# that resolution. `lake env lean` would prepend the workspace build directory\n# again and can shadow the temporary canonical Sorry module with a missing olean.\nenv['LEAN_PATH'] = subprocess.check_output(\n    ['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()\nlean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=ROOT, text=True).strip()\ncommand = [lean, '-DautoImplicit=false']", 1).replace(
    b"Path(tmp) / 'Proofs/Sorry/Mining/Graphs/MonomialGraphs.olean'",
    b"Path(tmp) / 'Sorry/Mining/Graphs/MonomialGraphs.olean'", 1)
for name in ('README.md', 'Research.md'):
    assert (ROOT / PREFIX / name).read_bytes().startswith(original(PREFIX + name)), name
old = json.loads(original(PREFIX + 'manifest.json'))
new = json.loads((ROOT / PREFIX / 'manifest.json').read_text())
assert old['round'] == 3 and new['round'] == 4
assert old['team'] == new['team']
assert new['seeds'] == old['seeds'], 'no new seed this round'
for key in ('edges', 'checks'):
    assert new[key][:len(old[key])] == old[key], key
assert len(new['papers']) == len(old['papers']), 'no new paper this round'
transitions = []
for before, after in zip(old['papers'], new['papers']):
    assert before.keys() == after.keys()
    for key in before:
        if key != 'claims':
            assert before[key] == after[key], (before['id'], key)
    assert len(before['claims']) == len(after['claims'])
    for a, b in zip(before['claims'], after['claims']):
        for key in a:
            if a['id'] in RECOVERED and key in {'status', 'lean_file', 'lean_declaration', 'notes'}:
                continue
            assert a[key] == b[key], (a['id'], key)
        if a['id'] in RECOVERED:
            assert a['status'] == 'blocked' and b['status'] == 'formalized_sorry'
            assert b['lean_file'] == PREFIX + 'GGR1984Projective.lean'
            assert b['lean_declaration'] == RECOVERED[a['id']]
            assert b['notes'].startswith(a['notes'])
            assert 'ROUND4 RECOVERY' in b['notes'] and 'Round4Review.md' in b['notes']
            transitions.append({'id': a['id'], 'from': 'blocked', 'to': 'formalized_sorry',
                                'declaration': b['lean_declaration']})
for a, b in zip(old['frontier'], new['frontier']):
    for key, value in a.items():
        assert b[key].startswith(value), (a['id'], key)
counts = Counter(c['status'] for p in new['papers'] for c in p['claims'])
assert counts == {'formalized_sorry': 7, 'blocked': 15}, counts
assert len(transitions) == 2
new_edges = new['edges'][len(old['edges']):]
assert {e['nodes'][0] for e in new_edges if e['relation'] == 'formalizes'} == set(RECOVERED)
summary = jj('diff', '--from', BASE, '--summary').decode().splitlines()
assert all(line[2:].startswith(PREFIX) for line in summary), summary
print(json.dumps({
    'result': 'PASS', 'base': BASE,
    'accepted_files_byte_identical': unchanged,
    'accepted_readme_and_research_retained_as_prefix': True,
    'authorized_import_only_build_fix': {
        'GGR1984.lean': 'Proofs.Sorry import normalized to canonical Sorry.Mining.Graphs.MonomialGraphs; rest byte-identical',
        'audit_round3_axioms.py': 'canonical dependency path and resolve Lake environment before temporary imports; audit checks unchanged',
    },
    'accepted_source_statements_and_history_preserved': True,
    'no_new_papers_or_seeds': True,
    'recovery_transitions': transitions,
    'graphs_source_status_counts': dict(counts),
    'round4_completed_source_encodings': 2,
    'round4_proved_source_assertions': 0,
    'round3_chart_specialization_admissions_retained_separately': 4,
    'stored_diff_summary': summary,
    'scope_limitation': __doc__.strip(),
    'new_lean_sha256': hashlib.sha256((ROOT / PREFIX / 'GGR1984Projective.lean').read_bytes()).hexdigest(),
}, indent=2))
