#!/usr/bin/env python3
"""Coverage-only supplement; retain ROUND5 validator/evidence as frozen snapshots.
This consumes actual compiler and ledger outputs, not a substitute for them.
"""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import html
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
TARGET = 'A211480-Barker-recurrence'
NAME = 'Mining.Enumerative.A211480.barker_recurrence'
MAIN = 'Mining.Enumerative.A211480.partition_conjecture'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--merged', type=Path, required=True)
    p.add_argument('--ledger-log', type=Path, default=ROOT / 'Round6LedgerValidate.json',
                   help='Actual ledger validation JSON, optionally from parent integration')
    a = p.parse_args()
    b = json.loads((ROOT / 'Round6Baseline.json').read_text())
    for name, digest in b['files'].items():
        assert sha((ROOT / name).read_bytes()) == digest, name
    m = json.loads((ROOT / 'manifest.json').read_text())
    old = b['manifest']
    assert old['round'] == 5 and m['round'] == 6
    normalized = deepcopy(m)
    normalized['round'] = 5
    before = next(c for paper in old['papers'] for c in paper['claims'] if c['id'] == TARGET)
    after = next(c for paper in normalized['papers'] for c in paper['claims'] if c['id'] == TARGET)
    assert before['status'] == 'blocked' and after['status'] == 'formalized_sorry'
    assert after['lean_declaration'] == NAME
    assert after['lean_file'] == 'Proofs/Sorry/Mining/Enumerative/A211480Recurrence.lean'
    assert after['notes'].startswith(before['notes'] + ' [ROUND6 COVERAGE FIX')
    assert {k:v for k,v in after.items() if k not in ('status','lean_file','lean_declaration','notes')} == {
        k:v for k,v in before.items() if k not in ('status','lean_file','lean_declaration','notes')}
    after.update(before)
    assert len(normalized['edges']) == len(old['edges']) + 1
    edge = normalized['edges'].pop()
    assert edge['relation'] == 'formalizes' and edge['nodes'] == [TARGET, NAME]
    assert len(normalized['checks']) == len(old['checks']) + 1
    normalized['checks'].pop()
    for f, prior in zip(normalized['frontier'], old['frontier'], strict=True):
        if f['id'] == 'R6-A211480-source-recurrence':
            assert f['next_action'].startswith(prior['next_action'] + ' [ROUND6 COVERAGE FIX')
            f['next_action'] = prior['next_action']
    assert normalized == old, 'unexpected manifest changes'
    claims = [c for paper in m['papers'] for c in paper['claims']]
    counts = Counter(c['status'] for c in claims)
    assert len(claims) == 55 and counts == {
        'formalized_sorry':23, 'blocked':15, 'duplicate':14, 'refuted':3}
    literal = 'a(n) = 2*a(n-1) - a(n-2) + a(n-3) - 2*a(n-4) + a(n-5) for n>=5.'
    assert literal in html.unescape((ROOT / 'A211480Canonical.html').read_text())
    reports = []
    for name in ('Round6PriorAxiomAudit.log', 'Round6AxiomAudit.log'):
        log = (ROOT / name).read_text()
        assert 'error:' not in log and 'warning:' not in log
        reports += re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
        reports += [(n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
    audit = dict(reports)
    assert len(audit) == len(reports) == 37
    declarations, theorems, direct = set(), set(), set()
    for path in sorted(ROOT.glob('A211480*.lean')):
        code = path.read_text()
        assert 'set_option autoImplicit false' in code
        assert not re.search(r'(?m)^\s*(?:axiom|opaque)\s|\b(?:admit|native_decide)\b', code)
        namespaces = re.findall(r'(?m)^namespace ([\w.]+)$', code)
        assert len(namespaces) == 1
        ds = list(re.finditer(r'(?m)^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(def|lemma|theorem)\s+(\w+)', code))
        for i, d in enumerate(ds):
            full = namespaces[0] + '.' + d[2]
            declarations.add(full)
            if d[1] != 'def':
                theorems.add(full)
                end = ds[i+1].start() if i+1 < len(ds) else len(code)
                if re.search(r'(?m)^\s+sorry\s*$', code[d.end():end]):
                    direct.add(full)
    assert declarations == audit.keys()
    assert len(theorems) == 28 and len(declarations - theorems) == 9
    assert direct == {MAIN, NAME}
    assert {n for n, axioms in audit.items() if 'sorryAx' in axioms} == direct
    for axioms in audit.values():
        assert set(re.findall(r'\w+(?:\.\w+)*', axioms)) <= {
            'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}
    check = (ROOT / 'Round6RecurrenceCheck.log').read_text()
    assert check.count('warning: declaration uses `sorry`') == check.count('warning:') == 1
    assert 'error:' not in check
    build = (ROOT / 'Round6Build.log').read_text()
    assert 'Build completed successfully' in build and 'error:' not in build
    reviewed = (ROOT / 'Round6IndependentReview.md').read_text()
    assert 'PASS: no actionable semantic defects' in reviewed
    for file in ('A211480Recurrence.lean', 'Round6Checks.lean', 'manifest.json'):
        assert sha((ROOT / file).read_bytes()) in reviewed, file
    ledger = json.loads(a.ledger_log.read_text())
    assert not [d for d in ledger['diagnostics'] if d['severity'] in ('error','warning')]
    merged = json.loads(a.merged.read_text())
    retained = [occ['record'] for node in merged['hypergraph']['nodes'] if node['kind'] == 'claim'
                for occ in node['occurrences']
                if occ['manifest'] == 'Proofs/Sorry/Mining/Enumerative/manifest.json']
    canon = lambda v: json.dumps(v,sort_keys=True)
    assert Counter(map(canon,retained)) == Counter(map(canon,claims))
    assert not list(ROOT.glob('*.olean')) and not list(ROOT.glob('*.ilean'))
    assert not (ROOT / '__pycache__').exists()
    print('PASS frozen ROUND5 baseline:', len(b['files']), 'nonmanifest artifacts byte-identical')
    print('PASS exact narrow manifest delta; 55 claims; statuses:', dict(counts))
    print('PASS pinned literal recurrence; independent reviewed code/manifest hashes unchanged')
    print('PASS full 37-declaration audit: 28 theorems/lemmas, 26 admission-free, 2 direct admissions, 9 definitions')
    print('PASS canonical build, direct new-module check, actual ledger validate+merge retention')
    print('Coverage fix only; no new source claims, completed proofs, experiments, or mining round.')

if __name__ == '__main__':
    main()
