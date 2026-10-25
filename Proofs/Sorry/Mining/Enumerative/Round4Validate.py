#!/usr/bin/env python3
"""ROUND4 integrated evidence/preservation supplement, not a compiler or schema validator.

Old validators remain round-specific snapshots. Run actual Lean/Sage/ledger first.
"""
from __future__ import annotations
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
BASELINE = {'files': {'Round3Review.md': '05553f4aad11effcdd4dfbe08194ce95de909bbdd5fd5f2ab7c6ee397c97dce7', 'DongJiExperiments.py': 'ea17d99f958ac2c40c68c71a838605e16124457a171121397f0028a4c3310d9f', 'Round2Validate.py': 'b4f1e20a8b251fa687ee18e82fbf041926e5d4345e3c72be1922ea0588e31d59', 'Research.md': '52f7f089f4353b37772bea8fd5fb8b8666d50b708a7cd62fcb9597f5b43170c9', 'LeanChecks.md': 'a428f4f7b0cfe15cb2b46c7a57a80542bf2103d1fb37cdac0b75957689b9848c', 'Round2Review.md': '92f8daeadfc7bce50524f38f77f0e5f3f0446402181d1ddbc7344078d69919a7', 'DongJiLeanChecks.md': '5db196c172ca77c92e6046aa9b049a8db30670c09f2ea5d933d636a937fae613', 'CraigPunLeanChecks.md': '22a9faa6f0c37c382000c1a465a131ea7e0cdfee9e141cdd1e311f1b6fde0e88', 'Round3Validate.py': '0ecfde21f9432a8a2cd28aeed6f65e1dea33a2121c8b4f88a3e6c11496b620b8', 'CraigPunInventory.md': 'b51fbf48671f77b195804881528e2d29d517795e292e9138a61ddb2296122831', 'DongJiClaims.lean': '78620c53f8656978c06a652e555b2b0792d9c22abc3a33b73825ff801ebc16c1', 'PaperInventory.md': '936ea33c7898f8854f83e8530adfcf5e908de7c067651ba84175fe1fdfe77357', 'Experiments.py': '1f362c993d00db8a464926b47de14420dc7a5b614108e6fab53dd2d58c0a6677', 'Round2Research.md': '789736d6314f8812389b61c0440eb626991f68362b019cceb714f9533053aaa4', 'Experiments.md': '95d8c83c63e7a94e1936721319438deed2f518ba1a9cf48ae9d744b9496c8da9', 'CraigPunClaims.lean': 'f9b01eb34baadf3e3302dc1d7f5e5dd4da8fd1977089ba27600f0896fc609b7c', 'Round3Research.md': '1506d2ecce0f01282d6ea4a9d737d7cd0728ad5defab72e8c06f9144a5157017', 'DongJiInventory.md': '5e5e1890754321b517467b65a58a21b3d0c8bf94ac6731b8a9fa0b93af879744', 'Round3Checks.lean': 'd1796460f47a012fffda27520ceb693c7aa88e15ef6b08fd3dea4e6b922c381d', 'CraigPunExperiments.py': '4f764bf3ea991fbf0ebe6b85d91952bb49647d5aece45813c6d9e9301edc6156', 'CraigPunExperiments.md': 'e7a1e33d03f8cdfceb75d8b400ccc71d3026020758e32fae2d95e47a41e27a33', 'PartitionClaims.lean': '6fc4c5dd26a5adad4cdca65fbcfa225b0100de8cd9a8bfba6a5d2ca4c89ff48f', 'Review.md': 'b16fc5ca14a3f57bdecca09a4fec07fbc45b71ba5a8ab525f1bbde460034b84b', 'DongJiExperiments.md': 'e849c20e3e7fcc5cf8b109ebe5731e4dadfa2bdad9517c6958248a06a26bedde'}, 'collections': {'seeds': (1, 'b6f988792990e6475b199fb3e0224b195f3ed7c05f621f11b706b3b7cc4f2bb1'), 'papers': (3, '09b8c52fc4988b844ca89a4b179d36aa3ac6744dce41decaa966c0cb8846589c'), 'edges': (48, 'e5be7fb636c939b179c776802c4c682741dc78b804a0daabc94e04bdf5e94566'), 'frontier': (19, '87c09f7d7da598af617722edb9d49cc0fef852c8dc008b9fadcce0c9d2cec716'), 'checks': (22, '9a9cd1277f3861b47cfac950722a1d4269b60784518771645aeef97a8ab89be5')}, 'frontier_action_lengths': {'F-cutoff-proof': 441, 'F-square-proof': 245, 'F-source-correction': 305, 'F-final-questions': 300, 'F-fractional-cutoffs': 264, 'F-multiset-cutoffs': 208, 'F-unselected-Dong-Ji': 451, 'F-citation-coverage': 494, 'F-informal-classification': 226, 'R3-DJ-quartic-tail-proofs': 388, 'R3-DJ-count-algorithm': 253, 'R3-DJ-kregular-unified': 924, 'R3-DJ-Chen-spt-original': 349, 'R2-selection-complete': 247, 'R4-CP-table-tails': 301, 'R4-CP-ordinary-cutoff-meaning': 384, 'R4-CP-later-kregular': 406, 'R4-CP-trends': 332, 'R4-OEIS-negative-attempt': 335}, 'notes_lengths': {'C1-square-table': 334, 'C2-power-minimal-cutoffs': 581, 'C3-literal-mary-table': 720, 'Q1-condition1-deficient': 629, 'Q2-condition2-abundant': 389, 'P1-least-cutoff-problem': 505, 'P2-general-mary-pattern': 434, 'P3-seventh-type-classification': 291, 'H1-ordinary-partition-logconcavity': 325, 'H2-colored-partition-logconcavity': 231, 'H3-plane-partition-logconcavity': 175, 'H4a-necessity-abundance': 283, 'H4b-necessity-deficiency': 222, 'DJ-C1A-q-quartic-A': 668, 'DJ-C1B-q-quartic-B': 668, 'DJ-C1I-q-quartic-I': 668, 'DJ-P1-unified-kregular-cutoffs': 363, 'DJ-H1-Chen-p-cubic': 1100, 'DJ-H2-ChenJiaWang-p-order-d': 1115, 'DJ-H3-CraigPun-cp1': 1187, 'DJ-H4-CraigPun-kregular-minima': 1189, 'DJ-H5a-Chen-p-invariants': 426, 'DJ-H5b-Chen-spt-invariants': 400, 'CP-H1': 374, 'CP-H2': 290, 'CP-H3': 313, 'CP-C1': 369, 'CP-T-d2-k2': 773, 'CP-T-d2-k3': 752, 'CP-T-d2-k4': 752, 'CP-T-d2-k5': 752, 'CP-T-d3-k2': 774, 'CP-T-d3-k3': 753, 'CP-T-d3-k4': 752, 'CP-T-d3-k5': 753, 'CP-T-d4-k2': 774, 'CP-T-d4-k3': 774, 'CP-T-d4-k4': 774, 'CP-T-d4-k5': 774, 'CP-P1': 457, 'CP-P2': 451, 'CP-P3': 347, 'CP-P4-grow-like': 272, 'CP-P5-analogies': 299, 'CP-BG-RH': 373}}

def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return digest(json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean-log', type=Path, action='append', required=True)
    p.add_argument('--semantic-log', type=Path, action='append', required=True)
    p.add_argument('--experiment-log', type=Path, required=True)
    p.add_argument('--ledger-log', type=Path, required=True)
    p.add_argument('--merged', type=Path, required=True)
    p.add_argument('--source', type=Path, required=True)
    p.add_argument('--lake-log', type=Path, required=True)
    a = p.parse_args()
    for name, expected in BASELINE['files'].items():
        assert digest((ROOT / name).read_bytes()) == expected, name
    m = json.loads((ROOT / 'manifest.json').read_text())
    assert m['round'] == 4 and m['team'] == 'enumerative'
    assert len(m['papers']) == 4 and m['papers'][3]['inventory_complete'] is True
    assert m['papers'][3]['id'] == '10.1007/s40993-025-00684-0'
    old = deepcopy(m)
    allowed_notes = {'H1-ordinary-partition-logconcavity', 'CP-T-d2-k2'}
    for paper in old['papers'][:3]:
        for c in paper['claims']:
            if c['id'] in allowed_notes:
                n = BASELINE['notes_lengths'][c['id']]
                assert c['notes'][n:].startswith(' [ROUND4 '), c['id']
                c['notes'] = c['notes'][:n]
            if c['id'] == 'H1-ordinary-partition-logconcavity':
                assert c['status'] == 'formalized_sorry'
                assert c['lean_declaration'].endswith('.ordinary_logConcave_tail')
                c.update(status='blocked', lean_file=None, lean_declaration=None)
    for f in old['frontier'][:19]:
        f['next_action'] = f['next_action'][:BASELINE['frontier_action_lengths'][f['id']]]
    for k, (n, expected) in BASELINE['collections'].items():
        assert canonical(old[k][:n]) == expected, k
    claims = [c for paper in m['papers'] for c in paper['claims']]
    assert len(claims) == 51
    assert Counter(c['status'] for c in claims) == {
        'formalized_sorry': 21, 'blocked': 15, 'duplicate': 14, 'refuted': 1}
    assert len({c['id'] for c in claims}) == len(claims), 'duplicate claim IDs'
    logs = '\n'.join(x.read_text() for x in a.lean_log)
    assert not re.search(r'\berror:', logs)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", logs)
    reports += [(n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", logs)]
    audit = dict(reports)
    assert len(audit) == len(reports), 'stale/duplicate axiom reports'
    theorem_names = set()
    explicit = set()
    for filename, ns in (
        ('PartitionClaims.lean', 'PartitionClaims'),
        ('DongJiClaims.lean', 'DongJiClaims'),
        ('CraigPunClaims.lean', 'CraigPunClaims'),
        ('HeimNeuhauserClaims.lean', 'HeimNeuhauserClaims'),
        ('Round4Bridge.lean', 'Round4Bridge'),
        ('Round4Checks.lean', 'Round4Checks')):
        code = (ROOT / filename).read_text()
        prefix = 'Mining.Enumerative.' + ns + '.'
        names = re.findall(r'(?m)^theorem (\w+)', code)
        theorem_names.update(prefix + n for n in names)
        for name, block in re.findall(r'(?ms)^theorem (\w+)(.*?)(?=^theorem |^#print axioms|\Z)', code):
            if re.search(r'(?m)^  sorry$', block):
                explicit.add(prefix + name)
        for name in re.findall(r'(?m)^#print axioms (\w+)', code):
            assert prefix + name in audit, (filename, name)
    assert theorem_names <= audit.keys(), 'missing transitive theorem audit'
    for name, axioms in audit.items():
        assert set(re.findall(r'\w+(?:\.\w+)*', axioms)) <= {
            'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}, name
    admitted = {n for n in theorem_names if 'sorryAx' in audit[n]}
    assert explicit <= admitted
    bridge = {n for n in theorem_names if '.Round4Bridge.' in n}
    assert len(theorem_names) == 69
    assert len(explicit) == 23 and len(admitted) == 35
    assert len(bridge) == 3 and not bridge & admitted, 'support bridge must be admission-free'
    assert logs.count('warning: declaration uses `sorry`') == len(explicit)
    assert logs.count('warning:') == len(explicit), 'unexpected warning'
    for path in a.semantic_log:
        text = path.read_text()
        assert 'error:' not in text and 'warning:' not in text, path
    exp = a.experiment_log.read_text()
    assert exp.rstrip().endswith('status=PASS') and 'FATAL:' not in exp
    assert 'ordinary_n25_signed_difference=-2936' in exp
    assert 'stability_counterexamples_k30..100_n26..1000=none' in exp
    assert 'table1_mismatches=none' in exp
    ledger = json.loads(a.ledger_log.read_text())
    assert not [d for d in ledger['diagnostics'] if d['severity'] in ('error', 'warning')]
    merged = json.loads(a.merged.read_text())
    local = 'Proofs/Sorry/Mining/Enumerative/manifest.json'
    retained = [occ['record'] for n in merged['hypergraph']['nodes'] if n['kind'] == 'claim'
                for occ in n['occurrences'] if occ['manifest'] == local]
    assert Counter(map(canonical, retained)) == Counter(map(canonical, claims))
    data = a.source.read_bytes()
    assert len(data) == 281673
    assert digest(data) == '1e6258038100488c57852a7950caff115b69b47f3222eb341e7078c51e9b5af8'
    lake = a.lake_log.read_text()
    assert 'Build completed successfully' in lake and 'error:' not in lake
    assert lake.count('warning:') == 21, 'unexpected canonical-build warning'
    for module in ('HeimNeuhauserClaims', 'Round4Bridge', 'HeimNeuhauserChecks', 'Round4Checks'):
        assert 'Built Sorry.Mining.Enumerative.' + module in lake, module
    assert not list(ROOT.glob('*.olean')), 'temporary compiler artifacts retained'
    assert not list(ROOT.glob('*.ilean')) and not list(ROOT.glob('__pycache__'))
    print('PASS normal Lake canonical module build: four new modules,21 expected sorry warnings only')
    print('PASS all24 accepted nonmanifest artifacts byte-identical, old round validators preserved')
    print('PASS old45 claim IDs/text/kinds/locations/history retained; only1 explicit recovery and1 status-note append')
    print('PASS accepted graph/check/frontier history retained with explicit explored-action suffixes')
    print('PASS source PDF exact hash/281673 bytes; four cumulative fully inventoried papers')
    print('PASS theorem axiom audit:', len(theorem_names), 'theorems;', len(theorem_names-admitted),
          'admission-free;', len(explicit), 'explicit admissions;', len(admitted-explicit), 'additional dependent')
    print('PASS source/support theorem separation: new source', len([n for n in theorem_names if '.HeimNeuhauserClaims.' in n]),
          '; bridge', len(bridge), 'independent')
    print('PASS actual compiler/semantic/finite experiment logs and actual ledger validate+merge consumed')
    print('PASS local source-claim statuses:', dict(Counter(c['status'] for c in claims)))
    print('This supplement establishes neither universal source conjectures nor semantic fidelity by itself.')


if __name__ == '__main__':
    main()
