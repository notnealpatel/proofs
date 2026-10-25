#!/usr/bin/env python3
"""ROUND3 preservation, theorem/dependency and integrated-ledger audit.

Run after actual successful Lean, Sage and ledger commands; this script reads
complete logs but does not substitute for executing those commands or reviewing
source fidelity. Optional --source checks selected primary TeX bytes.
No external files or finalized children are modified.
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
OLD_FILES = {'DongJiExperiments.py': 'ea17d99f958ac2c40c68c71a838605e16124457a171121397f0028a4c3310d9f', 'Round2Validate.py': 'b4f1e20a8b251fa687ee18e82fbf041926e5d4345e3c72be1922ea0588e31d59', 'Research.md': '52f7f089f4353b37772bea8fd5fb8b8666d50b708a7cd62fcb9597f5b43170c9', 'LeanChecks.md': 'a428f4f7b0cfe15cb2b46c7a57a80542bf2103d1fb37cdac0b75957689b9848c', 'Round2Review.md': '92f8daeadfc7bce50524f38f77f0e5f3f0446402181d1ddbc7344078d69919a7', 'DongJiLeanChecks.md': '5db196c172ca77c92e6046aa9b049a8db30670c09f2ea5d933d636a937fae613', 'DongJiClaims.lean': '78620c53f8656978c06a652e555b2b0792d9c22abc3a33b73825ff801ebc16c1', 'PaperInventory.md': '936ea33c7898f8854f83e8530adfcf5e908de7c067651ba84175fe1fdfe77357', 'Experiments.py': '1f362c993d00db8a464926b47de14420dc7a5b614108e6fab53dd2d58c0a6677', 'Round2Research.md': '789736d6314f8812389b61c0440eb626991f68362b019cceb714f9533053aaa4', 'Experiments.md': '95d8c83c63e7a94e1936721319438deed2f518ba1a9cf48ae9d744b9496c8da9', 'DongJiInventory.md': '5e5e1890754321b517467b65a58a21b3d0c8bf94ac6731b8a9fa0b93af879744', 'PartitionClaims.lean': '6fc4c5dd26a5adad4cdca65fbcfa225b0100de8cd9a8bfba6a5d2ca4c89ff48f', 'Review.md': 'b16fc5ca14a3f57bdecca09a4fec07fbc45b71ba5a8ab525f1bbde460034b84b', 'DongJiExperiments.md': 'e849c20e3e7fcc5cf8b109ebe5731e4dadfa2bdad9517c6958248a06a26bedde'}
OLD_COLLECTIONS = {'seeds': (1, 'b6f988792990e6475b199fb3e0224b195f3ed7c05f621f11b706b3b7cc4f2bb1'), 'papers': (2, 'c4bd8e114951d27f59740d843c3e1591375abb97326e196604f526a34a9cde92'), 'edges': (13, 'f6ca756685e49d364b1b16aa85ed8fe22f5ec046de30086816ba3743e062b2f4'), 'frontier': (14, '4fc49f2d4094a356c3780e7f0027830f78707785bf82622a633098a7ea7f0d27'), 'checks': (12, '94dd6a892f11a8efcee68eff49402e89a62a4b346b0aa29b4f8d80bda0c1a427')}
OLD_FRONTIER_ACTION_LENGTHS = {'F-cutoff-proof': 441, 'F-square-proof': 245, 'F-source-correction': 305, 'F-final-questions': 300, 'F-fractional-cutoffs': 264, 'F-multiset-cutoffs': 208, 'F-unselected-Dong-Ji': 451, 'F-citation-coverage': 494, 'F-informal-classification': 226, 'R3-DJ-quartic-tail-proofs': 388, 'R3-DJ-count-algorithm': 253, 'R3-DJ-kregular-unified': 425, 'R3-DJ-Chen-spt-original': 349, 'R2-selection-complete': 247}
CP = 'Mining.Enumerative.CraigPunClaims.'
RECOVERED = {
    'DJ-H1-Chen-p-cubic': 'chen_cubic_historical',
    'DJ-H2-ChenJiaWang-p-order-d': 'recovered_dongJi_order_d',
    'DJ-H3-CraigPun-cp1': 'recovered_dongJi_cp1',
    'DJ-H4-CraigPun-kregular-minima': 'recovered_dongJi_all_minima',
}
CP_EXPLICIT = {
    'chen_cubic_historical', 'chenJiaWang_jensen_historical',
    'sloane_distinct_eventual_historical', 'kregular_jensen_eventual',
    'kregular_jensen_minimal_table', 'ordinary_jensen_eventual',
    'cutoff_stability_conjecture', 'cutoff_ratio_eventually_bounded_conjecture',
    'cutoff_ratio_possible_convergence_candidate', 'recovered_dongJi_cp1',
    'recovered_dongJi_logConcavity_minima', 'recovered_dongJi_cubic_minima',
}
CP_DEPENDENT = {
    'ordinaryCutoff_isLeast', 'regularCutoff_isLeast',
    'recovered_dongJi_order_d', 'recovered_dongJi_all_minima',
}
OLD_ADMITTED = {
    'Mining.Enumerative.PartitionClaims.powerPartition_minimalCutoffs',
    'Mining.Enumerative.PartitionClaims.square_table_conjecture',
    'Mining.Enumerative.DongJiClaims.q_quarticA_pos',
    'Mining.Enumerative.DongJiClaims.q_quarticB_pos',
    'Mining.Enumerative.DongJiClaims.q_quarticI_pos',
}
DEFINITIONS = {CP + n for n in (
    'kRegularPartitionsFintype', 'kRegularCount', 'p', 'jensen',
    'ordinaryCutoff', 'regularCutoff', 'cutoffRatio')}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value) -> str:
    return digest(json.dumps(value, sort_keys=True, separators=(',', ':'),
                             ensure_ascii=False).encode())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-log', type=Path, action='append', required=True)
    parser.add_argument('--semantic-log', type=Path, required=True)
    parser.add_argument('--experiment-log', type=Path, required=True)
    parser.add_argument('--ledger-log', type=Path, required=True)
    parser.add_argument('--merged', type=Path, required=True)
    parser.add_argument('--source', type=Path)
    args = parser.parse_args()
    for name, expected in OLD_FILES.items():
        assert digest((ROOT / name).read_bytes()) == expected, name
    manifest = json.loads((ROOT / 'manifest.json').read_text())
    assert manifest['round'] == 3 and manifest['team'] == 'enumerative'
    assert len(manifest['papers']) == 3
    old = deepcopy(manifest)
    for claim in old['papers'][1]['claims']:
        if claim['id'] in RECOVERED:
            assert claim['status'] == 'formalized_sorry'
            assert claim['lean_declaration'] == CP + RECOVERED[claim['id']]
            assert claim['lean_file'] == 'Proofs/Sorry/Mining/Enumerative/CraigPunClaims.lean'
            before, sep, after = claim['notes'].partition(' [ROUND3 RECOVERY:')
            assert sep and after, claim['id']
            claim.update(status='blocked', lean_file=None, lean_declaration=None, notes=before)
    for item in old['frontier'][:OLD_COLLECTIONS['frontier'][0]]:
        item['next_action'] = item['next_action'][:OLD_FRONTIER_ACTION_LENGTHS[item['id']]]
    for collection, (count, expected) in OLD_COLLECTIONS.items():
        assert canonical(old[collection][:count]) == expected, collection
    assert len(manifest['seeds']) == 1, 'no new eligible OEIS conjecture seed found'
    claims = [c for p in manifest['papers'] for c in p['claims']]
    assert len(claims) == 45
    assert Counter(c['status'] for c in claims) == {
        'formalized_sorry': 19, 'blocked': 16, 'duplicate': 9, 'refuted': 1}
    cp = manifest['papers'][2]
    assert cp['id'] == 'arXiv:1911.05264v4' and cp['inventory_complete'] is True
    cells = {c['id'] for c in cp['claims'] if c['id'].startswith('CP-T-')}
    assert cells == {f'CP-T-d{d}-k{k}' for d in (2, 3, 4) for k in (2, 3, 4, 5)}
    expected_theorems = set()
    explicit = set()
    for filename, namespace in (
            ('PartitionClaims.lean', 'Mining.Enumerative.PartitionClaims'),
            ('DongJiClaims.lean', 'Mining.Enumerative.DongJiClaims'),
            ('CraigPunClaims.lean', CP[:-1])):
        code = (ROOT / filename).read_text()
        expected_theorems.update(namespace + '.' + n for n in
                                 re.findall(r'(?m)^theorem (\w+)', code))
        for name, block in re.findall(r'(?ms)^theorem (\w+)(.*?)(?=^theorem |^-- Every theorem|\Z)', code):
            if re.search(r'(?m)^  sorry$', block):
                explicit.add(namespace + '.' + name)
    assert len(expected_theorems) == 52
    assert explicit == OLD_ADMITTED | {CP + n for n in CP_EXPLICIT}
    logs = '\n'.join(p.read_text() for p in args.lean_log)
    assert not re.search(r'\berror:', logs), 'compiler error in log'
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", logs)
    assert len(reports) == len(dict(reports)), 'duplicate/stale audit reports'
    audit = dict(reports)
    assert set(audit) == expected_theorems | DEFINITIONS, 'incomplete audit'
    admitted = {name for name in expected_theorems if 'sorryAx' in audit[name]}
    assert admitted == explicit | {CP + n for n in CP_DEPENDENT}
    for name, axioms in audit.items():
        assert set(re.findall(r'\w+(?:\.\w+)*', axioms)) <= {
            'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}, name
    for name in DEFINITIONS:
        assert ('sorryAx' in audit[name]) == (name in {
            CP + 'ordinaryCutoff', CP + 'regularCutoff', CP + 'cutoffRatio'})
    assert 'sorryAx' not in audit['Mining.Enumerative.PartitionClaims.not_maryTableClaim']
    assert logs.count('warning: declaration uses `sorry`') == 17
    assert len(re.findall(r'warning:', logs)) == 17, 'unexpected warning'
    semantic = args.semantic_log.read_text()
    assert 'error:' not in semantic and 'warning:' not in semantic
    assert 'recovered_dongJi_order_d' in semantic and 'Hyperbolic' in semantic
    code = (ROOT / 'Round3Checks.lean').read_text()
    assert len(re.findall(r'(?m)^example', code)) == 5
    assert not re.search(r'\bsorry\b', code), 'semantic examples must be independent'
    experiment = args.experiment_log.read_text()
    assert experiment.rstrip().endswith('status=PASS') and 'FATAL:' not in experiment
    rows = re.findall(r'(?m)^k=(\d) d=(\d).*preceding_profile=\(False,.*cutoff_profile=\(True,.*failures_at_or_above_cutoff=none', experiment)
    assert {(int(k), int(d)) for k, d in rows} == {(k, d) for k in (2, 3, 4, 5) for d in (2, 3, 4)}
    assert 'Jensen_signed_formula_equivalence_mismatches=none' in experiment
    ledger = json.loads(args.ledger_log.read_text())
    assert not [d for d in ledger['diagnostics'] if d['severity'] in ('error', 'warning')]
    merged = json.loads(args.merged.read_text())
    assert merged['schema_version'] == 1
    local = 'Proofs/Sorry/Mining/Enumerative/manifest.json'
    local_claims = [occ['record'] for node in merged['hypergraph']['nodes']
                    if node['kind'] == 'claim' for occ in node['occurrences']
                    if occ['manifest'] == local]
    assert Counter(canonical(c) for c in local_claims) == Counter(canonical(c) for c in claims)
    if args.source:
        data = args.source.read_bytes()
        assert len(data) == 50773 and data.count(b'\n') == 988 and len(data.splitlines()) == 989
        assert digest(data) == '917d2a8fcfc85ecdd7080a0b6837c718142eca3615cd537347f8f88815cab379'
        print('PASS selected full primary hash/50773bytes/988 LF separators/989 logical lines')
    print('PASS all15 accepted nonmanifest artifacts byte-identical')
    print('PASS all23 old IDs/statements/locations/kinds/history and old graph/check/frontier prefixes preserved; only4 explicit recovery transitions')
    print('PASS cumulative3 papers45 records:19 formalized_sorry,16 blocked,9 duplicate,1 refuted,0 proved')
    print('PASS all52 theorem axiom reports:31 independent;17 explicit admissions +4 dependent helpers;7 count/minimum definitions audited')
    print('PASS actual imported semantic checks and all12 finite experiment boundary profiles')
    print('PASS actual ledger validation without errors/warnings and merge preserves every local claim')
    print('No schema correctness or source fidelity is inferred from this supplementary script alone.')


if __name__ == '__main__':
    main()
