#!/usr/bin/env python3
"""Round-2 preservation/admission audit; ledger.py remains the schema authority.

Run after successful Lean checks, passing their complete logs:
  python Proofs/Sorry/Mining/Enumerative/Round2Validate.py \
    --lean-log /tmp/enumerative-round2-old-lean.log \
    --lean-log /tmp/enumerative-round2-new-lean.log
Optional --source checks the retrieved Dong-Ji primary bytes. This script does
not compile Lean, certify experiments, or replace independent source review.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
from collections import Counter

ROOT = Path(__file__).resolve().parent
OLD_HASHES = {
    'Experiments.md': '95d8c83c63e7a94e1936721319438deed2f518ba1a9cf48ae9d744b9496c8da9',
    'Experiments.py': '1f362c993d00db8a464926b47de14420dc7a5b614108e6fab53dd2d58c0a6677',
    'LeanChecks.md': 'a428f4f7b0cfe15cb2b46c7a57a80542bf2103d1fb37cdac0b75957689b9848c',
    'PaperInventory.md': '936ea33c7898f8854f83e8530adfcf5e908de7c067651ba84175fe1fdfe77357',
    'PartitionClaims.lean': '6fc4c5dd26a5adad4cdca65fbcfa225b0100de8cd9a8bfba6a5d2ca4c89ff48f',
    'Research.md': '52f7f089f4353b37772bea8fd5fb8b8666d50b708a7cd62fcb9597f5b43170c9',
    'Review.md': 'b16fc5ca14a3f57bdecca09a4fec07fbc45b71ba5a8ab525f1bbde460034b84b',
}
OLD_PAPER_HASH = '0f10aba2d3217fd38c09db8ce9b2cac84d6c626959259b781995aa5770e55031'
NEW_LEAN_HASH = '78620c53f8656978c06a652e555b2b0792d9c22abc3a33b73825ff801ebc16c1'
SOURCE_HASH = 'd235195335f1ba8d7677d8a2e5415c354f1cbf70eb6768433ba9d085d7b31a64'
EXPECTED_ADMISSIONS = {
    'Mining.Enumerative.PartitionClaims.powerPartition_minimalCutoffs',
    'Mining.Enumerative.PartitionClaims.square_table_conjecture',
    'Mining.Enumerative.DongJiClaims.q_quarticA_pos',
    'Mining.Enumerative.DongJiClaims.q_quarticB_pos',
    'Mining.Enumerative.DongJiClaims.q_quarticI_pos',
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-log', type=Path, action='append', required=True)
    parser.add_argument('--source', type=Path)
    args = parser.parse_args()
    for name, expected in OLD_HASHES.items():
        assert digest((ROOT / name).read_bytes()) == expected, f'old artifact changed: {name}'
    assert digest((ROOT / 'DongJiClaims.lean').read_bytes()) == NEW_LEAN_HASH
    manifest = json.loads((ROOT / 'manifest.json').read_text())
    assert manifest['round'] == 2 and manifest['team'] == 'enumerative'
    assert len(manifest['papers']) == 2
    old_papers = json.dumps(manifest['papers'][:1], sort_keys=True, separators=(',', ':')).encode()
    assert digest(old_papers) == OLD_PAPER_HASH, 'old paper/claims changed'
    new = manifest['papers'][1]
    assert new['id'] == 'arXiv:2303.05243v1' and new['inventory_complete'] is True
    assert len(new['claims']) == 10
    claims = [c for p in manifest['papers'] for c in p['claims']]
    assert len(claims) == 23
    assert Counter(c['status'] for c in claims) == {
        'formalized_sorry': 5, 'refuted': 1, 'blocked': 17}
    assert {c['lean_declaration'] for c in new['claims'] if c['status'] == 'formalized_sorry'} == {
        'Mining.Enumerative.DongJiClaims.q_quarticA_pos',
        'Mining.Enumerative.DongJiClaims.q_quarticB_pos',
        'Mining.Enumerative.DongJiClaims.q_quarticI_pos'}
    expected_theorems = set()
    total_sorries = 0
    for name, namespace in [('PartitionClaims.lean', 'Mining.Enumerative.PartitionClaims'),
                            ('DongJiClaims.lean', 'Mining.Enumerative.DongJiClaims')]:
        code = (ROOT / name).read_text()
        expected_theorems.update(namespace + '.' + n for n in
                                 re.findall(r'(?m)^theorem (\w+)', code))
        total_sorries += len(re.findall(r'(?m)^  sorry$', code))
    assert len(expected_theorems) == 26 and total_sorries == 5
    logs = '\n'.join(p.read_text() for p in args.lean_log)
    assert not re.search(r'(?m)^.*:\d+:\d+: error:', logs), 'compiler error in log'
    audit = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", logs))
    assert set(audit) == expected_theorems, 'missing or extra theorem axiom reports'
    admitted = {name for name, axioms in audit.items() if 'sorryAx' in axioms}
    assert admitted == EXPECTED_ADMISSIONS
    for name, axioms in audit.items():
        assert set(re.findall(r'\w+(?:\.\w+)*', axioms)) <= {
            'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}, name
    assert 'sorryAx' not in audit['Mining.Enumerative.PartitionClaims.not_maryTableClaim']
    if args.source:
        source = args.source.read_bytes()
        assert len(source) == 72493 and len(source.splitlines()) == 1294
        assert digest(source) == SOURCE_HASH
        print('PASS: selected primary hash, size and line count.')
    print('PASS: all seven old artifacts byte-identical; old paper and all 13 claim records unchanged.')
    print('PASS: cumulative round2: two papers, 23 records (5 admitted, 1 refuted, 17 blocked).')
    print('PASS: all 26 theorem axiom reports: exactly5 admitted; 21 independent of sorryAx.')
    print('Schema authority is the separate actual Programs/ConjectureMining/ledger.py check.')


if __name__ == '__main__':
    main()
