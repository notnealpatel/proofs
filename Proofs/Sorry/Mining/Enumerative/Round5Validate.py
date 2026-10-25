#!/usr/bin/env python3
"""ROUND5 evidence and preservation supplement; old snapshot validators stay unchanged.

Consume actual logs AFTER final manifest edit. This is not the schema validator,
compiler, source reviewer, or mathematical proof.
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
BASELINE = {'files': {'Round4Validate.py': 'de2a6b9246beaac25cf5f34c12ce777fb92c525c24ffad2d06f8dd59c2cf20c8', 'Round3Review.md': '05553f4aad11effcdd4dfbe08194ce95de909bbdd5fd5f2ab7c6ee397c97dce7', 'Round4Checks.lean': '035c018c9095a5f3527bfa6be03f8fe7d9e0992425601148d3777b835e8a31b2', 'DongJiExperiments.py': 'ea17d99f958ac2c40c68c71a838605e16124457a171121397f0028a4c3310d9f', 'Round2Validate.py': 'b4f1e20a8b251fa687ee18e82fbf041926e5d4345e3c72be1922ea0588e31d59', 'Round4BridgeChecks.md': '548db8e44fd7693be2be4ba98b124fed5ec2ec37b304c142588cf4e2d469bb80', 'Research.md': '52f7f089f4353b37772bea8fd5fb8b8666d50b708a7cd62fcb9597f5b43170c9', 'LeanChecks.md': 'a428f4f7b0cfe15cb2b46c7a57a80542bf2103d1fb37cdac0b75957689b9848c', 'Round2Review.md': '92f8daeadfc7bce50524f38f77f0e5f3f0446402181d1ddbc7344078d69919a7', 'HeimNeuhauserClaims.lean': 'f72a8946ff2ba0d2b64efdf2fe28abd6981432e4b9fd759259e517cc2f6d7a5d', 'DongJiLeanChecks.md': '5db196c172ca77c92e6046aa9b049a8db30670c09f2ea5d933d636a937fae613', 'CraigPunLeanChecks.md': '22a9faa6f0c37c382000c1a465a131ea7e0cdfee9e141cdd1e311f1b6fde0e88', 'Round3Validate.py': '0ecfde21f9432a8a2cd28aeed6f65e1dea33a2121c8b4f88a3e6c11496b620b8', 'Round4Review.md': '542e16690ec945b5753ea478619ccc018b45fb51ffce2716c3ca929aa6f3249c', 'CraigPunInventory.md': 'b51fbf48671f77b195804881528e2d29d517795e292e9138a61ddb2296122831', 'DongJiClaims.lean': '78620c53f8656978c06a652e555b2b0792d9c22abc3a33b73825ff801ebc16c1', 'PaperInventory.md': '936ea33c7898f8854f83e8530adfcf5e908de7c067651ba84175fe1fdfe77357', 'Experiments.py': '1f362c993d00db8a464926b47de14420dc7a5b614108e6fab53dd2d58c0a6677', 'Round2Research.md': '789736d6314f8812389b61c0440eb626991f68362b019cceb714f9533053aaa4', 'Round4OEIS.md': '30c0ce1cf6cec5259102a8b14cb7ade6cb46df4c2c8b6321d57d87101c295b89', 'Round4Bridge.lean': '173b0b100db17ea13cd8c92aea1354398677c338385ab52fae39b6fc4ab4756a', 'Round4Experiments.py': '7c4a58e5d0fc41a8934741536b3ede41589aee8c304707c39e0b30b585de2645', 'Round4Research.md': 'e44ce226e9b01bf3d9eb2386fa0df4d28dc9968e1acc665d205c7c99999999d5', 'HeimNeuhauserChecks.lean': '4b68460f8386711577866a343e06ded25f953da51627b4cdb771afe536558837', 'Experiments.md': '95d8c83c63e7a94e1936721319438deed2f518ba1a9cf48ae9d744b9496c8da9', 'CraigPunClaims.lean': 'f9b01eb34baadf3e3302dc1d7f5e5dd4da8fd1977089ba27600f0896fc609b7c', 'Round3Research.md': '1506d2ecce0f01282d6ea4a9d737d7cd0728ad5defab72e8c06f9144a5157017', 'DongJiInventory.md': '5e5e1890754321b517467b65a58a21b3d0c8bf94ac6731b8a9fa0b93af879744', 'HeimNeuhauserSourceExperiments.py': 'db11db6922be1c758e8e5c386083a7d4a24cf70fa88456c4ef0257f51b0c7fe0', 'Round3Checks.lean': 'd1796460f47a012fffda27520ceb693c7aa88e15ef6b08fd3dea4e6b922c381d', 'CraigPunExperiments.py': '4f764bf3ea991fbf0ebe6b85d91952bb49647d5aece45813c6d9e9301edc6156', 'CraigPunExperiments.md': 'e7a1e33d03f8cdfceb75d8b400ccc71d3026020758e32fae2d95e47a41e27a33', 'PartitionClaims.lean': '6fc4c5dd26a5adad4cdca65fbcfa225b0100de8cd9a8bfba6a5d2ca4c89ff48f', 'HeimNeuhauserLeanChecks.md': '203c2c1bdcdd0ddbea751deb5b63bfe19d99f0881c239dcc894a05a1f06290a0', 'HeimNeuhauserInventory.md': '5950df31272438a48e5728fde1e280c1999200b3a64a82757527d40ea2d72cd7', 'Review.md': 'b16fc5ca14a3f57bdecca09a4fec07fbc45b71ba5a8ab525f1bbde460034b84b', 'DongJiExperiments.md': 'e849c20e3e7fcc5cf8b109ebe5731e4dadfa2bdad9517c6958248a06a26bedde'}, 'collections': {'seeds': [2, '21152f06310b29093e5e9d582f5a7fd90251e47be7479e937e046c60875f312d'], 'papers': [4, 'f83322b15cf7e2628eefc002301f2d29b4aeec96b6096906f0f90211d46c1f7c'], 'edges': [63, 'f6d33fc8c24648598f15390dac584abadabebcbb6d7e6b39cc507df55d927d1c'], 'frontier': [24, 'b8749338396417796d97dfa52215c979dfe42fc2f293e86616075acd946614f3'], 'checks': [29, '32a0b4015a367d0a3396bb94ea158c1553f779e5fd8e6efdf63c613a3408b0e3']}, 'frontier_last_next_action_length': 346}

def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return digest(json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean-log', type=Path, action='append', required=True)
    p.add_argument('--lake-log', type=Path, required=True)
    p.add_argument('--experiment-log', type=Path, required=True)
    p.add_argument('--ledger-log', type=Path, required=True)
    p.add_argument('--merged', type=Path, required=True)
    a = p.parse_args()
    for name, expected in BASELINE['files'].items():
        assert digest((ROOT / name).read_bytes()) == expected, name
    m = json.loads((ROOT / 'manifest.json').read_text())
    assert m['round'] == 5 and m['team'] == 'enumerative'
    old = deepcopy(m)
    n, expected = BASELINE['collections']['frontier']
    f = old['frontier'][n-1]
    end = BASELINE['frontier_last_next_action_length']
    assert f['id'] == 'R5-OEIS-A211480'
    assert f['next_action'][end:].startswith(' [ROUND5 ')
    f['next_action'] = f['next_action'][:end]
    for key, (n, expected) in BASELINE['collections'].items():
        assert canonical(old[key][:n]) == expected, key
    assert len(m['seeds']) == 2 and len(m['papers']) == 5
    source = m['papers'][4]
    assert source['id'] == 'OEIS:A211480:rev44'
    assert 'OEIS' in source['title'] and 'not a paper' in source['selection_reason']
    assert source['inventory_complete'] is True
    assert len(source['claims']) == 4
    claims = [c for paper in m['papers'] for c in paper['claims']]
    assert len(claims) == 55
    assert len((ROOT / 'A211480Canonical.html').read_bytes()) == 12675
    assert digest((ROOT / 'A211480Canonical.html').read_bytes()) == (
        '72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f')
    logs = '\n'.join(x.read_text() for x in a.lean_log)
    assert not re.search(r'\berror:', logs)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", logs)
    reports += [(n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", logs)]
    audit = dict(reports)
    assert len(audit) == len(reports), 'duplicate or stale audit reports'
    theorem_names = set()
    declaration_names = set()
    direct = set()
    for path in sorted(ROOT.glob('A211480*.lean')):
        code = path.read_text()
        namespaces = re.findall(r'(?m)^namespace ([\w.]+)$', code)
        assert len(namespaces) == 1, (path.name, namespaces)
        assert 'set_option autoImplicit false' in code, path.name
        assert not re.search(r'(?m)^\s*(?:axiom|opaque)\s|\b(?:admit|native_decide)\b', code), path.name
        prefix = namespaces[0] + '.'
        declarations = list(re.finditer(
            r'(?m)^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(def|lemma|theorem)\s+(\w+)', code))
        for i, match in enumerate(declarations):
            kind, name = match.groups()
            full = prefix + name
            declaration_names.add(full)
            if kind == 'def':
                continue
            theorem_names.add(full)
            end = declarations[i+1].start() if i+1 < len(declarations) else len(code)
            block = code[match.end():end]
            if re.search(r'(?m)^\s+sorry\s*$', block):
                direct.add(full)
    assert declaration_names == audit.keys(), ('audit coverage mismatch', declaration_names ^ audit.keys())
    assert len(declaration_names) == 36 and len(theorem_names) == 27
    for name, axioms in audit.items():
        assert set(re.findall(r'\w+(?:\.\w+)*', axioms)) <= {
            'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}, (name, axioms)
    admitted = {n for n in theorem_names if 'sorryAx' in audit[n]}
    main_name = 'Mining.Enumerative.A211480.partition_conjecture'
    assert main_name in theorem_names
    assert {n for n in declaration_names if 'sorryAx' in audit[n]} <= {main_name}, (
        'unexpected admitted declaration', {n for n in declaration_names if 'sorryAx' in audit[n]})
    assert direct <= admitted
    assert logs.count('warning: declaration uses `sorry`') == len(direct)
    assert logs.count('warning:') == len(direct), 'unexpected compiler warning'
    target = next(c for c in source['claims'] if c['id'] == 'A211480-Beck-three-parts')
    assert target['status'] == ('formalized_sorry' if main_name in admitted else 'proved')
    floor_refutation = 'Mining.Enumerative.A211480.literalPrintedFormula_false'
    assert floor_refutation in theorem_names and floor_refutation not in admitted
    lake = a.lake_log.read_text()
    assert 'Build completed successfully' in lake and 'error:' not in lake
    exp = a.experiment_log.read_text()
    assert re.findall(r'(?m)^status=(.*)$', exp) == ['PASS_WITH_LITERAL_SOURCE_COUNTEREXAMPLES']
    assert 'FATAL:' not in exp and 'exit_status=0' in exp
    for evidence in ('sage=10.9', 'n_range=0..100', 'source_term_mismatches=none',
                     'beck_partition_mismatches=none', 'recurrence_legal_test_range=5..100',
                     'recurrence_failures=none',
                     'printed_gf_vs_corrected_offset_first_mismatch=(1, 0, 3)',
                     'etienne_first_vs_corrected_a_first_mismatch=(1, 0, 3)',
                     'etienne_second_vs_corrected_a_first_mismatch=(1, 0, 3)'):
        assert evidence in exp, evidence

    ledger = json.loads(a.ledger_log.read_text())
    assert not [d for d in ledger['diagnostics'] if d['severity'] in ('error', 'warning')]
    merged = json.loads(a.merged.read_text())
    local = 'Proofs/Sorry/Mining/Enumerative/manifest.json'
    retained = [occ['record'] for n in merged['hypergraph']['nodes'] if n['kind'] == 'claim'
                for occ in n['occurrences'] if occ['manifest'] == local]
    assert Counter(map(canonical, retained)) == Counter(map(canonical, claims))
    assert not list(ROOT.glob('*.olean')) and not list(ROOT.glob('*.ilean'))
    assert not list(ROOT.glob('__pycache__'))
    print('PASS accepted37 nonmanifest artifacts byte-identical, snapshot validators unchanged')
    print('PASS accepted51 source claims and full seed/edge/check/frontier prefixes preserved')
    print('PASS source is full pinned OEIS entry, not an invented fifth paper; four new conjecture records')
    print('PASS all-natural exact-object target status:', target['status'])
    print('PASS complete public-declaration axiom audit:', len(declaration_names),
          'including', len(theorem_names), 'theorems/lemmas;', len(theorem_names-admitted),
          'admission-free proofs;', len(direct), 'direct admissions;', len(admitted-direct),
          'additional dependent proofs')
    print('PASS literal stale floor formula refuted independently of admissions')
    print('PASS actual Lean/normal Lake/experiment/ledger validate+merge outputs consumed')
    print('PASS local source-claim statuses:', dict(Counter(c['status'] for c in claims)))
    print('This supplement does not itself establish source fidelity or a universal unproved conjecture.')


if __name__ == '__main__':
    main()
