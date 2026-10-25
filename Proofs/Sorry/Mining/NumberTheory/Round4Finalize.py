#!/usr/bin/env python3
"""Run ROUND4's administrative gates; no discovery, build or graph mutation."""
from pathlib import Path
import hashlib
import json
import shlex
import subprocess
import sys
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
print('ROUND4 finalization started', datetime.now(timezone.utc).isoformat(), flush=True)
print('No mathematical source changed; prior normal Lake/direct compiler/axiom evidence is reused.', flush=True)
stages = [
    ('scope/history', [sys.executable, '-B', str(HERE / 'Round4ScopeAudit.py')],
     'Round4ScopeAudit.log', None),
    ('canonical ledger validation', [sys.executable, '-B', 'Programs/ConjectureMining/ledger.py',
     '--repo', str(ROOT), 'validate', '--json'],
     'Round4LedgerValidate.json', 'Round4LedgerValidate.stderr.log'),
    ('canonical ledger merge', [sys.executable, '-B', 'Programs/ConjectureMining/ledger.py',
     '--repo', str(ROOT), 'merge', '--output', str(HERE / 'Round4LedgerMerge.json')],
     'Round4LedgerMerge.log', None),
    ('integrated receipt/axiom/hash consistency', [sys.executable, '-B', str(HERE / 'Round4Validate.py')],
     'Round4Validate.log', None),
]
for label, command, output, errors in stages:
    print('\nSTAGE', label, '\nCOMMAND', shlex.join(command), flush=True)
    with (HERE / output).open('w') as stdout:
        if errors:
            with (HERE / errors).open('w') as stderr:
                result = subprocess.run(command, cwd=ROOT, stdout=stdout, stderr=stderr)
        else:
            result = subprocess.run(command, cwd=ROOT, stdout=stdout, stderr=subprocess.STDOUT)
    print('EXIT', result.returncode, 'OUTPUT', output, flush=True)
    print((HERE / output).read_text(), flush=True)
    if errors:
        print('STDERR', (HERE / errors).read_text(), flush=True)
    if result.returncode:
        print('ROUND4 FINALIZATION FAILED; preserve this log and failed stage output before retry.', flush=True)
        sys.exit(result.returncode)

manifest = json.loads((HERE / 'manifest.json').read_text())
receipt = json.loads((HERE / 'Round4Receipt.json').read_text())
print('FINAL ARRAY SIZES', json.dumps(receipt['array_sizes'], sort_keys=True), flush=True)
print('FINAL INVENTORY', receipt['claim_count'], json.dumps(receipt['claim_statuses'], sort_keys=True), flush=True)
print('FINAL THEOREMS', receipt['totals'][0], 'sorryAx-free supports;', receipt['totals'][1], 'intentional admissions', flush=True)
excluded = {'Round4Finalization.log', 'Round4FinalHashes.json'}
hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
          for p in sorted(HERE.iterdir()) if p.is_file() and p.name not in excluded}
(HERE / 'Round4FinalHashes.json').write_text(json.dumps(hashes, indent=2, sort_keys=True) + '\n')
for name in ['manifest.json', 'Round4Receipt.json', 'Round4Validate.py', 'Round4Finalize.py',
             'SylvesterSupport.lean', 'WooleyClaims.lean', 'Round4FinalHashes.json']:
    print('FINAL SHA256', name, hashlib.sha256((HERE / name).read_bytes()).hexdigest(), flush=True)
print('ROUND4 CLOSED: all administrative gates PASS; source/proof limitations remain as documented.', flush=True)
print('Completed', datetime.now(timezone.utc).isoformat(), flush=True)
