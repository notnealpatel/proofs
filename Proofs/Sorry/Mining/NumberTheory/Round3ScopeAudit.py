#!/usr/bin/env python3
"""Read-only jj/base-to-workspace scope check; does not snapshot or mutate jj."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = '717ac364c4ec1877ea21c1cd3777f1f8dce4541e'
SCOPE = 'Proofs/Sorry/Mining/NumberTheory/'


def jj(*args):
    return subprocess.run(['jj', '--ignore-working-copy', *args], cwd=ROOT,
                          check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


base_paths = jj('file', 'list', '-r', BASE).decode().splitlines()
assert base_paths and len(set(base_paths)) == len(base_paths)


def compare(path):
    original = jj('file', 'show', '-r', BASE, '-T', '', path)
    current = ROOT / path
    return path, current.is_file() and current.read_bytes() == original


with ThreadPoolExecutor(max_workers=8) as pool:
    changed = sorted(path for path, same in pool.map(compare, base_paths) if not same)
assert changed == [SCOPE + 'manifest.json'], ('base-file changes', changed)
print('All', len(base_paths), 'accepted tracked files compared byte-for-byte to the actual workspace')
print('Only changed accepted file:', changed[0])

# @ may lag current filesystem edits: this complements, never replaces, the
# actual-byte comparison above and the subtree evidence-integrity validator.
summary = jj('diff', '--from', BASE, '--to', '@', '--summary').decode()
for line in summary.splitlines():
    assert line[2:].startswith(SCOPE), ('out-of-scope retained jj change', line)
print('Read-only jj snapshot summary: every retained addition/modification is within', SCOPE)
print('Snapshot summary is not a claim about ignored/untracked caches or scratch files')

baseline = json.loads((HERE / 'Round3Baseline.json').read_text())
assert set(baseline['artifact_sha256']) == {
    p[len(SCOPE):] for p in base_paths if p.startswith(SCOPE)}
for key, spec in baseline['manifest_prefixes'].items():
    accepted = json.loads(jj('file', 'show', '-r', BASE, '-T', '', SCOPE + 'manifest.json'))
    assert len(accepted[key]) == spec['length']
    digest = hashlib.sha256(json.dumps(accepted[key], sort_keys=True, ensure_ascii=False).encode()).hexdigest()
    assert digest == spec['sha256'], ('baseline-prefix-provenance', key)
for name, digest in baseline['artifact_sha256'].items():
    assert hashlib.sha256(jj('file', 'show', '-r', BASE, '-T', '', SCOPE + name)).hexdigest() == digest, name
print('Baseline artifact hashes and cumulative prefix hashes agree with immutable accepted base')
assert not list(HERE.rglob('*.olean'))
print('No generated .olean remains within owned subtree')
print('Round3 scope/history PASS; no graph operations or root build changes performed by this audit')
