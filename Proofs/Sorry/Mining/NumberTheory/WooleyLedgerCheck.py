#!/usr/bin/env python3
"""Validate only this additions object via actual ledger validation functions.
Does not mutate the accepted manifest and does not claim integrated validation.
"""
import importlib.util
import json
from pathlib import Path
import sys

repo = Path.cwd()
p = repo / 'Proofs/Sorry/Mining/NumberTheory/Round4SourceAdditions.json'
spec = importlib.util.spec_from_file_location('wooley_ledger', repo / 'Programs/ConjectureMining/ledger.py')
ledger = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = ledger
spec.loader.exec_module(ledger)
diags = []
data = ledger._load_json(p, str(p.relative_to(repo)), diags)
# Expected team path in validator is the canonical manifest path; preserve actual
# input path separately. No canonical manifest is written or temporarily replaced.
m = ledger.Manifest(p, 'Proofs/Sorry/Mining/NumberTheory/manifest.json', data)
ledger.validate(repo, [m], diags)
ledger.duplicate_diagnostics([m], diags)
ledger.report([m], diags, True)
assert not any(d.severity == 'error' for d in diags)
assert ledger.status_counts([m]) == {'formalized_sorry':6, 'proved':0, 'refuted':0, 'blocked':0, 'duplicate':5}
assert len({c['id'] for c in data['papers'][0]['claims']}) == 11
assert data['papers'][0]['inventory_complete'] is True
print('local additions schema check passed; integrated accepted manifest not modified/validated here')
