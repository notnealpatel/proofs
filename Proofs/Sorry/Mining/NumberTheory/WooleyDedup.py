#!/usr/bin/env python3
"""Reproducible bounded lexical/semantic candidate screen; not equivalence decision."""
from pathlib import Path
import hashlib
import re

files = sorted(p for root in (Path('Proofs'), Path('Palomar'))
               for p in root.rglob('*')
               if p.is_file() and p.suffix in {'.lean', '.md', '.json', '.tex'}
               and not p.name.startswith(('Wooley', 'Round4Source')))
print('scope', len(files), 'files', sum(p.stat().st_size for p in files), 'bytes')
patterns = {
 'identifier': r'1607[.]05267|superpowered|Wooley',
 'same_base_tower': r'\b(\w+)\s*\^\s*\(\s*\1\s*\^\s*(?:\(\s*)?\1\b',
 'factorial_minFac': r'factorial.{0,100}minFac|minFac.{0,100}factorial',
 'factorial_power_minus_one': r'(factorial|!)[^\n]{0,100}\^[^\n]{0,100}-\s*1',
 'ordered_prime_generators': r'(generator|generat|Euclid|Pomerance|Mullin).{0,100}(prime|order)|k.th smallest prime',
 'reusable_primorial_objects': r'^\s*(noncomputable )?def (primorialFirst|lowerPrimeProduct|primeProd)\b',
}
for label, expression in patterns.items():
 regex = re.compile(expression, re.I)
 hits = [(p, i, line) for p in files for i, line in
         enumerate(p.read_text(errors='replace').splitlines(),1) if regex.search(line)]
 print('\nSCREEN',label,'hits',len(hits),'files',len({p for p,i,l in hits}))
 for p,i,line in hits:
  print(f'{p}:{i}:{line[:700]}')
print('\nDECISIVE FILE HASHES')
for name in ('Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean',
             'Proofs/Sorry/Mining/NumberTheory/MullinSecondSourceAudit.md',
             'Proofs/NumberComplexity/A137328Refutation.lean',
             'Proofs/NumberComplexity/A272766Refutation.lean',
             'Proofs/NumberComplexity/A263100Refutation.lean'):
 p=Path(name)
 print(name, hashlib.sha256(p.read_bytes()).hexdigest())
