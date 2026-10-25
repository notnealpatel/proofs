#!/usr/bin/env python3
"""Compile the real module, then audit every named theorem via appended prints.

Run from the repository root. The generated audit copy lives under /tmp, avoids
an import-path dependency on a prebuilt .olean, and contains the exact module
bytes followed only by #print axioms commands. No Lean source is rewritten.
"""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
source = HERE / 'MonomialGraphs.lean'
text = source.read_text()
names = re.findall(r'^(?:@\[simp\] )?theorem (\w+)', text, re.M)
assert len(names) == len(set(names))
assert len(re.findall(r'^  sorry$', text, re.M)) == 5
subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false', str(source)], check=True)
with tempfile.TemporaryDirectory(prefix='graphs-axioms-') as tmp:
    driver = Path(tmp) / 'Audit.lean'
    driver.write_text(text + '\n' + '\n'.join(
        f'#print axioms MonomialGraphs.{name}' for name in names) + '\n')
    proc = subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false', str(driver)],
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end='')
    proc.check_returncode()
    expected_sorry = {'howroyd_conjecture', 'eventual_unique_on_multiples',
                      'eventual_periodicity', 'independent_domination_eq_domination',
                      'wagon_gamma_three'}
    # #print wraps long lists over multiple lines, so consume until the next
    # declaration rather than assuming one-line diagnostic formatting.
    audits = re.findall(r"'MonomialGraphs\.(\w+)' (?:depends on axioms:|does not depend on any axioms)(.*?)(?=\n'MonomialGraphs\.|\Z)", proc.stdout, re.S)
    assert len(audits) == len(names), (len(audits), len(names))
    actual_sorry = {name for name, deps in audits if 'sorryAx' in deps}
    assert actual_sorry == expected_sorry, actual_sorry
    print(f'AUDIT PASS: {len(names)} named theorems; exactly five source assertions depend on sorryAx; all {len(names)-5} support theorems do not.')
