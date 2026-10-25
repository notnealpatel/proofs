#!/usr/bin/env python3
"""Compile the exact real GGR1984 module and audit all its named theorems.

Run from the repository root. No manifest/inventory or existing Lean module is
modified. A temporary MonomialGraphs.olean is built solely for the direct import.
The temporary audit driver is the exact new source followed by #print commands.
All named definitions/instances are additionally checked for hidden admissions.
"""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / 'GGR1984.lean'
text = SOURCE.read_text()
expected_sorry = {
    'ideal_generation_conjecture', 'cohen_macaulay_type_conjecture',
    'threshold_generator_count', 'threshold_cohen_macaulay_type',
}
names = re.findall(r'^(?:@\[[^\n]*\] )?theorem (\w+)', text, re.M)
objects = re.findall(r'^(?:noncomputable )?(?:def|abbrev|instance) (\w+)', text, re.M)
assert len(names) == len(set(names))
assert text.count('  sorry\n') == 4
assert not re.search(r'^axiom\b|\badmit\b|native_decide|implemented_by', text, re.M)
env = os.environ.copy()
# Resolve Lake's package environment once, then prepend temporary imports AFTER
# that resolution. `lake env lean` would prepend the workspace build directory
# again and can shadow the temporary canonical Sorry module with a missing olean.
env['LEAN_PATH'] = subprocess.check_output(
    ['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()
lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=ROOT, text=True).strip()
command = [lean, '-DautoImplicit=false']
with tempfile.TemporaryDirectory(prefix='ggr1984-axioms-') as tmp:
    env['LEAN_PATH'] = tmp + ':' + env['LEAN_PATH']
    dependency = Path(tmp) / 'Sorry/Mining/Graphs/MonomialGraphs.olean'
    dependency.parent.mkdir(parents=True)
    subprocess.run(command + ['-o', str(dependency), str(HERE / 'MonomialGraphs.lean')],
                   cwd=ROOT, env=env, check=True)
    subprocess.run(command + [str(SOURCE)], cwd=ROOT, env=env, check=True)
    driver = Path(tmp) / 'Audit.lean'
    audited = names + objects
    driver.write_text(text + '\n' + '\n'.join(
        f'#print axioms GGR1984.{name}' for name in audited) + '\n' + '\n'.join(
        f'#check @GGR1984.{name}' for name in names) + '\n')
    proc = subprocess.run(command + [str(driver)], cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end='')
    proc.check_returncode()
    audits = re.findall(
        r"'GGR1984\.(\w+)' (?:depends on axioms:|does not depend on any axioms)(.*?)"
        r"(?=\n'GGR1984\.|\n@?GGR1984\.|\Z)", proc.stdout, re.S)
    assert len(audits) == len(audited), (len(audits), len(audited))
    actual_sorry = {name for name, deps in audits if 'sorryAx' in deps}
    assert actual_sorry == expected_sorry, actual_sorry
    allowed = {'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}
    for name, deps in audits:
        if '[' in deps:
            tokens = set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', deps.split('[', 1)[1]))
            assert tokens <= allowed, (name, tokens - allowed)
    print(f'AUDIT PASS: {len(names)} theorems ({len(names)-4} proved support, '
          f'4 chart-specialization admissions; 0 completed new source claims); {len(objects)} named objects also audited. '
          'Only the four chart-specialized assertions depend on sorryAx; '
          'no axioms beyond ordinary Lean foundations elsewhere.')
