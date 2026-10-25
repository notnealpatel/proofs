#!/usr/bin/env python3
"""Exact-file kernel/axiom audit of the Round4 projective thresholds.

Run from the repository root. Builds MonomialGraphs, GGR1984 and the exact new
module in a temporary canonical Sorry/Mining/Graphs import tree, using the actual
Lean binary with -DautoImplicit=false. No root configuration or existing source
is written. Normal `lake build` is a separate integration check (see Round4Lean).
Every lexical named theorem, definition, abbreviation and instance in the new
module and GGR1984 is audited, plus the imported structure and field projections.
Local admissions, derived bridges, inherited old admissions, and full assertions
are tracked separately; successful elaboration is NOT a completed source proof.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / 'GGR1984Projective.lean'
OLD = HERE / 'GGR1984.lean'
text = SOURCE.read_text()
old = OLD.read_text()
PREFIX = 'GGR1984.Projective.'
LOCAL = {'normalization_quotient_finrank', 'normalization_generatorCount',
         'threshold_reduction_shape', 'totalGeneratorSpace_finite',
         'projectiveIdeal_piece', 'threshold_projectiveIdeal_vanishes',
         'threshold_projectiveIdeal_span',
         'threshold_totalGeneratorNumber_eq_generatorCount',
         'sourceKoszulHomology_finite', 'threshold_sourceType_eq_projectiveType'}
DERIVED_BRIDGES = {'normalization_genericPosition', 'threshold_generatorCount',
                   'threshold_projectiveType'}
FULL = {'threshold_generator_count', 'threshold_cohen_macaulay_type'}
EXPECTED_SORRY = LOCAL | DERIVED_BRIDGES | FULL
OLD_SORRY = {'ideal_generation_conjecture', 'cohen_macaulay_type_conjecture',
             'threshold_generator_count', 'threshold_cohen_macaulay_type'}
DECL = r'^(?:@\[[^\n]*\] )?(?:noncomputable )?(theorem|def|abbrev|instance) (\w+)'
new_decls = re.findall(DECL, text, re.M)
old_decls = re.findall(DECL, old, re.M)
new_names = [n for _, n in new_decls]
old_names = [n for _, n in old_decls] + [
    'GradedRelations', 'GradedRelations.mk', 'GradedRelations.piece', 'GradedRelations.mul_mem']
assert len(new_names) == len(set(new_names))
assert len(old_names) == len(set(old_names))
assert text.count('  sorry\n') == len(LOCAL)
assert not re.search(r'^axiom\b|\badmit\b|native_decide|implemented_by|^opaque\b', text, re.M)
assert text.startswith('import Sorry.Mining.Graphs.GGR1984\n')
# Preserve all old semantic source bytes, including the four admitted assertions.
# The ONLY authorized accepted-module change is the canonical import correction.
legacy = old.replace('import Sorry.Mining.Graphs.MonomialGraphs',
                     'import «Proofs».Sorry.Mining.Graphs.MonomialGraphs', 1)
assert hashlib.sha256(legacy.encode()).hexdigest() == (
    '097f620bc5e1d210d80ab7a43f12360f221c398889f6bd91e6f66e2ef906999f')


def run(cmd, env=None):
    print('$ ' + shlex.join(map(str, cmd)), flush=True)
    p = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end='', flush=True)
    p.check_returncode()
    return p.stdout


print('Round4 exact source SHA256: ' + hashlib.sha256(text.encode()).hexdigest())
print('Old source preserved byte-identically except authorized canonical import.')
# `lake env lean` prepends workspace build paths to LEAN_PATH and can shadow
# temporary dependencies with missing/stale artifacts. Capture Lake's environment
# once, then invoke that exact toolchain binary with our temporary path FIRST.
base_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                    cwd=ROOT, text=True).strip()
lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=ROOT, text=True).strip()
run([lean, '--version'])
with tempfile.TemporaryDirectory(prefix='ggr1984-round4-axioms-') as tmp:
    env = os.environ.copy()
    env['LEAN_PATH'] = tmp + ':' + base_path
    command = [lean, '-DautoImplicit=false']
    for module in ['MonomialGraphs', 'GGR1984', 'GGR1984Projective']:
        output = Path(tmp) / 'Sorry/Mining/Graphs' / (module + '.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        run(command + ['-o', str(output), str(HERE / (module + '.lean'))], env)
    audited = [PREFIX + n for n in new_names] + ['GGR1984.' + n for n in old_names]
    driver = Path(tmp) / 'Audit.lean'
    driver.write_text('import Sorry.Mining.Graphs.GGR1984Projective\n' +
        '\n'.join('#print axioms ' + n for n in audited) + '\n' +
        '\n'.join('#check @' + PREFIX + n for n in new_names) + '\n' +
        # Show meaning-bearing definitions, not only theorem types.
        '\n'.join('#print ' + PREFIX + n for n in [
            'IsConfiguration', 'Proportional', 'GenericPosition', 'pointRelations',
            'denominator', 'normalizeVector', 'projectiveType', 'projectiveEvaluation',
            'projectiveIdeal', 'totalIdealMul', 'totalIdealShadow',
            'totalGeneratorNumber', 'pointVariable', 'topBoundary', 'nextBoundary',
            'topBoundaryToKernel', 'sourceType']) + '\n')
    out = run(command + [str(driver)], env)
    # Parse only axiom report payloads, not the following full signature/definition
    # dumps. Report payloads may span several lines.
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        out, re.M)
    assert len(reports) == len(audited), (len(reports), len(audited))
    deps = {n: set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', d)) for n, d in reports}
    assert set(deps) == set(audited)
    ordinary = {'propext', 'Classical.choice', 'Quot.sound'}
    for n, d in deps.items():
        assert d <= ordinary | {'sorryAx'}, (n, d - ordinary - {'sorryAx'})
    new_sorry = {n.removeprefix(PREFIX) for n, d in deps.items()
                 if n.startswith(PREFIX) and 'sorryAx' in d}
    old_sorry = {n.removeprefix('GGR1984.') for n, d in deps.items()
                 if not n.startswith(PREFIX) and 'sorryAx' in d}
    assert new_sorry == EXPECTED_SORRY, new_sorry
    assert old_sorry == OLD_SORRY, old_sorry
    summary = {
        'new_theorems': sum(k == 'theorem' for k, _ in new_decls),
        'new_objects': sum(k != 'theorem' for k, _ in new_decls),
        'admission_free_support_theorems': [n for k, n in new_decls
            if k == 'theorem' and n not in EXPECTED_SORRY],
        'locally_admitted_bridges': sorted(LOCAL),
        'derived_bridge_inheriting_sorryAx': sorted(DERIVED_BRIDGES),
        'full_source_assertions_not_proved': sorted(FULL),
        'inherited_chart_admissions': sorted(OLD_SORRY),
        'old_named_declarations_audited': len(old_names),
        'custom_axioms': [],
        'native_execution': False,
        'source_invariant_identifications': 'actual objects/statements present; bridge proofs admitted',
    }
    print(json.dumps(summary, indent=2))
    print('AUDIT PASS: exact final module checked with -DautoImplicit=false; '
          'all new objects and named admission-free support are sorryAx-free; '
          'explicit local structural/finiteness bridges, derived numerical lemmas, '\
          'and 2 full assertions depend on sorryAx. The full assertions are NOT proved. '
          'Old four chart admissions preserved; no custom axioms.')
