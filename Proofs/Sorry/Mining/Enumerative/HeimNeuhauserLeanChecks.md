# Heim–Neuhauser: executed Lean and exact semantic checks

## Environment, API discovery and scope

Executed in the assigned ROUND4 child workspace; no revision operations,
root configuration changes, prior-artifact edits or manifest writes.

* Lean: **4.33.0-rc1**, x86_64-unknown-linux-gnu, commit
  `62eed1db4d67327ec8120be05f1a1b0847d74561`, Release.
* Every Lean command below uses **`-DautoImplicit=false`**; the modules also set
  `autoImplicit false` internally.
* `leandoc` available: `/home/exedev/go/bin/leandoc`. Focused concept requests
  for finite partition/restricted cardinality and exact lookups
  `Nat.Partition.restricted`, `Nat.find_min'`, `Fintype.card_congr`, `IsLeast`
  were used before focused source inspection. Responses are objects with
  `mode` and `matches`/`candidates`, not arrays. `IsLeast` generated documentation
  described a greatest element, but its actual body was the expected leastness
  condition; the compiler and existing `IsLeastCenterCutoff` settle semantics.
  Final exact `min_le_max` lookup exposed implicit `{a b}` parameters.
* `sagedoc` available: `/home/exedev/bin/sagedoc`;
  **`SAGEDOC_PYTHON=/opt/sage-10.9/bin/python`** was supplied for the exact
  public lookup `Partitions`. Retained envelope
  `/tmp/heim-sagedoc-partitions.json`. Not a guessed constructor or PATH-based
  environment selection.
* Sage Python: `/opt/sage-10.9/bin/python`, **Python3.14.7**, **Sage10.9**;
  runtime identifies SageMath10.9 release2026-05-04. Actual source experiment
  uses exact Sage integers and literal `Partitions`, not numerical roots/logs.

Source semantics and complete inventory are in `HeimNeuhauserInventory.md`.
The count is the actual finite partition cardinality from accepted CP code.
No bounded computation is used to prove a universal theorem or least cutoff.

## 1. Actual compiler commands and outcomes

From repository root, imports need generated oleans in the implicit source
path. The following commands were executed as bounded background tasks
(timeout600 seconds; checks timeout300), with pipefail preserving failures:

```bash
set -o pipefail
export LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/DongJiClaims.olean \
  Proofs/Sorry/Mining/Enumerative/DongJiClaims.lean 2>&1 | tee /tmp/heim-dongji-deps.log
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/CraigPunClaims.olean \
  Proofs/Sorry/Mining/Enumerative/CraigPunClaims.lean 2>&1 | tee /tmp/heim-craigpun-deps.log
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/HeimNeuhauserClaims.olean \
  Proofs/Sorry/Mining/Enumerative/HeimNeuhauserClaims.lean 2>&1 | tee /tmp/heim-lean-final.log
lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/HeimNeuhauserChecks.lean 2>&1 | tee /tmp/heim-durable-checks-final.log
```

These are separate dependent invocations, not a pipeline hiding intermediate
failure. **All four final invocations exited0.** DongJi has its existing
3 sorry warnings and CraigPun its existing12; neither source was edited.
New claims module has exactly **six sorry warnings**, lines91,95,134,150,180,204.
No other final warning/error. The final checks module exits0 without warnings.

Failures retained, not relabeled successful:

1. `/tmp/heim-lean-first.log`: one error at line121, applying `min_le_max a b`
   even though its arguments are implicit. Replaced only with `min_le_max`;
   final actual compile above succeeds. The first failed run is not proof
   evidence despite its subsequent printed audit output.
2. `/tmp/heim-durable-checks.log`: a module documentation command before the
   import caused “invalid 'import' command, it must be used in the beginning
   of the file”. Moved import before the doc command. Actual final rerun
   `/tmp/heim-durable-checks-final.log` exits0.
3. PDF-dot extraction's first spacing/tolerance assertion failed; corrected
   geometric row spacing/tolerance then checked every row. No partially
   extracted data were promoted to a complete table. The final literal table
   is durable in both new Lean and Python files, independently compared with
   exact counts below.
4. Optional Python `bs4` was absent. Standard-library HTML/XML parsing was
   used; no required primary page or computation was skipped on that basis.

All generated `DongJiClaims.olean`, `CraigPunClaims.olean` and
`HeimNeuhauserClaims.olean` were removed after checks. Rebuild them in dependency
order before rerunning the checks module; missing deleted oleans is not an
unexecuted test or a source error.

## 2. Every named local declaration: executed transitive axiom audit

The claims module ends with actual `#print axioms` commands for **all31** local
named declarations, not just the admitted theorem names. Compiler output is
`/tmp/heim-lean-final.log`. Let **S** = `{propext, Classical.choice, Quot.sound}`.
Order in the printed array is immaterial; the exact sets are:

| Declaration | Result |
|---|---|
| `SortedPair` | no axioms |
| `OrdinaryEqualityRow` | S |
| `OrdinaryFailureRow` | S |
| `RegularEqualityRow` | S |
| `RegularFailureRow` | S |
| `CompleteBOClassification` | no axioms |
| `BessenrodtOnoStatement` | S |
| `BeckwithBessenrodtStatement` | S |
| `HeimNeuhauserBOStatement` | S |
| `bessenrodtOno_historical` | S + **sorryAx**, direct |
| `heimNeuhauser_bo_classification` | S + **sorryAx**, direct |
| `beckwithBessenrodt_historical` | S + **sorryAx**, inherited |
| `heimNeuhauser_bo_unordered` | S + **sorryAx**, inherited |
| `BOExceptionSetsAgree` | S |
| `bo_exception_stabilization_iff` | S + **sorryAx**, direct |
| `OrdinaryLCFailure` | `{propext}` |
| `PrintedOrdinaryLCStatement` | S; **definition, not asserted** |
| `ordinary_logConcavity_exceptions` | S + **sorryAx**, direct |
| `ordinary_minimal_center_cutoff` | S + **sorryAx**, inherited |
| `HistoricalCraigPunDegreeTwo` | S |
| `craigPun_degreeTwo_historical` | S + **sorryAx**, direct |
| `craigPun_higherOrder_historical` | S + **sorryAx**, inherited from CP |
| `dongJi_two_regular_historical` | S + **sorryAx**, inherited |
| `LogConcavityStabilization` | S |
| `logConcavity_stabilization_conjecture` | S + **sorryAx**, direct |
| `CorollaryExceptionStatement` | S |
| `corollary_exception_sets` | S + **sorryAx**, inherited |
| `corollary_explicit_exception_set` | S + **sorryAx**, inherited |
| `ReportedLCFailureRow` | S |
| `ReportedLCWindowStatement` | S; **definition, not asserted** |
| `ReportedThreeRegularWindowStatement` | S; **definition, not asserted** |

Totals: **18 definitions**, none dependent on sorryAx; **13 theorems**, all
transitively dependent on sorryAx. Among theorems: **6 direct source-claim
admissions +7 checked theorem bodies without a new sorry**. There is **no new
admission-free theorem proof** in this source-claim module. Compiler-generated
private proof terms are not independently counted as source declarations.
The20 anonymous finite examples in the separate checks module add no source
conjecture claims or claimed universal theorem proofs.

Specific dependency distinctions:

* Ordinary and regular **count definitions**, below-k count agreement and
  positivity remain inherited **admission-free** CP infrastructure. The audit
  does not taint actual counts merely because the source has admitted analytic
  claims elsewhere in the namespace.
* `beckwithBessenrodt_historical` restricts the all-k table admission, not an
  independent proof of the 2016 paper.
* The symmetric `heimNeuhauser_bo_unordered` normalizes pairs by min/max using
  commutativity and `min_add_max`; classification content remains admitted.
* `ordinary_minimal_center_cutoff` derives the tail above26 and rules out all
  earlier boundaries using the failure at25. Its mathematical content depends
  on the admitted exact ordinary exception classification, not a finite search.
* `craigPun_higherOrder_historical` reuses CP eventuality. It is **not** an
  independent infinite-order proof or quadratic-Jensen bridge.
* `corollary_exception_sets` takes **`hconj : LogConcavityStabilization` as an
  explicit hypothesis** and never invokes the admitted conjecture constant.
  For n<26 it uses actual neighbor-count agreement below k; for n≥26 it uses
  the supplied conjectural tail and ordinary tail. Its sorryAx is through the
  ordinary classification. The explicit odd-exception version additionally
  invokes the ordinary classification. Neither is unconditionally proved.

## 3. Durable compiler probes and boundary checks

`HeimNeuhauserChecks.lean` is the durable exact version of the successful
scratch probe `/tmp/heim-probes.lean`. Executed #check signatures include:

```lean
Nat.Partition (n : ℕ) : Type
Nat.Partition.parts {n : ℕ} (self : n.Partition) : Multiset ℕ
Nat.Partition.restricted (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : Finset n.Partition
Fintype.card (α : Type u) [Fintype α] : ℕ
IsLeast {α : Type u} [LE α] (s : Set α) (a : α) : Prop
min_le_max {α : Type u} [LinearOrder α] {a b : α} : min a b ≤ max a b
min_add_max (a b : α) : min a b + max a b = a + b
kRegularCount_eq_p_of_lt (k n : ℕ) (hn : n < k) : kRegularCount k n = p n
```

Executed #print probes expose the full all-k sorted classification, literal
false ordinary endpoint proposition, all-k≥30 **least** cutoff statement,
and conditional corollary proof/type. Twenty compiled anonymous examples check
at least one entry in each k-row, the **unbounded** k2(2,b) family at100000,
reversed (6,2) normalization, failing32 versus nonfailing33 in the k2 table,
k29 versus k30 dots at29, ordinary failure25 versus nonfailure26 in the data
predicate, invalid sorted a=1 and **invalid LC center0**. These check the
representation and finite data, not count-level infinite tails.

## 4. Durable exact Sage experiment

Executed with timeout120 seconds, not a hanging foreground process:

```bash
set -o pipefail
/opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Enumerative/HeimNeuhauserSourceExperiments.py \
  2>&1 | tee /tmp/heim-durable-experiments.log
```

Final **exit0**, **0.027671 seconds** reported. Output:

```
interpreter /opt/sage-10.9/bin/python
Sage 10.9
source objects at n=0 [[]]
source objects k=2 n=4 [[3, 1], [1, 1, 1, 1]]
ordinary DP vs literal partitions 0..26 PASS
regular DP vs literal partitions k=2..8 n=0..12 PASS
p24,p25,p26 [1575, 1958, 2436]
p25^2 3833764 p24*p26 3836700 signed difference -2936
literal printed ordinary iff REFUTED at n=25
all 1530 table cells k=2..35 n=1..45 agree with exact DP
k=10 reversed equality witness (6,2): 22 22
nonsymmetric table reading would incorrectly claim strict success at (6,2)
PASS (bounded semantic checks, not infinite-tail proofs)
```

Code properties:

* `PRINTED_LC_ROWS` is the **literal primary PDF table transcription** embedded
  as an integer-keyed dictionary. It is not generated by the count function
  being tested and does not depend on an ephemeral `/tmp` JSON file.
* `count_dp` starts c0=1 and adjoins each allowed positive part with unlimited
  multiplicity, increasing size. The k=0 branch is deliberately the experiment's
  ordinary convention, **not** a source claim about k-regular partitions at0.
* Independent literal iteration of `Partitions(n)` filters `all(a%k for a in q)`;
  it does not wrap the DP. The empty partition and explicit k2,size4 objects
  are printed. Agreement is executed only on the displayed finite ranges.
* Weak-LC failure is tested by **strict reverse integer products** with both
  neighbor coefficients computed through46; no logarithms, floats, roots or
  truncated unsigned differences are involved.
* The false source endpoint is directly checked using ordinary literal counts
  through26 and exact signed difference. It is computational evidence, not a
  Lean proof of the count witness or refutation.
* All1530 printed cells are checked, including non-dots. No all-k≥30 tail,
  global minimum, n≤1000 source search or sharp k-threshold is inferred.
* The initial scratch run exited0 in0.030803 seconds with a Sage deprecation
  warning for `sage.all.version()`. The durable script uses
  `sage.version.version`, removes that warning, and was actually rerun.

The parent owns broader final experiments and will consume/extend this
literal data rather than reconstructing it from observed counts. No Sage or
Lean timeout occurred in the final runs.

## 5. Final evidence boundary and files

Compilation, source fidelity and empirical tests are separate evidence layers:
full primary inspection supports the inventory; successful Lean executions
support elaboration and the stated axiom audits; exact bounded Sage runs
support only their executed cases. Independent source/type review is owned by
the parent after integration; this writer does not label self-inspection an
independent review.

New owned durable files, all under `Proofs/Sorry/Mining/Enumerative/`:

1. `HeimNeuhauserClaims.lean` — full count-linked source statements/data and
  31-name axiom audit.
2. `HeimNeuhauserInventory.md` — complete primary/historical inventory,
   source defects, dedup, precise recommended IDs and durable frontiers.
3. `HeimNeuhauserLeanChecks.md` — this executed evidence record.
4. `HeimNeuhauserChecks.lean` — parent-requested durable compiler/boundary probes.
5. `HeimNeuhauserSourceExperiments.py` — parent-requested exact source-table
   experiment with embedded literal data.

No old manifest, claim module, experiment, report or root module was edited.
No generated oleans are part of the final artifact. Remaining blockers are
admitted infinite mathematics/bridges and parent integration/review, **not**
missing source access or compiler availability.
