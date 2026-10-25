# Round 3 Lean: GGR 1984 graded point algebra

## Scope and source

New implementation only: `GGR1984.lean` and `audit_round3_axioms.py`. The accepted `MonomialGraphs.lean` definitions and its 28 support theorems are unchanged; it is imported, and its actual `Vertex m t` exponent vectors are converted to ordinary homogeneous monomials by `vertexExponent`, `vertexExponent_degree`, and `vertexForm`. No manifest or source inventory is edited here.

Primary reading: Geramita–Gregory–Roberts, *Monomial ideals and points in projective space*, Rend. Sem. Mat. Torino **42(2)** (1984), 1–10, especially pp1–5. Read `Round3SourceInventory.md` and `/tmp/graphs-r3-ggr1984.txt`; the retained primary PDF is `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792906771676-67789e5.pdf`. This is the 1984 announcement without proofs, not the later 1986 full paper. Historical conjecture status is not a claim of present-day openness.

### Partial-artifact map — all four original source claims are blocked

| Lean declaration | Source assertion | Modality |
|---|---|---|
| `GGR1984.ideal_generation_conjecture` | pp2–3 actual `R₁I_d` maximal rank and equations (1.1), (1.2) | chart specialization of historical generic conjecture; admitted, original blocked |
| `GGR1984.cohen_macaulay_type_conjecture` | pp4–5 actual socle-kernel maximal rank and (1.5), (1.6) | chart specialization of historical generic conjecture; admitted, original blocked |
| `GGR1984.threshold_generator_count` | p2 equality-threshold ν formula | historically resolved source; admitted chart-only specialization, original blocked |
| `GGR1984.threshold_cohen_macaulay_type` | p2 equality-threshold type formula | historically resolved source; admitted chart-only specialization, original blocked |

`SatisfiesIGC0D` and `SatisfiesCMT0D` are **definitions of properties of a given actual homogeneous ideal**, as the source's 0-dimensional paragraphs require. They are not new existence assertions, and certainly not universal conjectures over Artinian ideals. No liftability conjecture or numerical graph conjecture is manufactured from qualitative remarks.

## Objects and load-bearing choices

* `Forms K m t` is mathlib's submodule of **actual homogeneous degree-t polynomials** in `Fin m` variables. This is not an unrelated finite vector space with the desired dimension. `formsFinite` proves finite-dimensionality from `homogeneousSubmodule_fg`; every ideal-piece submodule, quotient, shadow, and socle used by `finrank` is finite-dimensional by inheritance. The infinitely dimensional full polynomial ring is never assigned a finite-rank invariant.
* `Configuration n s = Fin s → Fin n → K`. `chartPoint a j` is `(1,a_j)`, with **n+1** polynomial variables in the projective ring. `evaluation` is simultaneous actual polynomial evaluation. `pointRelations.piece t` is exactly its kernel. Its multiplication closure is proved using evaluation of a product. `GenericPosition` separately requires injectivity (distinct chart/projective points) and `dim(R_t/I_t)=min(choose(t+n,n),s)` for **every** natural degree.
* `mulVar` is `f ↦ X_i f`, with homogeneous membership and linearity proved, and `mulVar_comm` proves commutation. `shadow I d` is the sum of the ranges of these maps **inside `I_{d+1}`**. `generatorCount` is `dim I_d + dim(I_{d+1}/R₁I_d)`. Its use as the total minimal homogeneous generator count relies on the source's theorem that, for this point Hilbert function, generators occur only in degrees d,d+1 (p2, credited to GOII). In the threshold case `I_d=0`, this correctly counts degree d+1 generators. For arbitrary `GradedRelations`, it is only the degree-d ideal dimension plus the new-generator quotient dimension in d+1; identification with a minimal-generator count requires vanishing lower pieces. It is not a universal total-generator invariant.
* `generatorCount_eq` proves the quotient rank-nullity formula, including the rank inequality making subtraction honest. `idealMaxRank_generator_formula` proves (1.1) from the **actual** maximal-rank shadow, not an arbitrary map. The (1.2) expression in `IGCTarget` uses **integers**; it does not truncate a binomial difference before adding `(n−1)s`.
* `reductionRelations I 0 t` is `I_t + X₀ R_{t−1}`, with the predecessor term absent in degree zero. `reduction_mul_mem` proves the real containment needed for `Submodule.mapQ`: ideal products stay in the next ideal piece, and `X_i X₀ f = X₀ X_i f`. `Reduction` is the actual quotient by that submodule, and `reductionMul` is induced multiplication. `reductionMul_mk` checks its value on classes. There is no chosen free maximal-rank map.
* `point_mul_x0_mem_iff` proves X₀ regularity in the chart: evaluation of X₀ is 1. No extra regularity assumption is hidden in the conjecture. `reductionSocle` is the intersection of the kernels of **all** induced variable multiplications. `mem_reductionSocle_iff` makes that meaning explicit. Since the variables generate the irrelevant ideal, this is the actual graded socle. X₀ is already zero in the reduction, and the other n variables generate its degree-one part. Thus its degree d−1 piece is exactly the source's kernel of multiplication into `Hom(B₁,B_d)`, without constructing that curried Hom map separately.
* `pointType` is `dim B_d + dim Soc(B)_{d−1}`. The source Hilbert function implies the only possible socle degrees are d−1,d and all of B_d is socle (p4). These support bridges are recorded mathematically but not separately proved in Lean. The spaces being counted are genuine quotient/socle spaces; they are not ambient dimensions or values assumed in a definition. `typeMaxRank_type_formula` proves the immediate rank-to-type expression. `CMTTarget` uses `h + (q - n*h)` in naturals: the subtraction is **exactly** the intended `max(0,q−nh)`, with no later addition inside that subtraction.
* The 0D predicates use an actual `Ideal (MvPolynomial (Fin n) K)`, its intersection with each homogeneous space, its actual multiplication shadow, its quotient pieces, and actual variable-annihilated socles. `HomogeneousIdeal` is expressed transparently as closure under all homogeneous components; `ArtinianHilbertShape` is exactly (1.3).

## Parameters, specialization, and unpaid equivalences

The generic assertions use **arbitrary infinite fields of arbitrary characteristic**. The universal threshold assertions need only **a field**, since they quantify over an already-given generic-position configuration. Neither algebraic closedness nor characteristic zero is imposed. The source uses algebraic closedness only to turn abstract monomial lifts into rational-point configurations, a construction not used by this direct point model. `n≥1`, `s>n`, and `Cutoff n s d` (the **least** degree with `choose(d+n,n)≥s`) are explicit. The two generic conjectures require strict inequality. `strict_cutoff_two_le` proves this strict case forces `d≥2`; CMT additionally records this bound in its signature. The threshold assertions instead assume equality and do **not** assume `I_d≠0`.

`GenericallyOnChart Q` is a genuine principal-open certificate: a coordinate polynomial in **n*s variables**, a **K-valued** configuration where it evaluates nonzero, and the property `GenericPosition a ∧ Q a` on its entire nonvanishing locus. The desired rank is not baked into `GenericPosition`. There is a separate certificate for each conjecture, not a claim that all generic-s-position configurations have generic rank. `generic_certificate_has_witness` proves the elementary nonempty-locus consequence. No use of an arbitrary undefined “generic” predicate occurs.

Mathematically the configuration space of distinct labeled projective points is irreducible, the all-points affine chart is dense open, and a nonempty open rank locus intersects that chart. Conversely a principal open in the chart is open in the projective configuration space. A nonempty affine open defined over K contains a nonempty principal open defined over K; over an infinite field a nonzero coordinate polynomial has a K-valued nonvanishing witness. These are the geometric reasons this certificate models the source's required generic assertion over infinite fields. **Those Zariski/chart equivalences are not formalized here.** No equivalence to a finite-field scheme-theoretic formulation is claimed. Threshold universal statements are explicitly restricted to the chart. Over infinite fields a regular-hyperplane/coordinate-change bridge is mathematically available but not formalized. Over finite fields it is not available in general: P¹(F₂) has three rational points but a chart has only two; n=1,s=3,d=2 is a genuine source equality-threshold instance with no chart representative. Full arbitrary-field projective coverage therefore remains blocked, requiring a projective/scalar-extension model, not merely a routine blanket coordinate-change claim. See Round3Review.md.

Other unpaid general algebra bridges: counting homogeneous monomials by `choose(t+n,n)`; identification with ranks in a minimal free resolution; generation only in d,d+1 under generic position; the regular-reduction Hilbert function; and exclusion of other socle degrees. These are source support facts explaining why the transparent invariants are ν and type, not extra proved Lean results. Only four **chart-specialized partial assertions** are encoded with explicit admissions. No full-source equivalence theorem is present, so all four original source claims are **blocked**, not formalized_sorry. The four partial admissions do not count as completed source coverage.

## Documentation and compiler evidence

The writer used focused source inspection and compiler probes. During parent integration, the installed `/home/exedev/go/bin/leandoc MvPolynomial.homogeneousSubmodule` exact query succeeded (exit0). `round3-leandoc.json` retains the actual exact-mode match, degree argument signature, implementation, and `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean:90` source location. This confirms availability; source inspection and compiler probes below establish the additional APIs actually used:

* `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`: `homogeneousSubmodule`, `homogeneousSubmodule_fg`, `isHomogeneous_monomial`, `isHomogeneous_X`, `IsHomogeneous.mul`, `homogeneousComponent`.
* `Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean`: finite-generation proof and its finite-support basis.
* `Mathlib/Algebra/MvPolynomial/Eval.lean`: `aeval`, actual evaluation algebra homomorphisms.
* `Mathlib/LinearAlgebra/Quotient/Basic.lean` and `Defs.lean`: `mapQ`, its containment requirement, `mkQ`, quotient instance.
* `Mathlib/LinearAlgebra/Dimension/Constructions.lean` and compiler `#check`: quotient finrank APIs, `Submodule.finrank_quotient_add_finrank`, `Module.Finite.of_fg`.
* `Mathlib/Data/Finsupp/Defs.lean` and compiler `#check`: `equivFunOnFinite`, `Finsupp.degree_eq_sum`.

Small `/tmp/GGRProbe*.lean` compiler probes isolated a nested quotient inference issue. Named `Forms` additive-group/module instances resolved it; they are inferred ordinary instances, not axioms. Early full checks caught and corrected a sup-membership induction mismatch and a rewrite under the transparent cutoff definition. Checks run via bounded `tool_task`, never a foreground potentially hanging build.

### Reproduction

From the repository root:

```sh
python3 Proofs/Sorry/Mining/Graphs/audit_round3_axioms.py
```

The script builds the unchanged imported module's `.olean` in a temporary import tree, compiles the **exact real** new module with explicit `-DautoImplicit=false`, then compiles a temporary copy containing the identical source plus `#print axioms` for **every new named theorem and every named definition/instance**, and `#check @...` for every theorem. It fails unless exactly the four named chart-specialized assertions depend on `sorryAx` and all remaining dependencies are ordinary `propext`, `Classical.choice`, `Quot.sound`. It also rejects added axioms, `admit`, `native_decide`, and `implemented_by`. No native or enlarged trust mechanism is used.

### Final observed results after all source-comment/accounting corrections

Both integrated auditors were actually rerun, in sequence, via a bounded task:

```sh
python3 Proofs/Sorry/Mining/Graphs/audit_round3_axioms.py > Proofs/Sorry/Mining/Graphs/round3-lean-check.log 2>&1
python3 Proofs/Sorry/Mining/Graphs/audit_axioms.py > Proofs/Sorry/Mining/Graphs/round3-accepted-lean-check.log 2>&1
```

The task exited **0**. The new auditor builds the accepted dependency temporarily,
compiles the exact current source and the appended axiom/signature driver with
explicit `-DautoImplicit=false`, and reports **17 theorems:13 proved support +4
chart-specialization admissions;35 named objects additionally audited**. Exactly
those four specialized declarations depend on `sorryAx`; support and objects use
at most `propext`, `Classical.choice`, `Quot.sound`. The accepted auditor reports
33 theorems:28 sorry-free support +5 accepted source admissions. No inherited
admission leaks into new support. The final new Lean SHA256 is
`097f620bc5e1d210d80ab7a43f12360f221c398889f6bd91e6f66e2ef906999f`.

The low-severity generatorCount comment defect and specialized-coverage comments
were corrected before this run. The preceding continuation's claim of an already
completed post-comment rerun was premature; the actual run above now supplies
that evidence. Logs retain exact final warnings, signatures and axiom reports;
no generated olean is a deliverable. Successful elaboration proves neither
source equivalence nor any admitted assertion.

## Source-coverage accounting correction

The resumed user review correctly rejected the earlier formalized_sorry labels:
notes cannot turn a restricted assertion into the full projective source claim.
All four original records are now **blocked**, with null completed Lean pointers
and precise partial-declaration links in notes; their source statements are unchanged.
Four misleading new formalizes edges are now shared_object/partial-artifact edges.
No subset has a proved full-source equivalence theorem, so none receives coverage
credit. Source inventory:22 total =5 accepted formalized_sorry +17 blocked;
round3 completes zero new original-source formalizations. Lean trust inventory:
5 accepted source admissions +4 separate chart-specialization admissions;41 proved
support theorems total. These are different accounting dimensions.

Final post-correction audit result: **PASS, exit0**, observed after all Lean comment and audit-label changes; exact evidence is round3-lean-check.log, not an inference from an earlier comment-equivalent compilation.


## Final ledger and preservation evidence

The actual final schema/text ledger validator exited0 with diagnostics=[], saved
as round3-ledger-validation.json. Its totals combine3 repository manifests and
are not Graphs-only. round3_preservation.py independently asserts the Graphs5/17
source accounting, unchanged full GGR source statement fields, preservation of
accepted objects/records, and absence of new GGR formalizes edges; exact output
is round3-preservation-check.json. These checks do not discharge any semantic
bridge or admitted theorem. All explicit writes are within Graphs; the stored
jj inspection's unsnapshotted-write limitation is recorded in the evidence.
