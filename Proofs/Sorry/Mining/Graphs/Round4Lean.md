# Round 4 — historical projective equality thresholds

## Scope and status

`GGR1984Projective.lean` adds the two historical equality-threshold
source-facing statements of Geramita–Gregory–Roberts (1984), p. 2, together with
explicit algebraic objects and bridge obligations. It does not add a universal
version of either generic conjecture. The historical equality cases were already
known results in the source; the status of their Lean proofs is a different matter.

The two requested names are:

* `GGR1984.Projective.threshold_generator_count`
* `GGR1984.Projective.threshold_cohen_macaulay_type`

Both elaborate under the full arbitrary-field, projective-point, source-generic
quantifiers below. **Neither is a completed formal proof.** They depend
transitively on explicit theorem-body admissions. The original total minimal
ideal-generator quotient and original-field Koszul-homology type are now
transparent definitions and are the conclusions of the two source-facing
theorems. Their comparison with the previously encoded numerical proxies is
stated but admitted, not proved. This is an honest extension
of the previous chart-based statement encoding and supporting algebra, not a
claim to have resolved those proof obligations.

The Lean writer changed the new module, this note, the new auditor, its log and
leandoc evidence. Parent integration additionally updates the cumulative
records and preservation checks. The only accepted Lean-source change is the
separately authorized first-line canonical import correction in `GGR1984.lean`:
`import Sorry.Mining.Graphs.MonomialGraphs`. Restoring that one line to its legacy
spelling `import «Proofs».Sorry.Mining.Graphs.MonomialGraphs` reproduces the original entire-file SHA256
`097f620bc5e1d210d80ab7a43f12360f221c398889f6bd91e6f66e2ef906999f`.
Thus the old four admitted theorem bodies, statements, definitions and support
proofs are byte-identical. The accepted round3 auditor additionally receives
only the documented canonical dependency-path/Lake-environment fix; its checks
are unchanged. No root configuration is changed. Historical documentation is
retained, with cumulative round4 outcomes appended. Lake's generated build
products are not source artifacts.

## Source geometry and exact quantifiers

Let `K` be **any field**, `n ≥ 1`, and `s > n`. A configuration consists of
`a : Fin s → Fin (n+1) → K`. `IsConfiguration a` says every vector is nonzero
and different indices give nonproportional vectors under a **nonzero** scalar.
Thus these are distinct `K`-rational points of projective `n`-space, not distinct
vectors in an affine chart. The source concerns rational points over its given
field; a chosen nonzero representative exists for each such point, but no
formal equivalence to a library projectivization object is asserted here.

`Forms K (n+1) t` is the existing actual homogeneous-degree-`t` polynomial
submodule in exactly `n+1` variables. New `evaluation a t` is the restriction of
actual polynomial evaluation to that submodule. `pointRelations a` has these
actual kernels as its pieces, with closure under variable multiplication proved
using evaluation of a product. It is **not** the unrestricted affine vanishing
ideal of the representative vectors.

`GenericPosition a` requires in **every** degree `t` that

```
finrank K (Forms K (n+1) t / (pointRelations a).piece t)
    = min (choose (t+n) n) s.
```

This is the original homogeneous evaluation Hilbert function over `K`.
Nonzeroness and distinctness remain separate. It contains no desired generator
rank, type rank or generic-open target assertion. There is no hypothesis about
the genericity of a subsequently chosen chart.

The remaining hypotheses are the existing `Cutoff n s d` (least `d` with
`s ≤ choose (d+n) n`) and the equality `s = choose (d+n) n`. The conclusions are

```
totalGeneratorNumber a = choose (d+n) (n-1)
sourceType a           = choose (d+n-1) (n-1).
```

The total-generator and Koszul-homology `Module.Finite` instances occur explicitly
as `letI` terms in those source-facing theorem statements. The actual invariant
definitions require these instances, so an infinite-dimensional space cannot
silently acquire a default-zero finrank. Both finiteness proofs remain admitted.
The former two-degree expressions `generatorCount (pointRelations a) d` and
`projectiveType a d` occur only in internal numerical lemmas and explicit
comparison bridges.

`d = 1` is allowed, including `n=1,s=2`. `d = 0` is incompatible with `n≥1,s>n`
at equality; `threshold_cutoff_pos` proves this without admissions. Natural
subtractions in the answers and predecessor degree are justified by `n≥1` and
this `d≥1`, respectively. No `Infinite K`, characteristic-zero, algebraic
closedness, prescribed original chart, `d≥2`, or normalized-GP premise is used.
This is an equality regime, not the strict inequality regime of the generic
claims. For `n=1`, equality gives `s=d+1` and both displayed answers are `1`.

## Arbitrary-field normalization (proved elementary support)

The old chart can fail to cover all points over a finite field. For example,
all three points of `P¹(F₂)` satisfy the source parameters `n=1,s=3,d=2`, but
there is no `F₂`-hyperplane missing all three. No `K`-rational chart is assumed.
Instead set `F = K(T) = RatFunc K` and use the **single common** linear form

```
L(x₀,...,x_n) = x₀ + T x₁ + ... + T^n x_n.
```

`coefficientPolynomial v = Σᵢ C(vᵢ) X^i` has its `i`th coefficient equal to
`vᵢ`; consequently it is nonzero for every nonzero vector. Its image
`denominator v` in `K(T)` is nonzero. In particular this construction does not
search for a field element avoiding a finite union of hyperplanes.

The coordinate functions `forwardCoordinates = (L,x₁,...,x_n)` and
`inverseCoordinates = (x₀−Σᵢ T^(i+1)xᵢ₊₁,x₁,...,x_n)` are explicit inverse
functions. `denominator_expansion` identifies the polynomial embedding with
evaluation of precisely this common `L`. After dividing the mapped vector by
`denominator v`, `forward_normalizedHomogeneous` proves that it transforms into

```
(1, normalizeVector v),   normalizeVector v i = image(vᵢ₊₁) / denominator v.
```

The scalar-descent lemma `proportional_of_map_smul` uses a nonzero coordinate
to descend a proportionality over `K(T)` to one over `K`. Together with the
inverse coordinates, this proves `normalize_injective` on every admissible
configuration. Scaling representatives by nonzero elements leaves normalization
unchanged; `normalize_eq_of_proportional` proves the pointwise version, and
`projectiveType_eq_of_proportional` proves the corresponding numerical
representative independence. These statements are **not admitted**.

`normalize_regular` proves regularity of multiplication by `x₀` on the normalized
coordinate ring in every degree, using actual membership equivalence in the
kernel (`x₀` evaluates to `1`). Regularity is not postulated by an unconstrained
map. It does not by itself prove the desired Hilbert/socle shape or CM-type
identification.

## Meaning of the invariants and remaining bridges

All reused multiplication maps, shadows, quotient pieces and socle kernels are
those of `GGR1984.lean`; no map is chosen to manufacture a target rank. Finite
homogeneous spaces and their subspaces/quotients carry inherited
finite-dimensional instances. The new `pointPieceFinite` and
`pointQuotientFinite` also expose these obligations explicitly. Thus the displayed
finranks are not relying on the totalized value of an infinite-dimensional space.

### 1. All-degree kernel preservation — locally admitted

`normalization_quotient_finrank` asserts equality of the original homogeneous
coordinate quotient dimension over `K` and the normalized quotient dimension
over `K(T)`, for **every degree**, independently of the threshold. Its unpaid
proof must perform:

1. Flat/faithful scalar extension of the finite evaluation kernel from `K` to
   `K(T)`, preserving ranks and cokernel/quotient dimensions.
2. Pullback by the explicit invertible coordinate transformation `(L,x₁,...,x_n)`
   on homogeneous polynomials in every degree.
3. In degree `t`, diagonal evaluation-row rescaling by `L(a_j)^(-t)`; all factors
   have already been proved nonzero.

`normalization_genericPosition` is a short **derived** theorem using this bridge
and proved `normalize_injective`. It has no local `sorry`, but **does inherit
`sorryAx`**. This is not a new GP assumption or a generic-open certificate.

### 2. Ideal-piece/shadow preservation — locally admitted

`normalization_generatorCount` equates the **actual** original and normalized
`generatorCount` for **every** degree, not just equality configurations. Besides
scalar extension and coordinate pullback, its proof must show compatibility
with variable multiplication: changing a basis of degree-one forms carries the
sum of variable-product ranges onto the corresponding shadow, and hence
preserves the quotient dimensions.

The existing `generatorCount I d` is

```
dim I_d + dim (I_(d+1) / shadow(I_d)).
```

It is not definitionally the total number `ν(I)` of minimal homogeneous ideal
generators.  Round 4 now therefore also defines the genuine intersection ideal
`projectiveIdeal a`, multiplication by every original variable on **all** ideal
elements, `totalIdealShadow a = R₊I`, and the quotient
`TotalGeneratorSpace a = I/R₊I`.  Its explicit finiteness obligation is
`totalGeneratorSpace_finite`; `totalGeneratorNumber` is its finrank only in the
presence of that instance.  The four separately named admitted structural
statements are `projectiveIdeal_piece`, `threshold_projectiveIdeal_vanishes`,
`threshold_projectiveIdeal_span`, and
`threshold_totalGeneratorNumber_eq_generatorCount`.  Thus membership in every
homogeneous piece, vanishing through `d`, actual ideal generation by homogeneous
`d+1` elements, and comparison with the old two-degree count are visible proof
obligations; none contains the desired binomial answer.

The internal numerical theorem is named `threshold_generatorCount`.  The
source-facing `threshold_generator_count` concludes the binomial formula for
`totalGeneratorNumber a`, i.e. the original total quotient, by the admitted
structural comparison and that numerical theorem.  It is not an admission-free
proof.

### 3. Regular-reduction shape — locally admitted

`threshold_reduction_shape` is a structural theorem in any regular chart over
any field. At equality it asserts that the **actual Artinian reduction** has
Hilbert function `choose(t+n-1,n-1)` through degree `d` and zero afterwards,
with actual socle submodules zero off degree `d` and the whole reduction in
degree `d`. It does not state either requested generator/type answer.

The expected algebra is the truncated ring
`K[y₁,...,y_n]/(y₁,...,y_n)^(d+1)`: original maximal Hilbert ranks, regularity of
`x₀`, and the exact quotient sequence imply this shape. A formal ring
identification and its Hilbert/socle consequences remain unpaid. The theorem
body explicitly contains `sorry`; it is not a hidden opaque object.

`projectiveType a d` transparently expands to `pointType (normalize a) d`, namely
the finrank of the actual top reduction piece plus the finrank of the actual
socle kernel at degree `d−1`, over `K(T)`.  It remains the internal numerical
proxy, and its threshold theorem is now named `threshold_projectiveType`.

The source invariant is separately and transparently constructed.  `PointRing
a` is the original `K[X₀,…,Xₙ]/projectiveIdeal a`; `topBoundary` and
`nextBoundary` are the final two genuine Koszul differentials, with
`nextBoundary_topBoundary` proved by commutativity.  `SourceKoszulHomology a` is
`ker(nextBoundary)/range(topBoundaryToKernel)`, and `sourceType` is its finrank
under the explicit admitted finiteness theorem
`sourceKoszulHomology_finite`.  The admitted
`threshold_sourceType_eq_projectiveType` records exactly the remaining flat
field-extension, coordinate-invariance, regular-reduction and full
socle/Koszul comparison.  Its conclusion contains no binomial value.  Finally,
`threshold_cohen_macaulay_type` concludes the formula for this actual
original-field homology dimension (the last Betti rank for the dimension-one
CM ring).  Consequently the source object and conclusion are no longer absent,
but the comparison and historical assertion remain explicitly admission-
dependent.

## Elaboration, documentation and axiom evidence

`round4-leandoc.json` retains a focused concept query and exact identifier
responses, including misses for homogeneous evaluation-scaling names. Leandoc
was available at `/home/exedev/go/bin/leandoc`; its `--help` returns a lookup miss,
not conventional help. Documentation is not elaboration evidence. Focused
Mathlib source inspection supplied the polynomial coefficient, field embedding,
finite-dimensional quotient and evaluation declarations. Every support proof
was then checked with the actual Lean compiler. No guessed evaluation-scaling
API was used to claim an unproved scalar-extension result.

Reproducible exact-file audit (from repository root):

```sh
python3 Proofs/Sorry/Mining/Graphs/audit_round4_axioms.py \
  > Proofs/Sorry/Mining/Graphs/round4-lean-check.log 2>&1
```

The auditor obtains the exact Lean executable and base `LEAN_PATH` through Lake,
then invokes the executable **directly**, with a fresh temporary canonical import
tree first on `LEAN_PATH`. Invoking `lake env lean` with a supplied temporary
path can prepend a stale workspace build path instead. It compiles the exact
`MonomialGraphs.lean`, accepted `GGR1984.lean`, and final `GGR1984Projective.lean`
with `-DautoImplicit=false`, then imports their produced canonical oleans and
prints every new named signature plus key definitions and transitive axioms.
No test copy replaces the final theorem bodies.

The current exact counts, declaration classes, and transitive dependency sets
are emitted in `round4-lean-check.log` by the auditor; they supersede the
first-draft counts.  In particular the script classifies every explicit
structural/finiteness admission, both internal numerical lemmas, both
source-facing assertions, and every meaning-bearing actual-invariant definition.
It rejects any unexpected transitive `sorryAx`, custom axiom, `native_decide`,
hidden admitted definition, failed compile, or incomplete axiom report.
The old **56** named declarations/structure/constructor/field projections remain
audited and exactly the old four accepted assertions depend on `sorryAx`.
Admission-free proofs may depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

The log records the exact source SHA256, commands, complete emitted signatures,
axiom reports and the explicit distinction between objects, proved support,
admitted bridges and unproved full assertions. Successful elaboration is not
reported as proof of either historical theorem. There is no native-execution
trust enlargement or bounded computational evidence masquerading as a proof.

Canonical project integration is checked separately with
`lake build Sorry.Mining.Graphs.GGR1984 Sorry.Mining.Graphs.GGR1984Projective`.
Parent integration reruns the exact final auditor into `round4-lean-check.log`
and the normal canonical builds into `round4-lake-projective.log`; these are
separate evidence files, not one concatenated transcript. The accepted-module
auditors are rerun into `round4-round3-lean-check.log` and
`round4-accepted-lean-check.log`. See `Round4Review.md` for the independent
source-correspondence gate; compilation alone does not authorize recovery.
