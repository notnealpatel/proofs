# Round 4 design: full projective equality thresholds

## Selection and gate

**No new paper and no new seed.** Continue the accepted round3 frontier
`GGR84-PROJECTIVE-COVERAGE`, using the complete ten-page inventory of the
**1984** Geramita–Gregory–Roberts announcement, not the unselected 1986 paper.
The primary text is the retained canonical PDF documented in
Round3SourceInventory.md; its complete retained text extraction
`/tmp/graphs-r3-ggr1984.txt` was reread, including the equality paragraph on p2.
Round3Review.md and all mathematical definitions of GGR1984.lean were read
before settling the design. The old chart-specialized mathematical module is
preserved. A later separately authorized build-only exception changes its first
import to canonical `Sorry.Mining.Graphs.MonomialGraphs` (`Sorry` has
`srcDir=Proofs`); all remaining bytes are unchanged. The round3 auditor uses
the corresponding canonical temporary module path and resolves Lake's package
environment before prepending that path. Its mathematical/admission checks are
unchanged; the initial path failure is retained in
`round4-round3-import-first-failure.log`. No root build configuration is changed.

The bounded target is **both universal equality-threshold assertions only**:

* `GGR84-HIST-THRESHOLD-GENERATORS`: ν(I) = choose(d+n,n−1).
* `GGR84-HIST-THRESHOLD-TYPE`: r(R/I) = choose(d+n−1,n−1).

The source reports these historically conjectured values **already proved**,
for every given configuration in generic s-position with
s = choose(d+n,n). They are not generic-existence assertions. No current
openness claim is made. The strict generic IGC/CMT statements and the two
qualitative source reports are not targets for recovery this round.

Independent mathematical design reviewer `threshold-design-review` read the
complete accepted source inventory, review, Lean definitions, and primary text.
It approved the following contract **before writer dispatch**, including the
finite-field and d=1 boundaries. This is approval of a representation design,
not a kernel proof or a final integration verdict.

## Representation contract

Let K be any field, n ≥ 1 and s > n. Every labeled configuration of distinct
K-rational points in Pⁿ has representatives
v_j ∈ K^(n+1), v_j ≠ 0, pairwise nonproportional. Conversely such vectors
determine exactly a labeled distinct rational projective configuration.
Existence of a nonzero 2×2 minor between any two representatives is an
equivalent distinctness condition: all minors zero, with one nonzero coordinate
of a nonzero vector, expresses the other vector as its scalar multiple.
No points are required to belong to a common K-rational affine chart.

For each q, use the actual homogeneous forms R_q and actual simultaneous
evaluation at the vectors v_j. Its kernel is the degree-q piece of the
projective vanishing ideal. It is **not** the entire ordinary evaluation ideal
of the affine vectors. Concretely, the full homogeneous point ideal is

    ⋂_j ker(R → K[z], x_i ↦ v_ji z).

Homogeneous evaluation kernels are exactly its homogeneous pieces. Polynomial
multiplication really maps each piece into its successor. Generic s-position
is the original-field quotient Hilbert function in **all** natural degrees,
independent of either target value. `Cutoff` retains the source's leastness.

Pass to F = K(t). Put ℓ(v) = Σ_i v_i t^i. A nonzero vector has a nonzero
coefficient, so this is a nonzero polynomial and a nonzero rational function.
The F-linear coordinate transformation

    T(x₀,…,x_n) = (x₀+t x₁+⋯+tⁿx_n, x₁,…,x_n)

is invertible: its inverse first coordinate is
`y₀ − Σ_(i=1)^n t^i y_i`, with all other coordinates unchanged. Thus every
extended point lies in the y₀ ≠ 0 chart. Normalize it to

    (1,a_j),  a_ji = v_j,i+1 / ℓ(v_j).

This is not an assertion that there was a suitable hyperplane over K. No such
hyperplane descends in general, and none is needed. Rescaling v_j by c ∈ Kˣ
rescales numerator and denominator equally, leaving a_j unchanged. Nonzero
minors remain nonzero under K ↪ F. Invertibility of T and normalization retain
distinctness. Hence the construction covers **every** source configuration,
including all three points of P¹(F₂).

## Actual invariants and preservation

Reuse `GGR1984.Forms`, `GradedRelations`, `shadow`, `generatorCount`, `Reduction`,
`reductionMul`, `reductionSocle`, and `pointType`, not parallel spaces chosen
only to have prescribed dimensions. The new generator assertion should use
the original homogeneous relations when feasible; preservation under
normalization then concerns actual ideal submodules and product shadows.
The projective type is computed on the actual regular Artinian reduction over
F of the normalized chart point ideal. This is a representation of the
original type for the following precise reasons, not by definition of a free
rank or a predicate standing in for the answer.

1. **Kernel/graded multiplication compatibility.** For every degree, extending
   scalars commutes with the finite-dimensional evaluation kernel. Pullback by
   the inverse coordinate transformation identifies the transformed ideal.
   Normalizing representatives multiplies each evaluation component by the
   invertible scalar ℓ(v_j)^(−q). These are actual linear equivalences of kernels
   and quotient spaces, compatible with polynomial multiplication. They imply
   preservation of the original all-degree Hilbert function and of generator
   quotients. Direction of coordinate pullback matters; equality of dimensions
   alone does not establish algebra compatibility.
2. **Minimal-resolution invariance.** A minimal graded free resolution remains
   exact and minimal after field extension: extension is flat and entries of
   its differential remain in the homogeneous maximal ideal. Graded coordinate
   automorphisms also preserve it. Thus the generator rank and final rank are
   unchanged. This is preservation of numerical invariants, not descent of the
   chosen hyperplane or an existence claim about K-rational points of an open.
3. **Regular reduction.** The normalized points have y₀=1, so the accepted
   `point_mul_x0_mem_iff` proves y₀ regularity. A one-dimensional homogeneous
   coordinate ring of distinct projective points is Cohen–Macaulay. Its type
   equals the type of the regular hyperplane reduction, which equals the
   dimension of the full Artinian socle.

These are mathematical preservation arguments. Their kernel formalization is
an additional obligation; a successful normalization support proof does not
prove them all. The implementation/audit report identifies which bridges have
explicit admitted theorem bodies and which conventional resolution-level
identifications remain prose-only.

## Why the threshold is a particularly safe complete subset

At s=choose(d+n,n), generic position implies I_q=0 for q≤d and dim A_q=s for
q≥d. Regular reduction has the full polynomial-ring Hilbert function through
degree d and zero thereafter. More strongly its surviving-coordinate map
identifies it as a graded algebra with

    F[y₁,…,y_n] / (y₁,…,y_n)^(d+1).

The kernel vanishes through d and is the entire homogeneous space above d.
This genuine structural description, rather than either desired rank, explains
both invariant identifications:

* The reduction ideal is generated in degree d+1. Regularity gives
  I ∩ (y₀) = y₀I; lifting those generators and graded Nakayama shows the point
  ideal has no other minimal generator degrees. `generatorCount I d`, with
  I_d=0, therefore equals the **total** minimal generator number. Its value is
  dim I_(d+1) = choose(d+n+1,n) − choose(d+n,n) = choose(d+n,n−1).
* The truncated polynomial algebra has socle exactly its degree-d piece.
  Lower-degree multiplication by y₁ is injective until the truncation; higher
  pieces vanish. Thus the existing `pointType` count of the top piece plus the
  preceding socle counts the **whole** socle, not an arbitrary truncation of
  type. It has dimension choose(d+n−1,n−1).

The source uses n+1 projective variables and n surviving variables; they must
not be interchanged. Here s>n≥1 forces d≥1, **not** d≥2. When d=1 the reduction
is F[y₁,…,y_n]/m², with zero degree-zero socle. For n=1 both answers are 1.
The all-points P¹(F₂) example has s=3,d=2 and normalized tails
`0, 1/t, 1/(1+t)`. Its three points are outside every common F₂ chart but
inside the constructed F₂(t) chart. The experiment is useful coverage evidence,
not a universal proof.

## Review and accounting gates

Only an independent final **source-to-Lean mathematical** review may authorize
blocked → formalized_sorry recovery. It must check every actual type and
definition, not just this prose or ledger links. Structural full-domain
coverage and proof completion are separate: permitted admitted bridges and
source assertions do not become support proofs. The final axiom audit must
check every new named object and distinguish admission-free support, local
bridge admissions, inherited admitted dependencies, and full source assertions.
The two generic claims remain blocked; all old source statements, historical
notes, chart-specialization links and earlier checks remain available.

## Corrective exact-invariant design gate

The first actual-code review (see `Round4Review.md`) withheld both recoveries:
the projective domain was complete, but the source total-generator and original
CM-type identifications remained prose-only. Before corrective writer dispatch,
independent reviewer `projective-final-review` explicitly approved this bounded
repair (review output `17ce426a3b6a7a57f4a1d20b6a18454fc1e3590a`):

* Define the actual homogeneous point ideal as the intersection of the kernels
  `K[x₀,…,x_n] → K[z]`, `x_i ↦ a_ji z`. State its correspondence with every
  original evaluation-kernel piece.
* Define the genuine total minimal-generator vector space `I / Σ_i x_i I`, with
  multiplication acting on **all** ideal elements, not only selected degrees.
  State its finite-dimensionality, vanishing of all ideal pieces through `d`,
  threshold generation by actual degree-`d+1` elements, and comparison of its
  dimension with the previous two-degree `generatorCount`.
* For the ORIGINAL ring `A=K[x₀,…,x_n]/I`, use signed-complement coordinates on
  the final Koszul terms:

      A → A^(n+1) → A^{i<j},
      u ↦ (x_i u),   b ↦ (x_i b_j − x_j b_i).

  The composite is zero by commutativity. Middle homology, quotienting the
  kernel by the range of the **corestricted** first map, is `H_n`, since there
  are `n+1` variables. This includes `n=1` and characteristic two. For the
  dimension-one Cohen–Macaulay point ring its dimension is source rank `F_n`,
  the last total Betti number/type. State finite-dimensionality explicitly.
* State the threshold bridge between that actual original homology dimension
  and `projectiveType`: faithful field extension, coordinate invariance,
  regular reduction, and **full** socle comparison. The already-stated
  all-degree socle concentration accounts for all socle contributions.
* Source-facing final names must conclude the genuine total-generator and
  original-homology invariants. Retain the useful numerical encoding lemmas
  separately. Bridge and finiteness proofs may be explicitly admitted;
  transparent object definitions may not contain admissions. Every derived
  instance or support lemma inheriting an admission is audited as such.

The reviewer confirmed that this repairs the mathematical statement architecture
without a sprawling minimal-resolution prerequisite. This is again design
approval only; recovery remains gated on independent review of the exact final
implementation and its quantifiers.
