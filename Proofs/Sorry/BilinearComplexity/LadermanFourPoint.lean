import Sorry.BilinearComplexity.LadermanNineGate
import Mathlib.LinearAlgebra.Span.Defs

set_option autoImplicit false

/-!
Issue #16: concrete ordinary four-point completion targets (OPEN, not proofs).

Endpoint: https://github.com/thatnealpatel/proofs/issues/16 and its narrowing
comment https://github.com/thatnealpatel/proofs/issues/16#issuecomment-5321167602 .
This file defines propositions; it does not prove nonexistence over ℂ. There
are no admissions or assumed elimination certificates. The GF(2) exhaustion
reported in the issue is not a characteristic-zero result and is not used.
These are ordinary slice covers, not border-rank conditions.

Data recovery and its boundary:
* Accepted base 8709e3ee8f873eb67f9445089c562dcd35a1af59 contains the full
  integer gate tables in LadermanNineGate. We reuse them without editing #15.
* Those tables were matched entry-for-entry to the historical visualization
  at 087278e449d4858362ef27e4989287e521713dfd, path
  cmd/visualize/static/laderman.json (SHA-256
  36cde43a20f470d58d85d6fc2745c67f1d2b50e967c73f7d298d5039e016f1de).
* ef5087e was not available in this checkout's Git objects or jj history;
  public API/raw retrieval returned 404. The Branch E/J producer and its
  historical case ORDER have therefore not been recovered. The table below
  is an exact reconstruction of the SETS from the issue's invariants, not
  a transcription of an unavailable producer table.
* The issue/timeline specifies eight distinct 13-direction cores per mode,
  each with dim(C+T)=16. Exhaustively enumerating all binomial(18,13)=8568
  subsets over ℚ yields exactly eight with that dimension in EACH mode.
  Thus those invariants uniquely determine the sets. This identification
  uses the issue's stated invariants; it is not an independent verification
  of the archived producer's other claims. We order cases by the
  lexicographically increasing omitted five-element set, NOT historical ID.

Run:
  python3 Programs/BilinearComplexity/check_laderman_four_point_cores.py
  python3 Programs/BilinearComplexity/check_laderman_nine_gate_sources.py JSON
where JSON is the pinned historical file (the second audit can also download).
The first audit uses exact rational arithmetic to verify the table, all
complementary products, all slices, ranks dim D=18, dim T=9, dim C=13,
dim(C+T)=16, and the exhaustive subset classification. It then constructs
an actual basis B of S consisting of the 13 retained directions followed by
three actual slices. For the generic matrix M=sum_a x_a B_a it discovers and
DIRECTLY RE-EXPANDS 72 exact rational identities (three per case)

  x_j^2 = sum_{r<s, p<q} lambda_{r,s,p,q} *
    (M[r,p]*M[s,q] - M[r,q]*M[s,p]),    j=13,14,15.

The multipliers are rational constants; discovery uses sparse Gaussian
elimination, not numerical or modular arithmetic. Consequently every
rank-at-most-one matrix in S belongs to C over ℂ: its minors vanish, hence
its three residue coordinates have square zero and thus vanish. This is
an externally checked algebraic certificate for the INTERNAL rank-one
locus only, not the requested four-point nonexistence certificate. These
ranks and polynomial identities are NOT kernel-checked theorems here.

Coordinates and quantifiers:
Mode 0 contracts A and uses B⊗C, mode 1 contracts B and uses A⊗C, mode 2
contracts C and uses A⊗B. Matrix entry (i,j) is flattened as 9*i+j, with no
transpose or factor rescaling. Each factor's nine entries use the source's
row-major 3×3 convention. P1,...,P18 are the first eighteen historical gates;
Lean gate indices are 0,...,17. Every table row below lists 13 distinct such
indices. C is their linear span and T the span of the nine ACTUAL slices of
the sum of those eighteen gates. In particular S=C+T depends on BOTH indices.
Nothing here quantifies over arbitrary core/slice data.

`ordinaryFourPointTarget` is the missing ordinary-completion conjecture for
these 24 fixed cores. Its four outer products may have arbitrary complex
coordinates. Explicit slice coefficients enforce the actual cover, not a
proxy rank test. The quantified claim only concerns these cores retaining
13 literal displayed directions; it says nothing about architectures
retaining 12 or fewer, or none, and gives no general rank-17 exclusion.
We allow ANY four added points, so no unproved restriction on their support
is built into the ordinary target.

`normalizedFiberTarget` is the solver-ready, charted restricted target. The
issue reports the reduction to this system. It is NOT proved in Lean here.
The external audit now checks the missing, core-specific rank-one-locus
fact, not merely dim S=16. Together with the dimensions, the mathematical
bridge is as follows. Put L=(C+span{X_t})/C for an ordinary completion. It
contains S/C, of dimension 3, and has dimension at most 4. If dim L=3,
then every X_t is in S, hence in C by the rank-one-locus fact, contradiction.
If any X_t is in S it is in C and dim L<=3, also impossible. Thus dim L=4,
all four points are outside S, and their images in Mat/S span one line.
Choose a functional annihilating S and nonzero on that line; independently
rescale the four rank-one points to value 1. Their three differences give
a basis of S/C (the kernel of L -> Mat/S). Rescaling preserves the ordinary
slice cover. Conversely, the normalized differences' independence and
membership in S force them to span S/C, giving an ordinary completion.
These arguments explain the intended equivalence, but only the easy
ordinary-target-to-normalized-target implication is formalized below.
Its conditions are fully expanded below: a functional annihilating S
normalizes all four external points to value 1, differences lie in S, and
the three differences are independent modulo C. We also retain the actual
slice-cover equations to avoid relying on an unproved dimension bridge.
An arbitrary annihilating functional is quantified, not one selected affine
chart. Every nonzero common projective quotient image admits such a
functional; scaling each outer product normalizes it. Thus there is no
silently discarded zero-denominator locus in this definition. A future finite
chart solver must choose a basis of the annihilator of EACH S, cover all its
nonzero quotient coordinates, and saturate by the independence minors. Merely
solving one chart, or forgetting independence, is not an elimination proof.
No rationality restriction is imposed on the four points, coefficients, or
functional: the field throughout the targets is ℂ, characteristic zero.

Remaining work: transport the dimensions, rank-one-locus certificates, and
ordinary/fiber equivalence into Lean, and eliminate every EXTERNAL charted
four-point system exactly (with independence), or supply an exact algebraic
completion with verified slice coefficients. The 72 internal-locus identities
do not eliminate those external systems. The only theorem below is the
elementary forward implication from the stronger ordinary nonexistence
target to its restricted normalized target.

Validation: `lake build Sorry.BilinearComplexity.LadermanFourPoint` succeeds.
Axiom inspection of both target definitions and
`normalizedFiberTarget_of_ordinary` reports only propext, Classical.choice,
and Quot.sound: no sorryAx or native-computation axiom. Elaboration and this
logical implication do NOT prove either target.
-/

namespace BilinearComplexity.LadermanFourPoint

/-- Reconstructed case labels: omitted five-set lex order separately in each mode.
Entries are zero-based historical gate indices, not indices in a new basis. -/
def retainedGates : Fin 3 → Fin 8 → Fin 13 → Fin 18 :=
  ![![![0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
      ![0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17],
      ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14],
      ![0, 1, 2, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17],
      ![0, 1, 2, 3, 4, 9, 11, 12, 13, 14, 15, 16, 17],
      ![0, 1, 2, 3, 4, 5, 8, 9, 13, 14, 15, 16, 17],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16]],
    ![![2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
      ![1, 2, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17],
      ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17],
      ![0, 2, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
      ![0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17],
      ![0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17]],
    ![![5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
      ![2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17],
      ![1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17],
      ![0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16],
      ![0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14],
      ![0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 16, 17],
      ![0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 17],
      ![0, 1, 2, 3, 4, 5, 7, 9, 12, 13, 15, 16, 17]]]

/-- Full source factor for the contracted mode. -/
def sourceFactor : Fin 3 → Fin 23 → Fin 9 → ℤ :=
  ![LadermanNineGate.sourceA, LadermanNineGate.sourceB, LadermanNineGate.sourceC]

/-- Complementary factors, in increasing factor order, before extension of scalars. -/
def directionInt (m : Fin 3) (g : Fin 18) (i j : Fin 9) : ℤ :=
  let h : Fin 23 := g.castLE (by decide)
  (![LadermanNineGate.sourceB h i * LadermanNineGate.sourceC h j,
     LadermanNineGate.sourceA h i * LadermanNineGate.sourceC h j,
     LadermanNineGate.sourceA h i * LadermanNineGate.sourceB h j] : Fin 3 → ℤ) m

/-- Actual integer slices of P1+...+P18, not a free nine-dimensional space. -/
def sliceInt (m : Fin 3) (k i j : Fin 9) : ℤ :=
  ∑ g : Fin 18, sourceFactor m (g.castLE (by decide)) k * directionInt m g i j

abbrev Mat := Fin 9 → Fin 9 → ℂ

noncomputable section

/-- Scalar extension from the fixed displayed integer direction. -/
def direction (m : Fin 3) (g : Fin 18) : Mat := fun i j => (directionInt m g i j : ℂ)

/-- The core's actual thirteen displayed rank-one matrices. -/
def coreDirection (m : Fin 3) (c : Fin 8) (a : Fin 13) : Mat :=
  direction m (retainedGates m c a)

/-- The fixed complex slice, with the same complementary coordinates as the core. -/
def slice (m : Fin 3) (k : Fin 9) : Mat := fun i j => (sliceInt m k i j : ℂ)

def coreSpace (m : Fin 3) (c : Fin 8) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range (coreDirection m c))

def sliceSpace (m : Fin 3) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range (slice m))

/-- The mode/core-dependent S; no single global 16-space is substituted. -/
def fixedSpace (m : Fin 3) (c : Fin 8) : Submodule ℂ Mat :=
  coreSpace m c ⊔ sliceSpace m

/-- Ordinary affine outer product. Nonzero normalization is imposed separately. -/
def point (u v : Fin 4 → Fin 9 → ℂ) (t : Fin 4) : Mat :=
  fun i j => u t i * v t j

/-- All nine slice coefficients, enforcing precisely T ⊆ span(C,X0,X1,X2,X3).
Zero or repeated added points are allowed here: ruling out this predicate is
at least as strong as ruling out four effective additional projective points. -/
def OrdinaryCompletion (m : Fin 3) (c : Fin 8) (u v : Fin 4 → Fin 9 → ℂ) : Prop :=
  ∀ k : Fin 9, ∃ a : Fin 13 → ℂ, ∃ b : Fin 4 → ℂ,
    ∀ i j : Fin 9, slice m k i j =
      (∑ s : Fin 13, a s * coreDirection m c s i j) +
      ∑ t : Fin 4, b t * point u v t i j

/-- OPEN: no four-point ordinary completion of any of the 24 concrete cores. -/
def ordinaryFourPointTarget : Prop :=
  ∀ (m : Fin 3) (c : Fin 8), ¬ ∃ u v : Fin 4 → Fin 9 → ℂ,
    OrdinaryCompletion m c u v

/-- A chart functional represented by its 81 complex coefficients. -/
def chartValue (ell X : Mat) : ℂ := ∑ i : Fin 9, ∑ j : Fin 9, ell i j * X i j

/-- Differences X1-X0, X2-X0, X3-X0 in the common normalized external fiber. -/
def difference (u v : Fin 4 → Fin 9 → ℂ) (t : Fin 3) : Mat :=
  point u v t.succ - point u v 0

/-- Explicit chart, fiber, independence, and actual completion conditions.
The chart annihilates S and takes value 1 on each X, so X ∉ S automatically.
Fiber membership is modulo S, independence is modulo C (not modulo S).
No determinant in one arbitrarily chosen residue basis is substituted. -/
def NormalizedFiberCompletion (m : Fin 3) (c : Fin 8)
    (ell : Mat) (u v : Fin 4 → Fin 9 → ℂ) : Prop :=
  (∀ a : Fin 13, chartValue ell (coreDirection m c a) = 0) ∧
  (∀ k : Fin 9, chartValue ell (slice m k) = 0) ∧
  (∀ t : Fin 4, chartValue ell (point u v t) = 1) ∧
  (∀ t : Fin 3, difference u v t ∈ fixedSpace m c) ∧
  (∀ lam : Fin 3 → ℂ,
    (∑ t : Fin 3, lam t • difference u v t) ∈ coreSpace m c →
      ∀ t : Fin 3, lam t = 0) ∧
  OrdinaryCompletion m c u v

/-- OPEN: restricted normalized incidence nonexistence. Not an asserted theorem,
and not claimed formally equivalent to `ordinaryFourPointTarget` here. -/
def normalizedFiberTarget : Prop :=
  ∀ (m : Fin 3) (c : Fin 8), ¬ ∃ (ell : Mat) (u v : Fin 4 → Fin 9 → ℂ),
    NormalizedFiberCompletion m c ell u v

/-- Only the direct logical implication; this does not prove either open target. -/
theorem normalizedFiberTarget_of_ordinary (h : ordinaryFourPointTarget) :
    normalizedFiberTarget := by
  intro m c ⟨ell, u, v, hsys⟩
  exact h m c ⟨u, v, hsys.2.2.2.2.2⟩

end

/-! Kernel-checked data-shape and convention regressions. Exhaustive data
classification is checked by the external audit, not by these examples. -/
example : ∀ (m : Fin 3) (c : Fin 8), Function.Injective (retainedGates m c) := by decide
example (g : Fin 18) (i j : Fin 9) : directionInt 0 g i j =
    LadermanNineGate.sourceB (g.castLE (by decide)) i *
      LadermanNineGate.sourceC (g.castLE (by decide)) j := rfl
example (g : Fin 18) (i j : Fin 9) : directionInt 1 g i j =
    LadermanNineGate.sourceA (g.castLE (by decide)) i *
      LadermanNineGate.sourceC (g.castLE (by decide)) j := rfl
example (g : Fin 18) (i j : Fin 9) : directionInt 2 g i j =
    LadermanNineGate.sourceA (g.castLE (by decide)) i *
      LadermanNineGate.sourceB (g.castLE (by decide)) j := rfl
example : retainedGates 0 0 0 = 0 := rfl
example : retainedGates 2 0 0 = 5 := rfl
example : retainedGates 2 7 12 = 17 := rfl
example : directionInt 0 0 4 1 = -1 := by decide
example : directionInt 1 0 0 1 = 1 := by decide
example : directionInt 2 0 0 4 = -1 := by decide
example : sliceInt 0 0 0 0 = 1 := by decide

end BilinearComplexity.LadermanFourPoint
