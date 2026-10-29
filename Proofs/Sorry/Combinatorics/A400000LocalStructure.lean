import Sorry.Combinatorics.A400000ResearchInterface

/-!
# A400000 local structure: retained research, not new production proofs

All indices in declarations are zero-based. `term 0 = a_1 = 0`; a seeded word
has seed at index 0 and excludes it from its cost. Weak geometric visibility
includes collinearities. The namespaces below use the production `Visible`,
`count`, `nextHeight`, `term`, and the shared `edgeOf` / `ExactHistory` contracts.

Evidence ledger (session 01a175cf-eeff-7de7-92c0-2b67c70a3fe2):
* Transport / half-open strip / no-AP: IqthzeW seq32,39,114; complete prose
  proof; historical canonical checks through 3000, direct thresholds n<200.
* Capped quotient / updates / bounds: avlWtzF seq29,36,47; independent review
  LvoFSWi seq16. Complete prose proof; finite checking ranges stated below.
* Seven outputs / D register: avlWtzF seq52,68,80, lead reconstruction
  IqthzeW seq102, reviewer LvoFSWi seq16. Prose proof plus bounded witnesses.
* Forward records and interval obstruction: qhcCpNO seq39,61,70. Exact finite
  computation with a literal-predicate cross-check in the generator, NOT a
  separately authored second Hall-cut checker.
* Horizontal correction: zcRHKNG seq95, LtZLnze seq54; canonical refutation
  TFmtJgc seq76, cNAlsRY seq91,93,101, zVkOnfs seq173. Historical independent
  original-predicate checker PASS through all 1245 endpoints / 3435 lower
  trials. Full localized Hall checking of a different H=31 witness must NOT
  be attributed to this H=0 witness.
* Arbitrary-prehistory turnover: IqthzeW seq73,76,114. Analytical family;
  historical all-trial checks m=2..100, independent original predicate m<=20.
* Rank dual: c4_rank_window_cost handoff, main418,425. Algebraic/prose
  identities, not an additional production theorem.

Every capitalized declaration of type `Prop` below is a named mathematical
statement awaiting kernel formalization, even when its prose proof is complete.
No such definition is a proof, an axiom, or an assumption imported by production.
The finite data are retained here so ephemeral artifact paths are supplementary.
This module proves neither the global mean bound nor any escape-height budget.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Candidates.A400000Research.LocalStructure

open Candidates.A400000GreedyVisibility

/-- Prefix for an arbitrary indexed nonnegative terrain. -/
def terrainPrefix (x : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map x

/-- Full least choice, stronger than selected equality and unit lowering. -/
def FullLeastAt (x : ℕ → ℕ) (n : ℕ) : Prop :=
  x n = nextHeight (terrainPrefix x n)

/-- Nonnegative integer activation, including the empty intermediate range
(adjacent source threshold zero). Cast to signed/rational BEFORE subtraction. -/
noncomputable def activationThreshold (l : List ℕ) (j : ℕ) : ℕ := by
  classical
  exact ((Finset.range l.length).filter (fun k => j < k)).sup fun k =>
    (⌈(((l.length : ℚ) - j) * (l.getD k 0 : ℚ) -
      ((l.length : ℚ) - k) * (l.getD j 0 : ℚ)) / ((k : ℚ) - j)⌉ : ℤ).toNat

/-- Geometry alone; neither source history nor observer height must be greedy. -/
def ActivationSpecification : Prop :=
  ∀ (l : List ℕ) (j h : ℕ), j < l.length →
    (Visible l h j ↔ activationThreshold l j ≤ h)

/-- Two-time transport requires only old visibility, not old leastness. -/
def TwoTimeThresholdTransport : Prop :=
  ∀ (x : ℕ → ℕ) (n j : ℕ), j < n → edgeOf x j n →
    (activationThreshold (terrainPrefix x (n + 1)) j : ℤ) =
      max 0 ((x n : ℤ) +
        ⌈((x n : ℚ) - (x j : ℚ)) / ((n : ℚ) - j)⌉)

/-- No threshold occurs at the positive next least choice. -/
def NoThresholdAtLeastChoice : Prop :=
  ∀ (x : ℕ → ℕ) (n : ℕ), FullLeastAt x (n + 1) → 0 < x (n + 1) →
    ∀ j < n + 1, activationThreshold (terrainPrefix x (n + 1)) j ≠ x (n + 1)

/-- Exact overlap; the correction `A-B+1` is signed, not Nat subtraction. -/
def TwoTimeOverlap : Prop :=
  ∀ (x : ℕ → ℕ) (n j : ℕ), edgeOf x j n →
    FullLeastAt x (n + 1) → 0 < x (n + 1) →
    (edgeOf x j (n + 1) ↔
      (x n : ℤ) + ((x n : ℤ) - (x (n + 1) : ℤ) + 1) *
        ((n : ℤ) - j) ≤ (x j : ℤ))

/-- Lower endpoint INCLUDED, upper endpoint EXCLUDED. -/
def HalfOpenStripExclusion : Prop :=
  ∀ (x : ℕ → ℕ) (n j : ℕ), edgeOf x j n →
    FullLeastAt x (n + 1) → 0 < x (n + 1) →
    ¬ ((x n : ℤ) + ((x n : ℤ) - (x (n + 1) : ℤ)) *
          ((n : ℤ) - j) ≤ (x j : ℤ) ∧
       (x j : ℤ) < (x n : ℤ) + ((x n : ℤ) - (x (n + 1) : ℤ) + 1) *
          ((n : ℤ) - j))

/-- The root exception is handled by n>0; next choice must be positive. -/
def NoConsecutiveThreeTermAP : Prop :=
  ∀ (x : ℕ → ℕ) (n : ℕ), 0 < n → FullLeastAt x (n + 1) →
    0 < x (n + 1) → (x (n - 1) : ℤ) + x (n + 1) ≠ 2 * (x n : ℤ)

/- Prose proof: old visibility bounds every old source-to-intermediate slope by
(A-x_j)/(n-j). At the next observer the newly inserted point n attains that
maximum, so extrapolating its chord gives the ceiling formula. Full leastness
at B>0 gives F(B-1)=F(B)=B; hence no activation equals B. Old visibility at
next time is therefore equivalent to threshold <=B-1, giving the overlap and
the forbidden half-open integer strip. Apply this to the always-visible source
n-1: an arithmetic progression would give threshold B exactly. Checking only
selected equality would not justify removing the B threshold. -/

/-- Entries retain original positions (hence ages), never compressed adjacency. -/
def RetainedAtCap (l : List ℕ) (H j : ℕ) : Prop :=
  j < l.length ∧
    ((H < l.getD j 0 ∧ ∀ k, j < k → k < l.length → l.getD k 0 < l.getD j 0) ∨
     (l.getD j 0 = H ∧ ∀ k, j < k → k < l.length → l.getD k 0 ≤ H) ∨
     (l.getD j 0 < H ∧ ∀ k, j < k → k < l.length → l.getD k 0 < H))

noncomputable def capKernel (l : List ℕ) (H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range l.length).filter (RetainedAtCap l H)

/-- Weak suffix records of retained slopes (height-h)/age. -/
def CappedVisible (l : List ℕ) (H h j : ℕ) : Prop :=
  j ∈ capKernel l H ∧ ∀ k ∈ capKernel l H, j < k →
    ((l.getD k 0 : ℚ) - h) / ((l.length : ℚ) - k) ≤
      ((l.getD j 0 : ℚ) - h) / ((l.length : ℚ) - j)

/-- Universal quotient for every finite terrain, not merely generated prefixes. -/
def CapQuotientExact : Prop :=
  ∀ (l : List ℕ) (H h j : ℕ), h ≤ H →
    (Visible l h j ↔ CappedVisible l H h j)

/-- Exact updates for an arbitrary SUPPLIED append; old indices retain their
positions, which is equivalent to increasing all old ages by one. -/
def CapAppendUpdates : Prop :=
  ∀ (l : List ℕ) (H x j : ℕ), j < l.length →
    (RetainedAtCap (l ++ [x]) H j ↔
      RetainedAtCap l H j ∧
        (if x < H then True else if x = H then H ≤ l.getD j 0
          else x < l.getD j 0))

/-- New symbol is always retained, in all three cases. -/
def CapAppendLast : Prop :=
  ∀ (l : List ℕ) (H x : ℕ), RetainedAtCap (l ++ [x]) H l.length

/- Prose proof of quotient: omitted j has a later retained strict slope
 dominator for every h<=H. For x_j>H use the rightmost suffix maximum (an equal
 numerator with smaller positive denominator strictly dominates); at x_j=H use
 a later strictly greater maximum; below H use a later >=H maximum. If omitted
 j blocked a retained source, its retained dominator blocks it too. Thus no
 false retained visibility is introduced, including ties. The three updates
 follow directly from suffix maxima/tail: x<H keep all; x=H discard only old
 low tail; x>H keep old heights STRICTLY >x, removing ties as well.

These are supplied-continuation future equivalences for capped trial answers,
NOT full greedy future equivalence. One cap only finds a least choice <=H or
certifies escape. It cannot determine that unbounded escape height. A lossless
archive (e.g. the rightmost-maximum Cartesian word tree, heights AND subtree
sizes, equal maxima to the left) reconstructs higher caps, but stores all data
and is not a bounded-state claim. Cross-cap amortization remains open. -/

/-- Each appended term is the actual least choice from its full prehistory. -/
def FullLeastContinuation (l w : List ℕ) : Prop :=
  ∀ t < w.length, w.getD t 0 = nextHeight (l ++ w.take t)

/-- Selected equality alone, used only in the coarser boundary hierarchy. -/
def SelfconsistentContinuation (l w : List ℕ) : Prop :=
  ∀ t < w.length, count (l ++ w.take t) (w.getD t 0) = w.getD t 0

def boundaryLengthBound : ℕ → ℕ
  | 0 => 0
  | H + 1 => (H + 1) * (boundaryLengthBound H + 1)

def boundarySumBound : ℕ → ℕ
  | 0 => 0
  | H + 1 => (H + 1) * (boundarySumBound H + (H + 1))

/-- Length and sum are independent bounds, not a mean<=2 assertion. -/
def SelfconsistentBoundaryBounds : Prop :=
  ∀ (l w : List ℕ) (H : ℕ), l ≠ [] → H < l.getLast! →
    SelfconsistentContinuation l w → (∀ v ∈ w, 0 < v ∧ v ≤ H) →
    w.length ≤ boundaryLengthBound H ∧ w.sum ≤ boundarySumBound H

def BoundaryBoundClosedForms : Prop :=
  ∀ H : ℕ,
    (boundaryLengthBound H : ℚ) = (Nat.factorial H : ℚ) *
      ∑ r ∈ Finset.range H, (1 : ℚ) / (Nat.factorial r : ℚ) ∧
    (boundarySumBound H : ℤ) = 2 * (boundaryLengthBound H : ℤ) - H

/-- Size bounds apply to actual prefixes, NOT arbitrary unchosen seeds. -/
def CanonicalCapSize : Prop :=
  ∀ N H M : ℕ, 1 ≤ H → H ≤ M → (∀ j < N, term j ≤ M) →
    (∃ j < N, term j = M) →
    (capKernel (terrainPrefix term N) H).card ≤ M + 1 + boundaryLengthBound (H - 1) ∧
    (H < M → (capKernel (terrainPrefix term N) H).card ≤ M + boundaryLengthBound (H - 1))

/- Boundary hierarchy sketch: at the last H, all earlier H occurrences and the
>H boundary are visible, so there are <=H copies of H. If exactly H>=2 copies
occur, the last two must be adjacent, or the immediate predecessor adds a source.
Split into lower blocks: at most H nonempty gaps, each preceded by >H-1. Induct
for B_H=H(B_(H-1)+1), C_H=H(C_(H-1)+H). H=1 is separate. Values:
(H,B,C)=(1,1,1),(2,4,6),(3,15,27),(4,64,124),(5,325,645).
For actual max M, strict >H spine has <=M-H points. Retained weak-H ties number
<=H if M>H, <=H+1 if M=H; the low tail has <=B_(H-1) points. This is a bound on
RETAINED ties, not on all historical occurrences of H. Arbitrary seed ties or
unchosen low tails invalidate a general seeded size extension.

Historical quotient audit: exact first80, caps0..12, supplied appends0..14;
all 5461 words over 0..3 of length<=6, caps/appends0..4. Original quantified
integer visibility was used. Additional supplied-first1000 block observations
were not independent regeneration by the quotient lane. -/

def sevenLowWords : List (List ℕ) := [[], [1], [2], [1,2], [1,2,1], [1,2,2], [1,2,2,1]]
def highBoundaryLowWords : List (List ℕ) := [[], [1], [2], [1,2], [1,2,2]]

def SevenWordSoundness : Prop :=
  ∀ (l w : List ℕ), l ≠ [] → 2 < l.getLast! →
    FullLeastContinuation l w → (∀ v ∈ w, v ≤ 2) →
    2 < nextHeight (l ++ w) → w ∈ sevenLowWords

/-- Sharpness is existential over arbitrary nonnegative seed continuations,
not completeness for every fixed high spine. -/
def SevenWordOutputSharpness : Prop :=
  ∀ w ∈ sevenLowWords, ∃ l : List ℕ, l ≠ [] ∧ 2 < l.getLast! ∧
    FullLeastContinuation l w ∧ 2 < nextHeight (l ++ w)

def NoHighTwoLow : Prop :=
  ∀ l : List ℕ, l ≠ [] → 3 ≤ l.getLast! → nextHeight l = 2 →
    3 ≤ nextHeight (l ++ [2])

/-- Initial high spine at observer l.length; after t low appends old age is
l.length-j+t. In particular the final boundary has initial age 1. -/
noncomputable def highSpine (l : List ℕ) : Finset ℕ := by
  classical
  exact (capKernel l 2).filter (fun j => 2 < l.getD j 0)

noncomputable def timeRegisterD (l : List ℕ) : ℤ := by
  classical
  exact Int.ofNat ((highSpine l).sup fun j =>
    ((l.getD j 0 : ℤ) - ((l.length : ℤ) - j)).toNat)

/-- Exact trial-one register; boundary ensures max(b-age)>=B-1>=2, so the
zero default / toNat clipping in `timeRegisterD` does not change that maximum. -/
def TimeRegisterOneCriterion : Prop :=
  ∀ (l w : List ℕ), l ≠ [] → 2 < l.getLast! →
    FullLeastContinuation l w → (∀ v ∈ w, v ≤ 2) →
    w ≠ [] → w.getLast! = 2 →
    (nextHeight (l ++ w) = 1 ↔ timeRegisterD l ≤ (w.length : ℤ))

def RegisterWordRestrictions : Prop :=
  ∀ (l w : List ℕ), l ≠ [] → 2 < l.getLast! →
    FullLeastContinuation l w →
    (w = [1,2,1] → timeRegisterD l = 2) ∧
    (w = [1,2,2,1] → timeRegisterD l = 3)

def BoundaryFiveRefinement : Prop :=
  ∀ (l w : List ℕ), l ≠ [] → 5 ≤ l.getLast! →
    FullLeastContinuation l w → (∀ v ∈ w, v ≤ 2) →
    2 < nextHeight (l ++ w) →
    w ∈ highBoundaryLowWords ∧ w.length ≤ 3 ∧ w.sum ≤ 5

/- Grammar proof sketch and sharpness data. Initial strict high spine has
age-height pairs (tau_i,b_i), both strictly decreasing chronologically, last
(1,B). For i<k and elapsed low time t,
 (b_i-h)/(tau_i+t)>=(b_k-h)/(tau_k+t)
 iff (b_i-b_k)t >= (b_k-h)tau_i-(b_i-h)tau_k.
At h=2 all high numerators are positive, low slopes <=0. Each high source's
visibility is an upper ray in t; their count f_2(t) never decreases. If the
first choice after B>=3 is 2, f_2(0)=2, so the following trial 2 sees >=3
sources. Trial 1 sees boundary B across 2 since 4<=B+1, and the predecessor;
trial 0 always sees the predecessor. This proves [>=3,2,<=2] impossible.
The selfconsistency hierarchy gives the ten-word relaxation
 empty,1,2,12,21,121,22,122,221,1221;
remove precisely words starting in 2 of length >=2 to obtain seven outputs.
After a low word ending 2, trial 1 sees only that last 2 iff every high slope
(b_i-1)/(tau_i+t) is STRICTLY <1, equivalently t>=D=max(b_i-tau_i).
Hence 121 needs D=2, 1221 needs D=3, B>=4 excludes 121 and B>=5 excludes both.

Actual ONE-based boundary : B : word : D : escape (first80 regenerated):
 8:3:121:2:3; 16:10:122:9:3; 20:3:1:5:3;
 24:4:12:3:4; 27:4:1221:3:10; 52:3:2:6:3.
The empty output is NOT claimed canonical: arbitrary seed [0,30,24,1,1]
chooses 3 then 3; after the first 3 the boundary state has D=25 and empty low
word. Every lower trial and the selected trial of those two 3s was checked.
Seven outputs are sound; these witnesses establish output-language sharpness
over arbitrary seed continuations, NOT legality of each output at every spine.
The supplied first1000 had 329 completed blocks: 121:2,122:82,1:118,12:39,
1221:42,2:46,empty:0. Only first80 were regenerated by this lane (a separate
local-forbidden checker reported all-trial original-predicate through1000).
None of this pays for heights of >2 escapes or proves a density theorem. -/

/-- Complete canonical collision words, not just the common compressed state. -/
def compressionPrefix31 : List ℕ :=
  [0,1,1,2,1,2,1,3,1,2,1,3,1,2,1,10,1,2,2,3,1,3,1,4,1,2,4,1,2,2,1]
def compressionPrefix47 : List ℕ :=
  compressionPrefix31 ++ [10,1,2,2,3,1,3,1,4,1,2,4,1,2,2,1]
def collisionStrictState : List (ℕ × ℕ) := [(16,10),(5,4),(2,2),(1,1)]
def collisionLast15 : List ℕ := [1,2,2,3,1,3,1,4,1,2,4,1,2,2,1]
def collisionCounts31 : List ℕ := [2,3,5,5,6,7,8,8,9,10,10]
def collisionCounts47 : List ℕ := [2,3,5,5,6,7,8,8,9,10,11,11]

/-- State consists of exact age-height pairs, chronological order. -/
def strictRecordState (l : List ℕ) : List (ℕ × ℕ) :=
  ((List.range l.length).filter fun j =>
    ((List.range l.length).filter (fun k => j < k)).all
      (fun k => l.getD k 0 < l.getD j 0)).map fun j => (l.length - j, l.getD j 0)

/-- Historical finite claim to formalize; complete words and every smaller count
are supplied above. In particular the failure is actual-orbit, not arbitrary seed. -/
def StrictRecordCompressionCollision : Prop :=
  compressionPrefix31 = terrainPrefix term 31 ∧
  compressionPrefix47 = terrainPrefix term 47 ∧
  strictRecordState compressionPrefix31 = collisionStrictState ∧
  strictRecordState compressionPrefix47 = collisionStrictState ∧
  compressionPrefix31.drop 16 = collisionLast15 ∧
  compressionPrefix47.drop 32 = collisionLast15 ∧
  (∀ h ≤ 10, count compressionPrefix31 h = collisionCounts31.getD h 0) ∧
  (∀ h ≤ 11, count compressionPrefix47 h = collisionCounts47.getD h 0) ∧
  nextHeight compressionPrefix31 = 10 ∧ nextHeight compressionPrefix47 = 11

/-- Age-height serialization, needed for comparing histories of different lengths. -/
noncomputable def cappedState (l : List ℕ) (H : ℕ) : List (ℕ × ℕ) := by
  classical
  exact ((List.range l.length).filter (fun j => RetainedAtCap l H j)).map
    (fun j => (l.length - j, l.getD j 0))

/-- Supplied-word future equivalence for capped trial COUNTS. It does not assert
that greedy continuations use the same supplied word after an escape. -/
def CapSuppliedFutureEquivalence : Prop :=
  ∀ (l₁ l₂ : List ℕ) (H : ℕ), cappedState l₁ H = cappedState l₂ H →
    ∀ (w : List ℕ) (h : ℕ), h ≤ H → count (l₁ ++ w) h = count (l₂ ++ w) h

/-- Exact finite response semantics: identify a low choice or certify escape. -/
def CapLowChoiceOrEscape : Prop :=
  ∀ (l₁ l₂ : List ℕ) (H : ℕ), cappedState l₁ H = cappedState l₂ H →
    (nextHeight l₁ ≤ H → nextHeight l₂ = nextHeight l₁) ∧
    (H < nextHeight l₁ → H < nextHeight l₂)

/-- Explicit failed higher-cap shortcut, using the complete collision words.
A lossless archive, not this fixed cap alone, must supply the escape height. -/
def CapTwoEscapeHeightCounterexample : Prop :=
  cappedState compressionPrefix31 2 = cappedState compressionPrefix47 2 ∧
  nextHeight compressionPrefix31 = 10 ∧ nextHeight compressionPrefix47 = 11

/- At trial10 the one-based source16 (older tied height10) is visible after47,
whereas no corresponding older tie exists after31. Strict records discarded it:
cap10 states have a common age16 height10 plus the common low tail, but after47
also retain age32 height10. Counts above exclude EVERY smaller trial and show
the distinct least choices. This refutes the specific strict-spine+last15
interface. It is not a proof that every arbitrary window length fails. -/

/-- Signed rational slope, with denominators used only when i<k. -/
def forwardSlope (x : ℕ → ℕ) (i k : ℕ) : ℚ :=
  ((x k : ℚ) - (x i : ℚ)) / ((k : ℚ) - i)

def StrictForwardRecord (x : ℕ → ℕ) (i n : ℕ) : Prop :=
  i < n ∧ ∀ k, i < k → k < n → forwardSlope x i k < forwardSlope x i n

/-- Full historical leastness gives unit clearance, not just a positive gap. -/
def ForwardRecordCharacterization : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → ∀ i n : ℕ,
    (edgeOf x i n ↔ StrictForwardRecord x i n) ∧
    (edgeOf x i n → ∀ k, i < k → k < n →
      forwardSlope x i k ≤ forwardSlope x i n - 1 / ((n : ℚ) - i))

noncomputable def recordEndpoints (x : ℕ → ℕ) (i N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (edgeOf x i)
noncomputable def recordCount (x : ℕ → ℕ) (i N : ℕ) : ℕ :=
  (recordEndpoints x i N).card

/-- Only endpoint order and selected clearance are needed; consecutive source
records telescope with reciprocal-distance increments. -/
def ForwardRecordIncrements : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → ∀ (i : ℕ) (es : List ℕ),
    es.Pairwise (· < ·) → (∀ n ∈ es, edgeOf x i n) →
    ∀ q, q + 1 < es.length →
      1 / ((es.getD (q + 1) 0 : ℚ) - i) ≤
        forwardSlope x i (es.getD (q + 1) 0) - forwardSlope x i (es.getD q 0)

def ForwardRecordTelescoping : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → ∀ (i : ℕ) (es : List ℕ),
    es.Pairwise (· < ·) → (∀ n ∈ es, edgeOf x i n) → es ≠ [] →
    (∑ q ∈ Finset.range (es.length - 1),
      1 / ((es.getD (q + 1) 0 : ℚ) - i)) ≤
      forwardSlope x i es.getLast! - forwardSlope x i (es.getD 0 0)

/-- Requires x0=0 because the root has no incoming edges. -/
def EdgeRecordMass : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → x 0 = 0 → ∀ N,
    (∑ n ∈ Finset.range N, x n) = ∑ i ∈ Finset.range N, recordCount x i N

/- Summing the telescoping inequalities over sources gives sum_i sum_(q>=2)
1/(n_(i,q)-i) <= sum_i(last slope-first slope), omitting sources without
records. This is a WEIGHTED resource, not an unweighted edge budget. The
terminal-minus-aging identity for the cumulative maximum slopes is retained
in the companion SpikeHistory module. Neither representation licenses dropping
reciprocal distances, a signed terminal term, or an aging correction. -/

/-- All data in this certificate use zero-based horizon N=2000, interval
(1196,1229]. Triples are (source, endpoint, one-based record rank). -/
def intervalObstructionDemands : List (ℕ × ℕ × ℕ) :=
  [(1197,1201,4),(1197,1203,5),(1197,1205,6),(1197,1208,7),(1197,1213,8),
   (1201,1213,4),(1205,1213,4),(1208,1213,4),
   (1213,1217,4),(1213,1218,5),(1213,1219,6),(1213,1221,7),(1213,1224,8),
   (1213,1229,9),(1217,1229,4),(1221,1229,4),(1224,1229,4)]
def intervalObstructionSlots : List (ℕ × ℕ) :=
  [(1198,1),(1200,1),(1202,1),(1204,2),(1207,1),(1211,1),(1212,2),
   (1214,1),(1216,1),(1218,1),(1220,1),(1223,1),(1228,2)]

/-- Pure arithmetic on retained data; NOT a check that it is canonical data. -/
theorem intervalObstruction_arithmetic :
    intervalObstructionDemands.length = 17 ∧
    (intervalObstructionSlots.map Prod.snd).sum = 16 := by decide

noncomputable def recordRank (x : ℕ → ℕ) (i n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter (edgeOf x i)).card

def IntervalObstructionCanonicalData : Prop :=
  (∀ d ∈ intervalObstructionDemands,
    edgeOf term d.1 d.2.1 ∧ recordRank term d.1 d.2.1 = d.2.2 ∧
    4 ≤ d.2.2 ∧ 1196 ≤ d.1 ∧ d.1 < d.2.1 ∧ d.2.1 ≤ 1229) ∧
  (∀ k, 1196 < k → k ≤ 1229 →
    3 - recordCount term k 2000 =
      ((intervalObstructionSlots.filter (fun p => p.1 = k)).map Prod.snd).sum)

/- Invalid injection: each record rank>=4 from i to n would use a unit slot
at i<k<=n, capacity (3-r_k(2000))_+. All 17 listed complete allowed intervals
lie inside (1196,1229], whose ENTIRE positive slot list above totals16. This
is a Hall failure, not just greedy allocation failure. Reproducible schema:
generate exactly2000 terms with integer all-source/all-intermediate weak
visibility, verify F_n(h)>h for every h<x_n and F_n(x_n)=x_n; maintain each
source's strict rational slope maxima, collect endpoints, then r_i=length.
Retain every q>=4 endpoint whose allowed span lies inside the cut, and EVERY
positive (3-r_k)_+ in the cut. Historical /tmp/hallcert.py used the exact
rational generator /tmp/a400_lattice.py with a literal j/k check at every
lower and chosen trial. No separately authored second Hall-cut checker was
located. This refutes inside-span interval-local payment on the actual orbit,
not global ADT2 or the original average conjecture. -/

/-- Arbitrary-prehistory family, n=2m-1, M=2m+1. Seed coordinates are supplied,
not claimed to obey least choice. Under m>=2 the natural subtractions in the
high branch and its stated seed-index range are nonnegative. -/
def turnoverTerrain (m j : ℕ) : ℕ :=
  if j = 0 then 0 else if j < m - 1 then
    m + (2 * m + 1) * (2 * m - 1 - j) - 1
  else if j = m - 1 then m * (2 * m + 2) else 1

def turnoverSeed (m : ℕ) : List ℕ :=
  (List.range (2 * m - 1)).map (turnoverTerrain m)

def TurnoverFamilyFullLeast : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    nextHeight (turnoverSeed m) = m ∧ nextHeight (turnoverSeed m ++ [m]) = m ∧
    visibleIndices (turnoverSeed m) m = Finset.Ico (m - 1) (2 * m - 1) ∧
    visibleIndices (turnoverSeed m ++ [m]) m =
      Finset.Icc 1 (m - 1) ∪ {2 * m - 1} ∧
    count (turnoverSeed m) 0 = 2 ∧
    (∀ h, 1 ≤ h → h ≤ m → count (turnoverSeed m) h = m) ∧
    (∀ h, h ≤ m → count (turnoverSeed m ++ [m]) h = m)

/- Family proof: at old time n, the blocker m-1 dominates all earlier highs;
at h=0 only it and the final1 are visible, and for 1<=h<=m every tail1 plus
blocker is visible. At next time n+1, appended m hides all tail1s; all m-2
old highs and blocker are visible. For high distance d>m the next slope is
M+(m-1-h-M)/(d+1), while blocker slope is M+(m-h-M)/(m+1).
The nearest old high d=m+1 dominates blocker iff M+h>=2m+1, true for M=2m+1;
blocker dominates appended source slope m-h. At old time its slope
M+(m-h)/m dominates M+(m-1-h)/d. These comparisons give precisely the listed
source sets with equality retained. All smaller trials are explicitly excluded.
For m=5: [0,92,81,70,60,1,1,1,1] ->5,5, old sources {4,5,6,7,8}, next
{1,2,3,4,9}. One retained source, m-2 newly visible OLD sources, and the new
adjacent source. Thus no bounded new-per-retained turnover charge can follow
from two full least steps alone. Earlier terrain need not be least, so this
is NOT canonical and NOT a single-seed greedy-history counterexample.
Historical checks: all h=0..m for m=2..100, independently literal j/k m<=20.
A related canonical claim new<=retained+1 already fails on one-based15->16:
A=1,B=10, zero-based retained {13}, newly visible old {1,3,5,7,8,9,11,12}.
Random seed success on nonincreases was superseded by this analytical family;
actual first3000 surviving the nonincrease test is only bounded evidence. -/

/-- Strict horizontal visibility, with adjacent edges included vacuously. -/
def HorizontalEdge (x : ℕ → ℕ) (i t : ℕ) : Prop :=
  i < t ∧ ∀ k, i < k → k < t → x k < min (x i) (x t)

noncomputable def horizontalEdges (x : ℕ → ℕ) (L : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter
    (fun p => HorizontalEdge x p.1 p.2)
noncomputable def selectedTerrainEdges (x : ℕ → ℕ) (L : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter
    (fun p => edgeOf x p.1 p.2)
noncomputable def nonhorizontalEdges (x : ℕ → ℕ) (L : ℕ) : Finset (ℕ × ℕ) :=
  selectedTerrainEdges x L \ horizontalEdges x L

/-- Universal terrain geometry; no historical leastness used. -/
def HorizontalGeometry : Prop :=
  ∀ (x : ℕ → ℕ) (L : ℕ),
    horizontalEdges x L ⊆ selectedTerrainEdges x L ∧
    (1 ≤ L → (horizontalEdges x L).card ≤ 2 * L - 1) ∧
    (∀ i t j u, HorizontalEdge x i t → HorizontalEdge x j u →
      ¬ (i < j ∧ j < t ∧ t < u))

/-- Top-first strictly decreasing stack; equal survivor is removed only AFTER
its horizontal edge has been counted. Heights suffice for the three counters. -/
structure HorizontalStack where
  heights : List ℕ
  strictRecords : ℕ
  equalReplacements : ℕ
  deriving Inhabited

def horizontalStackStep (s : HorizontalStack) (h : ℕ) : HorizontalStack :=
  let rem := s.heights.dropWhile (fun v => v < h)
  match rem with
  | [] => ⟨[h], s.strictRecords + 1, s.equalReplacements⟩
  | v :: vs =>
      if v = h then ⟨h :: vs, s.strictRecords, s.equalReplacements + 1⟩
      else ⟨h :: rem, s.strictRecords, s.equalReplacements⟩

def horizontalStack (x : ℕ → ℕ) (L : ℕ) : HorizontalStack :=
  ((List.range L).map (fun t => x (t + 1))).foldl horizontalStackStep ⟨[x 0],0,0⟩

/-- Exact corrected identity, also at L=0. All subtraction is signed. -/
def HorizontalStackIdentity : Prop :=
  ∀ (x : ℕ → ℕ) (L : ℕ),
    ((horizontalEdges x L).card : ℤ) = 2 * (L : ℤ) + 1 -
      ((horizontalStack x L).heights.length : ℤ) -
      (horizontalStack x L).strictRecords - (horizontalStack x L).equalReplacements

/-- Original seeded budget, equivalent to a relaxed complement allowance;
not the refuted stronger |N|<=L+H. Exact history suffices; seed unrestricted. -/
def CorrectedHorizontalAllowance : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → ∀ L,
    ((∑ t ∈ Finset.range L, x (t + 1)) ≤ 3 * L + x 0 ↔
      ((nonhorizontalEdges x L).card : ℤ) ≤ (L : ℤ) + x 0 - 1 +
        (horizontalStack x L).heights.length +
        (horizontalStack x L).strictRecords + (horizontalStack x L).equalReplacements)

/-- Historically independently checked canonical refutation and its corrected
allowance. L=1245 is a SEEDED length, i.e. 1246 vertices, not canonical N=1245. -/
def HorizontalCanonicalRefutationData : Prop :=
  (∑ t ∈ Finset.range 1245, term (t + 1)) = 3435 ∧
  (horizontalEdges term 1245).card = 2161 ∧
  (nonhorizontalEdges term 1245).card = 1274 ∧
  (nonhorizontalEdges term 1244).card = 1170 ∧
  (∀ L < 1245, (nonhorizontalEdges term L).card ≤ L) ∧
  (horizontalStack term 1245).heights.length = 1 ∧
  (horizontalStack term 1245).strictRecords = 9 ∧
  (horizontalStack term 1245).equalReplacements = 320

/- Horizontal proof and supersession. Horizontal edges lie below their straight
chords, so J is contained in weak visibility E on EVERY terrain. If horizontal
edges cross, each inner endpoint must be strictly below the other, impossible.
The stack counts one edge for each strict-lower pop and one for a surviving
blocker; an equal survivor must be counted before replacement. The resulting
|J|=2L+1-s-r-e corrects the earlier skeleton allowance. Selected equality gives
S_L=|E|=|J|+|N|; the displayed corrected budget is purely an equivalence, NOT
an estimate for N. The earlier synthesis proposing |N|<=L+H is superseded.

Complete large-witness checking schema: regenerate x0=0 for 1245 insertions;
for every trial h from0 through chosen x_t evaluate ALL source identities with
integer cross-products and ALL intervening k, not just a hull subset. Check
F_t(h)>h for h<x_t, equality at x_t. Independently enumerate the horizontal
strict predicate and E\J, compare complete identities, accumulate EVERY prefix,
and run DSU on N ordered by (t,i), retaining edges that join different components.
Include all1246 vertices, including isolates. Historical independent checker
returned PASS over1245 endpoints/3435 lower trials. The finite data are fully
reconstructible from this schema and the production sequence, without storing
an ephemeral edge file as a mathematical dependency.

At H=0,L=1245: S3435,J2161,N1274; ascending/descending N-counts874/400;
s=1,r=9,e=320. Corrected allowance1574, so original budget margin300. DSU
components C294, forest952, cycle rank beta=1274-1246+294=322. Proposed
recipients (nonroot components plus seed slots) C-1+H=293. Even unrestricted
assignment has deficit29. For ANY forest, beta-(C-1+H)=|N|-L-H, so no change of
forest repairs this aggregate cycle-to-component proposal. This is not a full
localized-cycle eligibility check, nor a counterexample to the original budget.
The old provisional-H0 label is superseded by the independent PASS. A different
H31,L414 witness had complete localized Hall checking; do not conflate coverage.
-/

/-- Exact lower-trial occupancy allocation. Its values are fractional and may
exceed one per edge or cumulatively per source; no unit capacity is imposed. -/
noncomputable def occupationWeight (x : ℕ → ℕ) (j t : ℕ) : ℚ :=
  ∑ h ∈ Finset.Ico (activationThreshold (terrainPrefix x t) j) (x t),
    1 / (count (terrainPrefix x t) h : ℚ)

/-- Any tie order in nondecreasing integer activation order. -/
def ActivationOrdered (x : ℕ → ℕ) (n : ℕ) (es : List ℕ) : Prop :=
  es.Perm (visibleIndices (terrainPrefix x n) (x n)).toList ∧
  es.Pairwise (fun i j => activationThreshold (terrainPrefix x n) i ≤
    activationThreshold (terrainPrefix x n) j)

/-- Zero-based rank r corresponds to mathematical rank r+1. -/
def RankThresholdAndSlack : Prop :=
  ∀ (x : ℕ → ℕ) (n : ℕ), FullLeastAt x n → 0 < x n →
    ∀ es : List ℕ, ActivationOrdered x n es →
    (es.length = x n ∧
      (∀ r < es.length, activationThreshold (terrainPrefix x n) (es.getD r 0) ≤ r) ∧
      (∑ h ∈ Finset.range (x n),
        ((count (terrainPrefix x n) h : ℤ) - h - 1)) =
      ∑ r ∈ Finset.range es.length,
        ((r : ℤ) - activationThreshold (terrainPrefix x n) (es.getD r 0)))

def OccupationRowMass : Prop :=
  ∀ (x : ℕ → ℕ) (n : ℕ), FullLeastAt x n → 0 < x n →
    (∑ j ∈ Finset.range n, occupationWeight x j n) = (x n : ℚ)

/- Rank-dual proof/limit: each lower trial h<A sees >=h+1 sources, so the
r-th threshold is <=r-1. Double count the pairs (source,lower trial at or
above its activation) to obtain sum_(h<A)(F(h)-h-1)=sum_r(r-1-delta_r).
Each lower trial in the fractional allocation contributes F(h)/F(h)=1;
summing gives total A. It does NOT bound any single weight by1 or cumulative
outgoing source load by1. Endpoint lowering includes all selected sources.

Precise logical countermodel to a rowwise-only proof: at row t>=1 take t
abstract sources, all threshold0, selected height A_t=t. Then F_t(h)=t for
all h>=0, every h<t is excluded, F_t(t)=F_t(t-1)=t, and every sorted threshold
satisfies rank inequality. Yet sum_(t=1..N) A_t=N(N+1)/2. This abstract array
is NOT geometrically realizable terrain with those assigned heights; it
refutes only the inference from rowwise rank/leastness/lowering to a global
linear cost. A cross-time geometric constraint remains indispensable. The
production cubic rank/window theorem is not duplicated or strengthened here.

For completeness the exact spatial-cut dual rewrite is recorded, not closed:
for cut (q,s], current observer n, let I_n(j) be its selected-visibility
indicator, C(q,s)=sum_(q<t<=s)sum_(j<=q)w(j,t),
L_j(s)=sum_(j<t<=s)w(j,t). The proposed credit is
 R(s)=x_q+1-C(q,s)-x_s + sum_(q<j<=s)(3-2 I_n(j)-L_j(s)).
No outgoing-load or cross-cut bound has been proved. Dropping these terms
would silently replace the weighted historical geometry by the false abstract
unit-capacity model. This identity is prose retention, not a proved invariant.
-/

end Candidates.A400000Research.LocalStructure
