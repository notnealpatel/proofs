/-
A400000 fan geometry: research statements, not new proved theorems.

COVERAGE / STATUS LEDGER (every `...Claim` below is a named proposition, NOT
an axiom, theorem, or a proof of its own truth):
* fan-gap localization/partition: complete prose proof, terrain-universal;
* composition, stale-child nonrevival, latest child, static support: complete
  prose proofs, terrain-universal, including weak ties;
* selected unit clearance and reciprocal-age epoch budget: production-backed
  input / prose telescope awaiting formalization, not an unweighted budget;
* real activation thresholds and permanent removal ancestry: audited prose
  geometry; real strict order does not give strict rounded-threshold order;
* persistence transfer: primary-source theorem with selected-state convention
  bridge; strict counts at lower trials are the WRONG recurrence;
* finite source reuse / support-hole witnesses: historical finite evidence,
  not universally quantified conclusions or newly executed certificates.

Provenance: /tmp/adt2_analytic_handoff_01a175cf.txt §§2,8,9,11A;
/tmp/a400000_audit_lane_handoffs_01a175cf.txt, BXkSDTA seq56 §§6,10,13,
ATGcqKf final seq101 as synthesized by that handoff, and the corrected
PvYqCBU seq56/57 literature handoff; /tmp/yah/proofs/A400000_PLAN.md §4.5.
Exact sketches and decisive witness content are retained inline, so ephemeral
artifact paths are supplementary, not the only mathematical specification.

INDEXING: all declarations use the production ZERO-based horizontal indices:
`term t = a_(t+1)`. A horizon N contains indices [0,N); the historical root is
0. Thus the first-gap sentinel is 0 (one-based 1), and a missing next child
has sentinel N (one-based N+1). These are boundaries, not invented fan members.
`edgeOf x j k` always tests the ORIGINAL prefix of length k at height x k.
No compression, history deletion, or restarted recurrence is implicit here.
-/
import Sorry.Combinatorics.A400000ResearchInterface

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility

/-- Arbitrary trial endpoint, using the production weak visibility predicate. -/
def fanVisible (x : ℕ → ℕ) (n h j : ℕ) : Prop :=
  Visible ((List.range n).map x) h j

/-- Geometric source-to-endpoint slope; only used below with a < b. -/
def fanSlope (x : ℕ → ℕ) (a b : ℕ) : ℚ :=
  ((x b : ℚ) - (x a : ℚ)) / ((b : ℚ) - (a : ℚ))

/-- The negative of the production observer-slope orientation. -/
def fanQ (x : ℕ → ℕ) (n h j : ℕ) : ℚ :=
  ((x j : ℚ) - (h : ℚ)) / ((n : ℚ) - (j : ℚ))

/-- Prose algebra (L1): the factor is positive and decreases strictly in k.
The visibility characterization also follows from production
`visible_iff_observerSlope`, with the slope orientation reversed. -/
def fanSlopeAlgebraClaim : Prop :=
  (∀ (x : ℕ → ℕ) n h j, j < n →
    (fanVisible x n h j ↔
      ∀ k, j < k → k < n → fanQ x n h k ≤ fanQ x n h j)) ∧
  (∀ (x : ℕ → ℕ) n h j k, j < k → k < n →
    fanSlope x j k + fanQ x n h j =
      (((n : ℚ) - (k : ℚ)) / ((k : ℚ) - (j : ℚ))) *
        (fanQ x n h k - fanQ x n h j))

noncomputable def fanSources (x : ℕ → ℕ) (n h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fanVisible x n h)

/-- p is an actual preceding fan member, not a sentinel or list position. -/
def fanPrevious (x : ℕ → ℕ) (n h k p : ℕ) : Prop :=
  fanVisible x n h p ∧ p < k ∧
    ∀ t, p < t → t < k → ¬ fanVisible x n h t

/-- The first fan member can itself be root 0. Its sentinel gap is then empty. -/
def fanFirst (x : ℕ → ℕ) (n h k : ℕ) : Prop :=
  fanVisible x n h k ∧ ∀ p, p < k → ¬ fanVisible x n h p

/-- PROSE-PROVED, arbitrary terrain/trial, including ties. If a historical
parent j of visible k is hidden at (n,h), it lies strictly in k's preceding
fan gap. For the first fan member the separate conclusion is 0 < j < k.

Sketch: write q=fanQ. If a preceding fan p exists and j<p, find j<w<k
with q_w>q_j and q_w≥q_k: use p if q_k>q_j, otherwise follow a witness
of nonvisibility of j (it must occur before k). Formula (L1), with its
positive decreasing factor, gives slope(j,w)>slope(j,k), blocking j→k.
j=p is excluded by hiddenness. No leastness, integrality or selfcount is
used. The first case uses nonroot j>0, NOT an assertion that 0 is visible. -/
def fanGapLocalizationClaim : Prop :=
  ∀ (x : ℕ → ℕ) n h j k, 0 < j → fanVisible x n h k →
    edgeOf x j k → ¬ fanVisible x n h j →
    (fanFirst x n h k ∧ 0 < j ∧ j < k) ∨
      ∃ p, fanPrevious x n h k p ∧ p < j ∧ j < k

/-- Literal all-height two-edge support at an arbitrary trial endpoint.
This is not defined via localization or via the unproved frontier claims. -/
def fanTwoStepLow (x : ℕ → ℕ) (n h j : ℕ) : Prop :=
  0 < j ∧ x j < 3 ∧
    (fanVisible x n h j ∨ ∃ k, edgeOf x j k ∧ fanVisible x n h k)

/-- Packet at fan endpoint k: direct low endpoint or historical low parent in
its strict preceding gap. Every use still denotes the SAME physical j. -/
noncomputable def fanPacket (x : ℕ → ℕ) (n h k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j =>
    0 < j ∧ x j < 3 ∧ fanVisible x n h k ∧
      (j = k ∨ (edgeOf x j k ∧
        ((fanFirst x n h k ∧ 0 < j) ∨
          ∃ p, fanPrevious x n h k p ∧ p < j)))

/-- PROSE-PROVED exact disjoint union for one observer. Localization gives
coverage. Direct endpoints do not lie in strict fan gaps. Packets lie in the
pairwise disjoint half-open ranges (previous,k], with first boundary 0;
if the first endpoint is 0 that packet is empty because root is excluded.
This disjointness is ONLY within one observer. Different observers can reuse
j; it is not a global distinct-capacity lower bound. -/
def fanGapPartitionClaim : Prop :=
  ∀ (x : ℕ → ℕ) n h,
    (∀ j, fanTwoStepLow x n h j ↔
      ∃ k ∈ fanSources x n h, j ∈ fanPacket x n h k) ∧
    (∀ k ∈ fanSources x n h, ∀ l ∈ fanSources x n h, k ≠ l →
      Disjoint (fanPacket x n h k) (fanPacket x n h l))

/-- Production already proves this geometry for arbitrary list prefixes:
`consecutive_visible_strict_chord` and `consecutive_visible_take`.
It preserves visibility between retained fan vertices, NOT all-lower-trial
leastness of a restarted/deleted terrain. -/
def fanConsecutiveEdgeClaim : Prop :=
  ∀ (x : ℕ → ℕ) n h p k, fanVisible x n h k →
    fanPrevious x n h k p → edgeOf x p k

/-- PROSE-PROVED weak composition, with equality allowed. The j--n chord
lies above both component chords iff the second slope is at least the first;
otherwise the kink k itself blocks j. No convexity elsewhere is needed. -/
def fanCompositionClaim : Prop :=
  ∀ (x : ℕ → ℕ) j k n, edgeOf x j k → edgeOf x k n →
    (edgeOf x j n ↔ fanSlope x j k ≤ fanSlope x k n)

/-- Latest child BEFORE n. An undefined maximum is never evaluated. The
adjacent child j+1 supplies existence when j+2≤n; at n=j+1 direct visibility
alone suffices. -/
def fanLatestChild (x : ℕ → ℕ) (j n k : ℕ) : Prop :=
  edgeOf x j k ∧ k < n ∧
    ∀ l, edgeOf x j l → l < n → l ≤ k

/-- PROSE-PROVED, TERRAIN-UNIVERSAL (supersedes the earlier unnecessary
canonical-clearance hypothesis). With children k<l, weak visibility j→l gives
s_jl≥s_jk, hence s_kl≥s_jk by weighted averaging. If k→n were a hidden
relay, composition would force s_kn<s_jk, whereas intervening l forces
s_kn≥s_kl: contradiction. Ties are handled by the weak inequalities. -/
def fanStaleChildNonrevivalClaim : Prop :=
  ∀ (x : ℕ → ℕ) j k l n, edgeOf x j k → edgeOf x j l →
    k < l → l < n → edgeOf x k n → edgeOf x j n

/-- Hidden relay uniqueness is geometric, NOT a bound on occurrences/load. -/
def fanHiddenLatestClaim : Prop :=
  ∀ (x : ℕ → ℕ) j k n, edgeOf x j k → edgeOf x k n →
    ¬ edgeOf x j n → fanLatestChild x j n k

/-- Complete path/frontier equivalence, still with all historical relay heights.
When direct eligibility holds there may be redundant paths; uniqueness is
claimed ONLY for hidden relays. Cases j≥n and n=j+1 are not discarded. -/
def fanFrontierEquivalenceClaim : Prop :=
  ∀ (x : ℕ → ℕ) j n,
    (edgeOf x j n ∨ ∃ k, edgeOf x j k ∧ edgeOf x k n) ↔
      (j < n ∧ (edgeOf x j n ∨
        ∃ k, fanLatestChild x j n k ∧ edgeOf x k n))

noncomputable def fanChildren (x : ℕ → ℕ) (N j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (edgeOf x j)

/-- Next child boundary b, or the EXCLUSIVE horizon sentinel N if none.
The relation includes its domain k<N, avoiding a fictitious terminal child. -/
def fanNextChild (x : ℕ → ℕ) (N j k b : ℕ) : Prop :=
  edgeOf x j k ∧ k < N ∧
    ((b = N ∧ ∀ l, k < l → l < N → ¬ edgeOf x j l) ∨
      (edgeOf x j b ∧ k < b ∧ b < N ∧
        ∀ l, k < l → l < b → ¬ edgeOf x j l))

/-- Exact static chronological support: C_j union the children of each child k
strictly before the NEXT child of j. Capacity is not reset at epoch boundaries. -/
noncomputable def fanStaticSupport (x : ℕ → ℕ) (N j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun n =>
    edgeOf x j n ∨ ∃ k b, fanNextChild x N j k b ∧
      edgeOf x k n ∧ k < n ∧ n < b

/-- PROSE-PROVED exact support identity (F4), including the terminal epoch.
For hidden n the latest prior child k has no next child at or before n;
conversely k<n<b and k→n are a literal two-edge path. Direct endpoints
are supplied by C_j, including an endpoint equal to a next-child boundary.
This is reconstruction/deduplication, NOT payment of any demand. -/
def fanStaticSupportClaim : Prop :=
  ∀ (x : ℕ → ℕ) N j n, n < N →
    (n ∈ fanStaticSupport x N j ↔
      edgeOf x j n ∨ ∃ k, edgeOf x j k ∧ edgeOf x k n)

/-- Quantitative selected clearance, stronger than merely strict visibility.
Production `selected_clearance` gives the numerator k-j, so slope gaps are
at least 1/(n-j), NOT merely 1/((n-j)(k-j)). -/
def fanUnitClearance (x : ℕ → ℕ) : Prop :=
  ∀ j n, edgeOf x j n → ∀ k, j < k → k < n →
    ((n : ℤ) - (j : ℤ)) * (x k : ℤ) + ((k : ℤ) - (j : ℤ)) ≤
      ((n : ℤ) - (k : ℤ)) * (x j : ℤ) +
        ((k : ℤ) - (j : ℤ)) * (x n : ℤ)

/-- Production-backed transfer awaiting formalization here. An exact history
may have arbitrary seed x 0; all positive endpoint choices are full leastness. -/
def fanExactHistoryClearanceClaim : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → fanUnitClearance x

noncomputable def fanEpochChildren (x : ℕ → ℕ) (k b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range b).filter fun u => k < u ∧ edgeOf x k u

/-- PROSE-PROVED AGE-WEIGHTED harmonic epoch estimate (F5). It includes a
terminal epoch with b=N, but requires k+1<b; an empty epoch is not assigned
a fictitious first child. Enumerate u₁=k+1<...<u_m. No u_r is a child of j,
so phi_r=s_(k,u_r)<theta=s_(j,k). Unit clearance at u_r with intermediate
u_(r-1) gives phi_r-phi_(r-1)≥1/(u_r-k). Telescope r=2,...,m and use
phi_m<theta, phi₁=x_(k+1)-x_k. Restricting to spikes only deletes nonnegative
summands. The reserve theta-phi₁ has NO established bound by 3-x_j;
reciprocal age weights CANNOT be erased to obtain unweighted Hall. -/
def fanHarmonicEpochClaim : Prop :=
  ∀ (x : ℕ → ℕ), fanUnitClearance x → ∀ N j k b,
    fanNextChild x N j k b → k + 1 < b →
      (∑ u ∈ (fanEpochChildren x k b).erase (k + 1),
        (1 : ℚ) / ((u : ℚ) - (k : ℚ))) <
          fanSlope x j k - ((x (k + 1) : ℚ) - (x k : ℚ))

/-- Strict terrain edge, distinct from quantitative unit clearance. -/
def fanStrictEdge (x : ℕ → ℕ) (j n : ℕ) : Prop :=
  j < n ∧ ∀ k, j < k → k < n →
    ((n : ℤ) - (j : ℤ)) * (x k : ℤ) <
      ((n : ℤ) - (k : ℤ)) * (x j : ℤ) +
        ((k : ℤ) - (j : ℤ)) * (x n : ℤ)

/-- Real/rational activation threshold. Empty adjacent range has value bottom
(-infinity), not 0. No integer rounding is built into this definition. -/
noncomputable def fanThreshold (x : ℕ → ℕ) (j n : ℕ) : WithBot ℚ := by
  classical
  exact ((Finset.Ioo j n).image fun k =>
    (((n : ℚ) - (j : ℚ)) * (x k : ℚ) -
      ((n : ℚ) - (k : ℚ)) * (x j : ℚ)) /
        ((k : ℚ) - (j : ℚ))).max

/-- PROSE algebraic equivalence, all original indices and weak trial boundary. -/
def fanThresholdVisibilityClaim : Prop :=
  ∀ (x : ℕ → ℕ) j n h, j < n →
    (fanVisible x n h j ↔ fanThreshold x j n ≤ ((h : ℚ) : WithBot ℚ))

/-- Complete spatially ordered selected fan v₀<...<v_m=n-1. The function
v carries mathematical source indices; i is a list POSITION, not a source. -/
def fanOrderedSelectedFan (n m : ℕ) (v : ℕ → ℕ) : Prop :=
  0 < n ∧ term n = m + 1 ∧ v m = n - 1 ∧
    (∀ i, i ≤ m → selectedEdge (v i) n) ∧
    (∀ i j, i < j → j ≤ m → v i < v j) ∧
    (∀ j, selectedEdge j n → ∃ i, i ≤ m ∧ v i = j)

/-- One-based activation rank, sorting REAL thresholds and breaking ties by
original source index. This rank is not spatial fan position. -/
noncomputable def fanActivationRank (n j : ℕ) : ℕ := by
  classical
  exact ((fanSources term n (term n)).filter fun k =>
    fanThreshold term k n < fanThreshold term j n ∨
      (fanThreshold term k n = fanThreshold term j n ∧ k < j)).card + 1

/-- PROSE-PROVED distance-weighted fan/rank certificate; BXkSDTA §10,
YBqMlyz seq82/84/87, KjQFCeX seq218. Here A=term n=m+1, q=v₀,
c_i=A-max(0,alpha(v_i,n)). The last fan source is adjacent and has threshold
bottom; it is deliberately EXCLUDED from the threshold/clearance sum (i<m).
Every earlier threshold is finite, represented by alpha i below.

Sketch: compare adjacent incoming fan chords and telescope their slope
changes, weighted by reciprocal distances to n; lower-trial rank deficits
give c_i≥A-rank(v_i)+1. The resulting weights are
(v_(i+1)-v_i)/((n-v_i)(n-v_(i+1))). They cannot be dropped.
At one-based n=8, fan=(4,6,7), source6 incoming clearance3 while the OLD
adjacent edge6→7 has endpoint clearance1. The weighted equality is exactly
7/4=(1/4)*1+(1/2)*3. This refutes transferring incoming clearance to equal
old-edge capacity, not C4 or the original mean conjecture. Production's
rank/window cubic theorem is a separate existing result, not duplicated here. -/
def fanDistanceWeightedCertificateClaim : Prop :=
  ∀ n m (v : ℕ → ℕ), fanOrderedSelectedFan n m v →
    ∃ alpha : ℕ → ℚ,
      (∀ i, i < m → fanThreshold term (v i) n = (alpha i : WithBot ℚ)) ∧
      (∀ i, i < m →
        (term n : ℚ) - max 0 (alpha i) ≥
          (term n : ℚ) - (fanActivationRank n (v i) : ℚ) + 1) ∧
      (term n : ℚ) - (term (n - 1) : ℚ) -
          ((term n : ℚ) - (term (v 0) : ℚ)) / ((n : ℚ) - (v 0 : ℚ)) ≥
        ∑ i ∈ Finset.range m,
          (((v (i + 1) : ℚ) - (v i : ℚ)) /
            (((n : ℚ) - (v i : ℚ)) * ((n : ℚ) - (v (i + 1) : ℚ)))) *
              ((term n : ℚ) - max 0 (alpha i))

/-- Audited prose strict crossing order: actual crossing edges i→k,j→l,
i<j<k<l, with strict clearance on i→k, force alpha(i,l)<alpha(j,l).
Compare affine sightlines at the activation height for j: strict earlier
clearance puts the outer i--l chord strictly above every intermediate point.
This also yields weak X-closure. Integer CEILINGS of these thresholds may
TIE: strict rounded-rank precedence is NOT claimed. -/
def fanStrictCrossingThresholdClaim : Prop :=
  ∀ (x : ℕ → ℕ) i j k l, i < j → j < k → k < l →
    fanStrictEdge x i k → edgeOf x j l →
      fanThreshold x i l < fanThreshold x j l

/-- Sufficient geometric certificate for a permanent removal parent: at
insertion r, i survives and j lies between i and r under their strict chord.
A strict-hull tangent pop has this certificate. This predicate deliberately
does NOT redefine the full hull algorithm or claim every such j was popped. -/
def fanRemovalParentCertificate (x : ℕ → ℕ) (i j r : ℕ) : Prop :=
  i < j ∧ j < r ∧ fanStrictEdge x i r

/-- PROSE-PROVED permanent ancestry, at EVERY later observer HEIGHT, not
only the selected height. Apply the crossing affine-line comparison to
(i,r),(j,n); if j is visible, i is visible. A chosen permanent tangent-parent
forest can be iterated using this implication. It is not a reuse bound. -/
def fanPermanentParentVisibilityClaim : Prop :=
  ∀ (x : ℕ → ℕ) i j r, fanRemovalParentCertificate x i j r →
    ∀ n h, r < n → fanVisible x n h j → fanVisible x n h i

def fanRemovalBefore (x : ℕ → ℕ) (n i j : ℕ) : Prop :=
  ∃ r, r < n ∧ fanRemovalParentCertificate x i j r

def fanAncestorBefore (x : ℕ → ℕ) (n i j : ℕ) : Prop :=
  Relation.TransGen (fanRemovalBefore x n) i j

/-- Visible off-hull sources are ancestor-closed for a permanently assigned
forest whose links have the preceding geometric certificate. Transitive
iteration retains chronology: every removal time must precede n. -/
def fanAncestorClosureClaim : Prop :=
  ∀ (x : ℕ → ℕ) n h i j, fanAncestorBefore x n i j →
    fanVisible x n h j → fanVisible x n h i

/-- Strict trial convention used ONLY to record the literature obstruction. -/
def fanStrictTrialVisible (l : List ℕ) (h j : ℕ) : Prop :=
  j < l.length ∧ ∀ k, j < k → k < l.length →
    ((l.length : ℤ) - (j : ℤ)) * (l.getD k 0 : ℤ) <
      ((l.length : ℤ) - (k : ℤ)) * (l.getD j 0 : ℤ) +
        ((k : ℤ) - (j : ℤ)) * (h : ℤ)

noncomputable def fanStrictTrialCount (l : List ℕ) (h : ℕ) : ℕ := by
  classical
  exact ((Finset.range l.length).filter (fanStrictTrialVisible l h)).card

/-- HISTORICAL EXACT SMALL WITNESS, not a proved theorem here. At prefix
[0,1,1], weak F(0)=1,F(1)=2,F(2)=2 so least choice is 2; strict F(0)=1,
F(1)=1 so least strict fixed point is 1. The equality at lower trial 1
is indispensable. Corrects PvYqCBU seq45/46, superseded by seq56/57. -/
def fanStrictWeakTrialWitnessClaim : Prop :=
  count [0, 1, 1] 0 = 1 ∧ count [0, 1, 1] 1 = 2 ∧
    count [0, 1, 1] 2 = 2 ∧ nextHeight [0, 1, 1] = 2 ∧
    fanStrictTrialCount [0, 1, 1] 0 = 1 ∧
    fanStrictTrialCount [0, 1, 1] 1 = 1

/-- Selected weak and strict graphs agree, not their trial count functions.
Production unit lowering proves all selected intermediate inequalities strict.
This does NOT exclude collinear triples in unrelated terrain or lower trials. -/
def fanSelectedStrictTransferClaim : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x →
    ∀ j n, edgeOf x j n ↔ fanStrictEdge x j n

def fanXProperty (x : ℕ → ℕ) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    edgeOf x i k → edgeOf x j l → edgeOf x i l

def fanBarProperty (x : ℕ → ℕ) : Prop :=
  ∀ i k, edgeOf x i k → i + 1 < k →
    ∃ j, i < j ∧ j < k ∧ edgeOf x i j ∧ edgeOf x j k

def fanHamiltonPath (x : ℕ → ℕ) : Prop := ∀ n, edgeOf x n (n + 1)

/-- LITERATURE TRANSFER awaiting formal proof here. Evans--Saeedi,
On Characterizing Terrain Visibility Graphs, JoCG 6(1) (2015),
DOI 10.20382/jocg.v6i1a5, Definitions 1--3, Lemmas 1--2, Theorem 1:
STRICT terrain graphs are persistent (X, bar, ordered Hamiltonian path).
Use selected strictness, NOT strict lower-trial counts, for the bridge.
Froese--Renken, Persistent Graphs and Cyclic Polytope Triangulations,
Combinatorica 41 (2021), DOI 10.1007/s00493-020-4369-5,
arXiv:1911.05012v2 §1.2 supplies the consecutive-neighbor skeleton;
production already proves its arbitrary-prefix weak version directly.
Neither theorem bounds reuse of the old edges or pays ADT2 capacity. -/
def fanPersistenceTransferClaim : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x →
    fanXProperty x ∧ fanBarProperty x ∧ fanHamiltonPath x

/- Other checked sources and NON-transfers:
* Ameer et al., Terrain Visibility Graphs: Persistence Is Not Enough,
  SoCG 2020, DOI 10.4230/LIPIcs.SoCG.2020.6, arXiv:2004.00750:
  a persistent 35-vertex graph need not be terrain-realizable.
* On x_i=i² every chord i--k has clearance (j-i)(k-j)>0 at i<j<k,
  so generic terrain visibility can be complete. Persistence is not sparsity.
* Gutin--Mansour--Severini, arXiv:1010.1850,
  DOI 10.1016/j.physa.2011.02.031: horizontal visibility is outerplanar,
  but is only a SUBGRAPH, so cannot upper-bound natural selected edges.
* Huang--Deng arXiv:2311.12389: endpoint slope scan after selection, not
  cumulative amortization; using its strict test for lower trials is invalid.
* Melkman, DOI 10.1016/0020-0190(87)90086-X: once-only deque pushes/pops
  for ONE hull, not repeated visibility in overlapping anchored envelopes.
* Bond--Levine, arXiv:1309.3445, DOI 10.1137/15M1030984: after freezing
  the past the scalar weak step has least-action form, but no globally
  commuting terrain network or coefficient-three potential was supplied.
These are bounded historical primary-source checks, not a new search or an
assertion that no suitable literature theorem exists.
-/

/-- HISTORICAL FINITE DATA, shifted to zero-based positions. Source a15=1
(capacity 2), child a16=10; later hidden uses at a24=4,a27=4,a32=10
all use the SAME child 16, already three hidden memberships > capacity 2.
Not compulsory allocations: other resources can pay those events. -/
def fanReuseSource : ℕ := 14

def fanReuseRelay : ℕ := 15

def fanReuseObservers : List ℕ := [23, 26, 31]

/-- Retained small witness as a proposition, not a newly checked certificate.
Original-predicate/every-lower-trial regeneration through 32 (and parent
through 112) supplied this evidence. It refutes source-capacity-sized
eligibility frequency, not unrestricted Hall. -/
def fanReuseWitnessClaim : Prop :=
  term fanReuseSource = 1 ∧ term fanReuseRelay = 10 ∧
    selectedEdge fanReuseSource fanReuseRelay ∧
    ∀ n ∈ fanReuseObservers,
      3 < term n ∧ ¬ selectedEdge fanReuseSource n ∧
        selectedEdge fanReuseRelay n

/-- PROSE universal terminal-child assertion, NOT inferred just by searching
through 32. If one-based l>16 were a further child of 15, unit clearance at
intermediate 16 and a_l≤l-1 give
9+1/(l-15) ≤ s_(15,l) ≤ (l-2)/(l-15) = 1+13/(l-15),
so l-15≤3/2, impossible for l≥17. The epoch reserve is
9-(a17-a16)=18, nine times source capacity 2: an unfunded slope reserve. -/
def fanReuseTerminalChildClaim : Prop :=
  ∀ l, fanReuseRelay < l → ¬ selectedEdge fanReuseSource l

/- Additional exact obstruction to spatial/lifetime overinterpretation:
one-based source18 (height2) is eligible at 24 via 18→20→24, ineligible at
27 against ALL relays, then eligible at 32 directly and via20.
V20={16,18,19}; V27={16,24,25,26}. Source17→18→32 is a genuine hidden
height2 relay path, but V18={16,17} has high companion16, not a second low
companion. Zero-based shifts are made explicitly in the following predicate.
The small source/relay audit regenerated through40 literally; parent through
112. Larger observation: source3876 had86 eligible spikes in32 spike-clock
runs but only4 direct children through10000; this is horizon-censored finite
evidence, not a refutation of every unspecified O(1) estimate.
-/
def fanSourceHoleWitnessClaim : Prop :=
  term 17 = 2 ∧
    (selectedEdge 17 19 ∧ selectedEdge 19 23) ∧
    ¬ (selectedEdge 17 26 ∨ ∃ k, selectedEdge 17 k ∧ selectedEdge k 26) ∧
    selectedEdge 17 31 ∧ selectedEdge 19 31

/- MISSING BRIDGE: for every finite canonical spike family Q, sum demands
must be at most sum_j (3-term j)*1[Q meets fanStaticSupport term N j],
with j>0, j<N, term j<3. This duplicate-free support formula is equivalent
to literal all-relay Hall; merely restating it, localizing gaps, proving
hidden-relay uniqueness, or telescoping AGE-WEIGHTED occurrences does not
establish it. A400000ADT2 keeps the independent literal path definition.
-/

end Candidates.A400000Research
