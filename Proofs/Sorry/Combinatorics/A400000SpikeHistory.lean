import Sorry.Combinatorics.A400000ResearchInterface
import Combinatorics.A400000ReplayMass

/-!
# A400000: retained SPIKE history research

This file retains research obligations and their explicitly named closures.
Every declaration ending in `Obligation` is a named quantified proposition;
elaborating the proposition alone does not prove it. No unfinished result is
imported into production. Evidence categories below
are deliberately distinct: production kernel theorem, complete prose argument
awaiting formalization, independent analytic review, finite exact check,
conditional bridge, conjecture, and refuted shortcut.

Index contract: all definitions use ZERO-based coordinates, root `term 0 = 0`;
observer `n` has `n` predecessors, and `partialSum n` sums strictly before it.
Historical source/observer labels in the prose witness tables are explicitly
ONE-based (subtract one to use these definitions). Distances are unchanged.
Weak visibility includes ties; selected strict clearance is a consequence of
leastness, not a change to the trial predicate. Signed subtractions are in ℚ/ℤ.

Coverage/provenance ledger:
* Fan word / ternary cost: `SpikeFanWordObligation`, `SpikeTernaryWordObligation`,
  `SpikeHistoryCostObligation`; complete prose synthesis in
  fan_path_history_cost_01a175cf, independently audited in spike_analytic §3A.
* Hidden blockers, threshold double use, deletion: `SpikeBlockerObligation`,
  `SpikeThresholdCapacityObligation`, `SpikeDeletionObligation`; terrain-universal
  proofs in spike_blocker_analytic_child §§2–4 and spike_analytic §§2–3, with
  independent analytic reconstruction (not an executed exhaustive terrain test).
* Death extras and reciprocal weights: `SpikeDeathBudgetObligation`; complete
  prose in spike_analytic §4. Global unweighted payment remains missing.
* Terminal-minus-aging and quadratic demand: `SpikeAgingIdentityObligation`,
  `SpikeIncomingCostObligation`; audit lane §9, original bWRpWAx:L57/s56 §4.
* Distance-weighted fan/rank: `SpikeWeightedFanObligation` and
  `SpikeActivationRanksObligation`; audit §10, YBqMlyz:L82/s81, L84/s83,
  L88/s87; n=8 obstruction below refutes deweighting, not the certificate.
* Vertical cells: `SpikeActivationCellsObligation`, `SpikePreviousHighObligation`;
  spike_discovery_analytic_handoff, complete prose with only current lower-trial
  hypotheses. No cross-time reuse theorem.
* Reset mass: `SpikeGuaranteedResetMassObligation`; audit §11, PrbtuxZ:L19/s18
  corrected at L24/s23. Both conjuncts are now proved unconditionally by
  production reset-length and replay-mass theorems. The exact-window extension
  remains conditional.
* Relaxed-class counterfamilies and small canonical data: final sections retain
  full small words and reproducible larger schemas, with historical coverage.

The requested superlinear isolated-spike SUM cost and coefficient-three global
budget were NOT proved by these lanes. Neither a local capacity upper bound nor
a compilation of this file closes those two independent gaps. Existing
`term_rank_window_cost`, `term_adjacent_rank_cost`, `term_adjacent_cubic_cost`
are production results, not duplicated here; they control a large predecessor,
not an isolated spike following 1. Representative production signatures inspected:
`Visible`, `count`, `nextHeight`, `selected_clearance`, `term_isLeast`,
`consecutive_visible_strict_chord`, and `highRoot_replay`.
-/

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Fixed-observer trial sources; the shared `edgeOf` is used for history. -/
def spikeTrialSources (x : ℕ → ℕ) (n h : ℕ) : Finset ℕ :=
  visibleIndices ((List.range n).map x) h

def spikeLowerTrials (x : ℕ → ℕ) (n A : ℕ) : Prop :=
  ∀ h < A, h < count ((List.range n).map x) h

/-- Spatial order, not activation order. Includes the possible root. -/
def spikeFan (x : ℕ → ℕ) (n : ℕ) (v : List ℕ) : Prop :=
  v.Pairwise (· < ·) ∧ ∀ j, j ∈ v ↔ edgeOf x j n

/-- Half-open contiguous subwords; H may be any upper bound on their heights. -/
def spikeTwoMaxima (b : List ℕ) : Prop :=
  ∀ r s H : ℕ, r ≤ s → s ≤ b.length →
    (∀ i ∈ Finset.Ico r s, b.getD i 0 ≤ H) →
    ((Finset.Ico r s).filter (fun i => b.getD i 0 = H)).card ≤ 2

def spikeTernaryDigits (m : ℕ) : ℕ := (Nat.digits 3 m).sum

/-- Complete prose proof awaiting formalization; not restricted to root zero. -/
def SpikeFanWordObligation : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → ∀ n v, spikeFan x n v →
    spikeTwoMaxima ((v.drop 1).map x)

/-- The finite floor sum contains every nonzero term of the infinite sum. -/
def SpikeTernaryWordObligation : Prop :=
  ∀ b : List ℕ, (∀ z ∈ b, 0 < z) → spikeTwoMaxima b →
    b.length + (∑ h ∈ Finset.range (b.length + 1), b.length / 3 ^ (h + 1)) ≤ b.sum ∧
    2 * (b.length + (∑ h ∈ Finset.range (b.length + 1), b.length / 3 ^ (h + 1))) +
      spikeTernaryDigits b.length = 3 * b.length

def SpikeHistoryCostObligation : Prop :=
  ∀ n, 0 < n →
    3 * (term n - 1) ≤ 2 * partialSum n + spikeTernaryDigits (term n - 1)

/-
Fan proof: consecutive visible predecessors form historical edges. Their gaps
partition the original spatial interval of a compressed subword. If all its
heights are ≤H, each gap chord and hence every original point is ≤H. Three
H-valued vertices i<j<k would make i visible from selected (k,H), but not from
(k,H-1): j lies strictly above the lowered chord. This contradicts production
unit lowering. Original coordinates are retained; compressing x-coordinates is
NOT licensed. For the canonical fan discard the FIRST vertex whether or not it
is the zero root. Every remaining height is positive; m=A-1, also when m=0.

For a positive word obeying the cap, maximum ≤h permits length L_h≤3^h-1:
L_0=0 and two copies of the maximum split at most three lower words, so
L_h≤2+3L_(h-1). Deleting q_h entries >h leaves ≤q_h+1 such runs; hence
m-q_h≤(q_h+1)(3^h-1), or q_h≥floor(m/3^h). Layer counting gives
sum b≥m+sum_(h≥1) floor(m/3^h)=(3m-s_3(m))/2. Writing m=sum d_j3^j
proves the digit identity by a finite geometric sum. Distinct fan indices give
the displayed prefix cost. This is (3/2)A-O(log A), ONLY LINEAR. Historical
summands can pay many future fans; no sublinear maximum or mean theorem follows.
-/

/-- Signed rational slopes, used only with j<t in mathematical assertions. -/
def spikeSlope (x : ℕ → ℕ) (j t : ℕ) : ℚ :=
  ((x t : ℚ) - (x j : ℚ)) / ((t : ℚ) - (j : ℚ))

/-- Empty-range value zero is never used as a maximum of negative slopes. -/
def spikeMaxSlope (x : ℕ → ℕ) (j t : ℕ) : ℚ :=
  if h : j < t then
    (Finset.Ioc j t).sup' ⟨t, by simp [h]⟩ (spikeSlope x j)
  else 0

/-- Real threshold before integer ceiling. Adjacent sources have threshold 0. -/
def spikeBarrier (x : ℕ → ℕ) (j n : ℕ) : ℚ :=
  if j + 1 < n then (x j : ℚ) + ((n : ℚ) - j) * spikeMaxSlope x j (n - 1)
  else 0

def spikeActivation (x : ℕ → ℕ) (n j : ℕ) : ℕ :=
  ⌈spikeBarrier x j n⌉₊

def SpikeActivationObligation : Prop :=
  ∀ (x : ℕ → ℕ) n j, j < n → ∀ h,
    (j ∈ spikeTrialSources x n h ↔ spikeActivation x n j ≤ h)

/-- No recurrence is assumed: external historical parents are unique per observer. -/
def SpikeBlockerObligation : Prop :=
  ∀ (x : ℕ → ℕ) n h j k i,
    j ∈ spikeTrialSources x n h → k ∈ spikeTrialSources x n h →
    i ∉ spikeTrialSources x n h → edgeOf x i j → edgeOf x i k → j = k

def SpikeBlockerHeightCapacityObligation : Prop :=
  ∀ (x : ℕ → ℕ) n h,
    (∀ j ∈ spikeTrialSources x n h,
      count ((List.range j).map x) (x j) = x j) →
    (∑ j ∈ spikeTrialSources x n h,
      (x j - ((spikeTrialSources x n h).filter (fun i => i < j)).card)) ≤
      n - (spikeTrialSources x n h).card

/-- Trial occupation D in the analytic parent; not the slope event cost below. -/
def spikeOccupation (x : ℕ → ℕ) (n A : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (A - spikeActivation x n j)

/-- Strict activation-descending interval mass W; ties are NOT charged. -/
def spikeDescentMass (x : ℕ → ℕ) (n A : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, ∑ i ∈ (Finset.range j).filter (fun i => edgeOf x i j),
    (min A (spikeActivation x n i) - spikeActivation x n j)

def SpikeThresholdCapacityObligation : Prop :=
  ∀ (x : ℕ → ℕ) n A,
    (∀ i j k, edgeOf x i j → edgeOf x i k → j < n → k < n →
      spikeActivation x n j < spikeActivation x n i →
      spikeActivation x n k < spikeActivation x n i → j = k) ∧
    spikeOccupation x n A =
      (∑ h ∈ Finset.range A, count ((List.range n).map x) h) ∧
    spikeDescentMass x n A + spikeOccupation x n A ≤ A * n ∧
    (spikeLowerTrials x n A → A * (A + 1) ≤ 2 * spikeOccupation x n A) ∧
    (count ((List.range n).map x) A = A → spikeOccupation x n A ≤ A * A)

/-- Deletion preserves historical visibility, but NOT after coordinate reindexing. -/
def SpikeDeletionObligation : Prop :=
  ∀ (x : ℕ → ℕ) n h i j,
    i ∈ spikeTrialSources x n h → j ∈ spikeTrialSources x n h → i < j →
    (edgeOf x i j ↔ ∀ k ∈ spikeTrialSources x n h, i < k → k < j →
      ((j : ℤ) - i) * (x k : ℤ) ≤
        ((j : ℤ) - k) * (x i : ℤ) + ((k : ℤ) - i) * (x j : ℤ))

/-
Blocker proof (arbitrary terrain, weak ties included): fix observer (n,h), put
q_i=(x_i-h)/(n-i). Visibility is weak suffix maximality of q. If i is a parent
of visible j but is not itself visible, then q_i<q_j: otherwise the chords
through j and the suffix record inequality make i a suffix maximum too.
For i<t<n,
  slope(i,t)+q_i = (q_t-q_i)(n-t)/(t-i).
If i parented two visible j<k, q_k≤q_j while q_j-q_i>0 and (n-t)/(t-i)
strictly decreases. Thus slope(i,k)<slope(i,j), and j blocks i→k. This proves
disjointness of P_j\V. If |P_j|=x_j, summing |P_j\V| bounds the positive
parts x_j-|V∩[0,j)| by n-|V|. This is an UPPER capacity, not positive demand.

At a fixed observer each i has at most one child of smaller activation: use
h=delta_i-1 (strict descent ensures delta_i≥1). A descent i→j is charged on
[delta_j,min(A,delta_i)), length (min(A,delta_i)-delta_j)_+. Its whole load
is ≤min(A,delta_i). Meanwhile occupation is BOTH sum_(h=0)^(A-1) F_n(h)
and sum_i(A-delta_i)_+. Consequently W+D≤An; full lower trials give
D≥A(A+1)/2, selected equality gives D≤A². The direction does not force
superlinear history cost. Non-descending/tied edges are outside this capacity.

Deletion proof: between consecutive retained u<v, every deleted k has
q_k<q_v≤q_u (otherwise a suffix maximum before v would be retained, including
a tie). The normalized chord u→v at k is w_u q_u+w_v q_v, where
w_u=(v-k)(n-u)/((v-u)(n-k)), w_v=(k-u)(n-v)/((v-u)(n-k)); both are positive
and sum to one. Thus deleted points lie strictly below consecutive retained
chords. A chord dominating retained vertices dominates these pieces and hence
all deleted points. Retaining original coordinates is essential.

Historical selected equality alone gives a weaker c+1 bound on c-valued
maxima; selected unit lowering sharpens it to two. Neither stable-root equality
plus lowering nor the two-maxima necessary condition implies full leastness.
-/

/-- Slope-record event cost D; distinct from integer trial occupation above. -/
def spikeIncomingCost (x : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n - 1),
    ((n : ℚ) - j) * (spikeMaxSlope x j n - spikeMaxSlope x j (n - 1))

def spikeTerminalMass (x : ℕ → ℕ) (t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range t, ((t : ℚ) - j) * spikeMaxSlope x j t

def spikeAgingMass (x : ℕ → ℕ) (t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range t, spikeMaxSlope x j t

/-- Exact signed identity even for arbitrary terrain; root correction retained. -/
def SpikeAgingIdentityObligation : Prop :=
  ∀ (x : ℕ → ℕ) N, 0 < N →
    (∑ n ∈ Finset.Icc 1 N, spikeIncomingCost x n) =
      spikeTerminalMass x N - (x N : ℚ) + (x 0 : ℚ) -
        ∑ t ∈ Finset.Ico 1 N, spikeAgingMass x t

/-- Current full leastness suffices; no historical exactness is needed here. -/
def SpikeIncomingCostObligation : Prop :=
  ∀ (x : ℕ → ℕ) n, 0 < n →
    x n = nextHeight ((List.range n).map x) →
    (Nat.choose (x n) 2 : ℚ) ≤ spikeIncomingCost x n

/-
Aging telescope: for n≥2 (zero-based), split off the new adjacent source:
P_n-P_(n-1)=D_n+H*_(n-1)+x_n-x_(n-1).
The initial term is P_1=x_1-x_0 and D_1=0. Summing n=1,...,N gives the
stated identity, including terminal x_N, initial x_0, and aging times 1,...,N-1.
All slope maxima can be negative. Neither terminal nor aging terms may be
silently discarded. For a nonadjacent source, its contribution to D_n is
max(0,x_n-alpha(j,n)). At a least endpoint A, activation-order representatives
have integer thresholds ≤r-1, r=1,...,A. Place the always-active adjacent source
first; the other A-1 deficits give (A-1)+...+1=binomial(A,2). This reconstructs
the lower bound without substituting spatial position for activation rank.
One-based canonical D_8=4>3=a_8 and D_16=49>10=a_16: even D≤a is false.
No useful upper bound on terminal-minus-aging is retained as proved.
-/

/-- Endpoint-height clearance, not a historical edge capacity. -/
def spikeIncomingClearance (x : ℕ → ℕ) (n A j : ℕ) : ℚ :=
  (A : ℚ) - max 0 (spikeBarrier x j n)

/-- Rank here is zero-based; corresponding one-based rank is r.val+1. -/
def SpikeActivationRanksObligation : Prop :=
  ∀ (x : ℕ → ℕ) n, 0 < n →
    x n = nextHeight ((List.range n).map x) →
    ∃ f : Fin (x n) → ℕ, Function.Injective f ∧
      (∀ j, edgeOf x j n ↔ ∃ r, f r = j) ∧
      (∀ r, spikeActivation x n (f r) ≤ r.val) ∧
      (∀ r, (x n : ℚ) - (r.val : ℚ) ≤ spikeIncomingClearance x n (x n) (f r))

/-- Distance-weighted telescope over SPATIALLY consecutive fan sources. -/
def SpikeWeightedFanObligation : Prop :=
  ∀ (x : ℕ → ℕ) n m (v : ℕ → ℕ), 0 < n →
    x n = nextHeight ((List.range n).map x) →
    (∀ i < m, v i < v (i + 1)) → v m = n - 1 →
    (∀ j, edgeOf x j n ↔ ∃ i ≤ m, v i = j) →
    (x n : ℚ) - (x (n - 1) : ℚ) - spikeSlope x (v 0) n ≥
      ∑ i ∈ Finset.range m,
        (((v (i + 1) : ℚ) - v i) /
          (((n : ℚ) - v i) * ((n : ℚ) - v (i + 1)))) *
            spikeIncomingClearance x n (x n) (v i)

/-
For consecutive u<v in the fan let alpha_{u,v} be the endpoint height at n
for which u,v,n are collinear. Then
 slope(v,n)-slope(u,n)
   = (v-u)/((n-u)(n-v)) * (A-alpha_{u,v}).
Since alpha(u,n) is the maximum over ALL blockers, alpha_{u,v}≤alpha(u,n)
≤max(0,alpha(u,n)); hence the increment bounds the displayed weighted c_u.
Sum over the fan to telescope from q=v_0 to v_m=n-1. Denominators are positive
because every source precedes n. Activation ranking is separate from this
spatial order. Its c≥A-rank+1 conclusion does not authorize deleting weights.

COMPLETE n=8 witness, ONE-based: word [0,1,1,2,1,2,1,3]; fan [4,6,7].
At source 4, blocker 6 gives alpha=2, c_4=1; at source 6, blocker 7 gives
alpha=0, c_6=3. Distances are 4,2,1 and gaps 2,1, so weights are 1/4,1/2.
LHS = 3-1-(3-2)/4 = 7/4 = (1/4)*1+(1/2)*3.
The OLD adjacent edge 6→7 has endpoint clearance 1 (its selected height 1,
activation 0), NOT incoming clearance 3. This is a counterexample to that
capacity transfer, not to the weighted inequality or C4. Determinant clearance
≥k-j also is NOT one vertical unit: edge 2→4 has chord height 3/2 above the
height-one intermediate point 3. Dropping distance weights is unjustified.
-/

/-- Strict upper hull of the first N points: collinear middle points excluded. -/
def spikeOnHull (x : ℕ → ℕ) (N j : ℕ) : Prop :=
  j < N ∧ ∀ i < j, ∀ k, j < k → k < N → spikeSlope x j k < spikeSlope x i j

def spikeDeath (x : ℕ → ℕ) (i d : ℕ) : Prop :=
  i < d ∧ spikeOnHull x d i ∧ ¬ spikeOnHull x (d + 1) i

def spikeExtraSources (x : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun i => edgeOf x i t ∧ ¬ spikeOnHull x t i)

def spikePostDeathTimes (x : ℕ → ℕ) (i d N : ℕ) : Finset ℕ :=
  (Finset.Icc d N).filter (fun t => edgeOf x i t)

def spikeLastTime (x : ℕ → ℕ) (i d N : ℕ) : ℕ :=
  (spikePostDeathTimes x i d N).sup id

/-- Every death is selected, never returns, and yields a reciprocal-distance budget. -/
def SpikeDeathBudgetObligation : Prop :=
  ∀ (x : ℕ → ℕ), ExactHistory x → ∀ N (D : Finset ℕ) (d : ℕ → ℕ),
    (∀ i, i ∈ D ↔ ∃ t ≤ N, spikeDeath x i t) →
    (∀ i ∈ D, spikeDeath x i (d i) ∧ d i ≤ N) →
    (∀ i ∈ D, edgeOf x i (d i) ∧
      ∀ t, d i < t → ¬ spikeOnHull x (t + 1) i) ∧
    (∑ t ∈ Finset.Icc 1 N, (spikeExtraSources x t).card) =
      (∑ i ∈ D, ((spikePostDeathTimes x i (d i) N).card - 1)) ∧
    (∑ t ∈ Finset.Icc 1 N, ∑ i ∈ spikeExtraSources x t,
      (1 : ℚ) / ((t : ℚ) - i)) ≤
      ∑ i ∈ D, (spikeSlope x i (spikeLastTime x i (d i) N) - spikeSlope x i (d i))

/-
Hull death argument: old hull edge slopes strictly decrease. In insertion t,
write sigma_l=(x_t-x_(v_l))/(t-v_l). Pop v_(l+1) iff sigma_(l+1)≥s_l;
weighted averaging gives s_l≤sigma_l≤sigma_(l+1). Thus every popped vertex
and the final tangent survivor sees t; before the stopping edge sigma_l<s_l,
so the next old hull vertex blocks it. Exactly p_t+1 old hull vertices are
visible, where p_t is the number popped. The other e_t are extras. Therefore
x_t=p_t+1+e_t; telescoping hull sizes gives, for the canonical first N vertices,
S_N=2(N-1)-(H_N-1)+E_N. This is exact accounting, not the coefficient-three
estimate. That estimate S_N≤3(N-1)+C M_N+C0 is EQUIVALENT to
E_N≤(N-1)+(H_N-1)+C M_N+C0, still unpaid here.

A popped vertex never returns: its certificate of being below an old chord
persists as more points are added. At death d_i it is still on the OLD hull,
so this incidence is NOT extra. List all later selected times with death as
t_0=d_i<t_1<...<t_r=L_i. Extras from i are exactly r, not r+1. Clearance at
CURRENT endpoint t_k, tested against t_(k-1), gives
 (t_k-i)x_(t_(k-1))+(t_(k-1)-i)
 ≤(t_k-t_(k-1))x_i+(t_(k-1)-i)x_(t_k).
Divide by positive (t_k-i)(t_(k-1)-i) to obtain
 sigma_i(t_k)-sigma_i(t_(k-1))≥1/(t_k-i).
Telescope per source, including r=0 (zero budget). Sum gives the obligation.
All brackets are nonnegative, but individual death slopes can be negative and
must NOT be discarded. Long extra edges carry only reciprocal-distance mass;
no conversion to unweighted E_N or uniform terminal capacity is established.
The hull notation here is a local geometric characterization, not a replacement
for another owner's shared hull-bank implementation.
-/

/-- Last superlevel source. Missing anchors contribute no left-hand term. -/
def spikeHasAnchor (x : ℕ → ℕ) (n h : ℕ) : Prop := ∃ j < n, h < x j

def spikeAnchor (x : ℕ → ℕ) (n h : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => h < x j)).sup id

/-- One endpoint, arbitrary finite set of layers, including layer zero. -/
def SpikeActivationCellsObligation : Prop :=
  ∀ (x : ℕ → ℕ) n A (H : Finset ℕ),
    spikeLowerTrials x n A → (∀ h ∈ H, h < A) →
    (∑ h ∈ H.filter (spikeHasAnchor x n), (h + 2 - (n - spikeAnchor x n h))) ≤
      ∑ j ∈ Finset.range n, (H.filter (fun h => h < x j)).card

/-- Capped high-layer mass over ALL prehistory, not just the open (p,n) window. -/
def SpikePreviousHighObligation : Prop :=
  ∀ (x : ℕ → ℕ) n A p, spikeLowerTrials x n A → p < n → A ≤ x p →
    let d := n - p
    let r := A + 1 - d
    r * (r + 1) ≤ 2 * (∑ j ∈ Finset.range n, (min (x j) A - (d - 1)))

/-
Vertical-cell proof (current lower trials ONLY, not selected equality): for
h<A with last high anchor tau, all later terrain heights are ≤h. The chord
from x_tau>h to trial h strictly dominates them, with excess at k at least
(n-k)(x_tau-h)>0. A source j<tau of height ≤h is blocked by tau. Hence if E_h
is the HIGH visible set, F_n(h)≤|E_h|+d_h-1, where d_h=n-tau. Full lower
trials give |E_h|≥(h+2-d_h)_+. Summing counts distinct cells (j,h), h<x_j,
ONCE PER ENDPOINT. Dropping visibility only increases the cell set. This proves
arbitrary-layer and band versions; on u≤h≤v the RHS is
sum_(j<n)(min(x_j,v+1)-u)_+. Missing anchors are omitted on the LHS.

If x_p≥A, d=n-p, choose layers d-1,...,A-1 when d≤A. Every anchor has
d_h≤d, and demands sum to 1+...+(A-d+1). If d≥A+1 the layer set and r are
empty/zero. Truncation matters: an untruncated product would become spuriously
positive for d≥A+3. For q≥1 with d+q≤A+1 this forces ≥q(q+1)/2 cells.
Equivalently, capped mass ≤B implies
 d≥A+1-floor((sqrt(8B+1)-1)/2).
These cells may lie BEFORE p; this is not a strict-window Hall theorem.

Across endpoints the same cell can recur. Summing yields only the sum of
multiplicities mult_T(j,h), not sum_j x_j. A new injective reassignment or proved
cross-time capacity is required. Weighted logarithmic slope capacities from
the related layer lane have arbitrarily small ratios and do not fix this.
Finite supplied-prefix evaluations (no trajectory generation/validation by that
lane): one-based (n,A)=(16,10),(112,19), both with predecessor 1, have total
anchor-deficit 2 (only h=0,1), despite prior masses 22 and 266. Thus this valid
lemma can be very weak for new records. No universal strength follows from those
two observations.
-/

/- `spikeGuaranteedLength` and `spikeRecords` are imported from production
`Combinatorics.A400000RecordResetLength`, in this same namespace. -/

/- `spikeReplayMass` is imported from production with its original literal
sum definition; no actual-window identification is asserted. -/

/-- Both limits are proved unconditionally in production. The historical
finite-average premise is retained for compatibility, but is unnecessary. -/
def SpikeGuaranteedResetMassObligation : Prop :=
  (∃ C : ℝ, ∀ N, (partialSum N : ℝ) ≤ C * (N : ℝ)) →
  Filter.Tendsto
    (fun N => ((∑ r ∈ spikeRecords N, spikeGuaranteedLength (term r) : ℕ) : ℝ) /
      (N : ℝ)) Filter.atTop (nhds 0) ∧
  Filter.Tendsto
    (fun N => ((∑ r ∈ spikeRecords N,
      spikeReplayMass (spikeGuaranteedLength (term r)) : ℕ) : ℝ) / (N : ℝ))
    Filter.atTop (nhds 0)

/-- The retained obligation follows without using its finite-average premise. -/
theorem spikeGuaranteedResetMassObligation_proved : SpikeGuaranteedResetMassObligation := by
  intro _
  exact ⟨spikeGuaranteedLength_sum_div_tendsto_zero,
    spikeReplayMass_sum_div_tendsto_zero⟩

/-- Sufficient extension hypothesis, NOT established here for exact maximal
windows. Its denominator is the sum of record heights, NOT `N`; the production
canonical threshold aggregate theorem below does not assert this condition. -/
def spikeExactWindowAggregateCondition (ell : ℕ → ℕ) : Prop :=
  Filter.Tendsto
    (fun N => ((∑ r ∈ spikeRecords N, ell (term r) : ℕ) : ℝ) /
      ((∑ r ∈ spikeRecords N, term r : ℕ) : ℝ)) Filter.atTop (nhds 0)

/-
Reset proof and supersession: the guaranteed LENGTH limit is now kernel-proved
unconditionally by `spikeGuaranteedLength_sum_div_tendsto_zero`: distinct strict
record heights and production packing `sum H_j ≤ 2*N` suffice. The replay-MASS
limit is also now kernel-proved unconditionally by
`spikeReplayMass_sum_div_tendsto_zero`, using the global partial-sum square
bound and polynomial composition. Neither theorem asserts an exact-window claim.

Separately, production `A400000CanonicalThresholdLength` defines the proper
minimum `canonicalThresholdLength H = min{t≥2 : H≤(t+1)*a t}` and proves its
ratio to H tends to zero, using canonical bounded-height blocks. Its theorem
`canonicalThresholdLength_sum_div_tendsto_zero` gives the unconditional total
threshold LENGTH divided by N. This does not identify the threshold with an
actual maximal replay window, establish first failure, or prove replay mass.
The differently normalized `spikeExactWindowAggregateCondition` above remains
unproved here; no conclusion with its record-height denominator is claimed.

Retained conditional mass argument: finite limsup average implies S(t)≤Ct after
absorbing finitely many prefixes into C. For H≥1, K(H)=O(sqrt H); canonical
term i≤i ensures the high-root sufficient bound through K(H). A copied block
has mass S(K)+K≤(C+1)K. Strict record heights diverge if there are infinitely
many records; otherwise the aggregate is bounded. Given epsilon, all but
finitely many record heights have sqrt H≤epsilon H. Since sum H_j≤S(N)≤CN,
both aggregate guaranteed length and mass are o(N). This uses EACH record
height only once, not all high events.

Do NOT identify the canonical threshold with the exact maximal copy length
without a separate replay/first-failure theorem. In ONE-based notation the
proposed, unproved exact-replay identification retained by the reset owner is
ell(H)=min{t≥2:(t+1)a_t≥H}, followed by failure to height 1, with copied heights
a_i+1 for 1≤i≤ell(H). This is research prose, not a production theorem. The
sufficient extension condition is
sum_j ell(H_j)=o(sum_j H_j), as named above. It is not proved canonically.

Corrected nongreedy schema (audit PrbtuxZ:L24/s23, supersedes stronger L19/s18
conclusion): start [0,1,1,2,1,2,1], put strict record m at R_m=2^(m²), m≥3.
Recursively define ell(m)=min{t≥2:(t+1)a_t≥m} from the already defined prefix,
append a_1+1,...,a_ell(m)+1 after R_m, put 1 at the next point and fill unused
positions with 1. Since a_t≥1 for t≥2, ell(m)≤m-1; recursion only uses earlier
coordinates and copies do not overlap. The copied heights stay below m (the
finite small cases are immediate, and before the threshold (t+1)a_t<m).
Thus these are the prescribed strict records and copies terminate maximally.
All heights occur. Total inserted mass is O(sum_(j≤m) j²), negligible compared
to R_m, so the average tends 1. If B_m is the largest (t+1)a_t through the
previous completed block and H=B_m+1, the long subsequent fill of ones reaches
its first threshold at t=H-1, provided this is before the next enormous R_m.
Choosing the stages with this inequality (the exponential gaps dominate these
previous-block quantities) gives ell(H)/H→1. This is NOT a visibility orbit;
it refutes deriving ell(H)=o(H) merely from finite average, every height, and
exact maximal copying. In particular the guaranteed-window proof does not
establish its exact-window analogue.
-/

/-- Complete canonical small word used in blocker, reuse, and rank witnesses. -/
def spikeWord32 : List ℕ :=
  [0,1,1,2,1,2,1,3,1,2,1,3,1,2,1,10,
   1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,10]

def spikeStableNonleastWord : List ℕ := [0,1,1,2,1,2,1,5]

def spikeUnderchoiceWord (A : ℕ) : List ℕ := [0] ++ List.replicate A 1 ++ [A]

/-- The descending-ramp relaxed family includes its zero root but not final A. -/
def spikeRampPrefix (r : ℕ) : List ℕ :=
  [0] ++ ((List.range (2 * r + 1)).reverse.flatMap
    (fun k => (List.range (k + 1)).map (fun s => s + 1)))

/-- Original-predicate finite certificate; this is a check contract, not a proof. -/
def SpikeSmallWordCheckObligation : Prop :=
  (∀ n, 0 < n → n < spikeWord32.length →
    nextHeight (spikeWord32.take n) = spikeWord32.getD n 0) ∧
  (∀ h < 6, count (spikeStableNonleastWord.take 7) h =
    ([2,2,3,3,5,5] : List ℕ).getD h 0) ∧
  (∀ h < 11, count (spikeWord32.take 15) h =
    ([2,3,3,4,5,7,7,8,10,10,10] : List ℕ).getD h 0)

/-- Analytic family statement; final leastness does not repair nonleast history. -/
def SpikeRampFamilyObligation : Prop :=
  ∀ r, 1 ≤ r →
    let l := spikeRampPrefix r
    let A := (r + 1) * (r + 2) / 2
    (∀ n, 0 < n → n < l.length → count (l.take n) (l.getD n 0) = l.getD n 0) ∧
    nextHeight l = A ∧ l.getLast? = some 1 ∧
    l.length = 2 * r ^ 2 + 3 * r + 2 ∧ l.length < 4 * A ∧
    l.sum = (2 * r + 1) * (2 * r + 2) * (2 * r + 3) / 6

/-
RELAXED-CLASS AND CANONICAL COUNTEREXAMPLE LEDGER (ONE-based labels throughout)

1. Actual canonical n=16: first 16 entries of spikeWord32, A=10, b=1,
S_15=22. Full F_16(0,...,10)=[2,3,3,4,5,7,7,8,10,10,10]; all smaller
fixed points are excluded. Thus 4S_15=88<100=A². Previous strict record is
(r,B)=(8,3); sum_(9≤j≤15) a_j=11, so 4*11=44<49=(A-B)². Also lower-trial
occupation is 59>sum_(j<16)(a_j+1)=37. At n=8 the last height-one source
has trial occupation 3>its proposed capacity 2. These refute specified constants
and unit capacities, not all superlinear canonical SUM inequalities.

2. Underchoice family 0,1^A,A, A≥2: at final n=A+2, F(0)=1,
F(h)=A for 1≤h<A+1, and root zero activates at A+1. Every earlier height-one
choice excludes its sole lower trial 0, but historical selected equality fails
past the short initial prefix. Final A IS least, predecessor 1, prior sum A,
and no prior height≥A. Thus current all-lower exclusion plus final equality,
even with positive historical underchoices, cannot force superlinear prior
sum or existence of a previous high anchor. This is not ExactHistory.

3. Stable is not least: spikeStableNonleastWord has at every positive-time
choice F_t(a_t-1)=F_t(a_t)=a_t. At its final step counts are
[2,2,3,3,5,5]; 5 is stable but 3 is a smaller fixed point. In particular 4 is
NOT a stable fixed point (F(4)=5); an earlier direct-report phrase 'stable roots
4 and 5' was explicitly corrected by its author. Exhaustive stable-root words
through lengths 1,...,14 numbered
[1,1,1,1,1,1,2,3,3,3,4,5,6,9]. These are finite enumeration observations.

4. Nonleast final stable roots on CANONICAL prehistory: integer-threshold scan
through one-based n=1000 found 5913 stable pairs, 4914 nonleast. At n=879,
S_878=2342, canonical next value 3, but F(218)=F(219)=219. At n=972,
S_971=2597, canonical next value 3, but 222 is stable. Reproducible schema:
generate canonical prefixes with original weak count and least fixed point;
for each n enumerate 1≤h≤n-1, retain F(h-1)=F(h)=h and mark h≠a_n.
Independent literal cross-products agreed with threshold visible SETS at
(n,h)=(9,6),(879,219),(972,222), at both h and h-1. This is finite evidence,
not an infinite large-root family or a refutation of every superlinear power.
No large generated prefix is falsely represented as an embedded small witness.

5. Explicit fixed-observer and cross-observer overloads (spikeWord32):
(n,A,b) = (4,2,1), (8,3,1), (16,10,1), (32,10,1).
Occupation D: 3,7,59,63. Descending interval W: 2,7,49,130.
Mass from selected children with parent delta_i≥A: 1,5,26,111.
At n=16 sources 9,13,15 have NO descending historical parent; at n=32
examples are 28,31. Therefore sourcewise occupation→descent is false.
At n=32 parent i=16 has height 10, delta_i=2, own occupation 8. Its selected
children with delta_j<A are (j,a_j,delta_j,A-delta_j):
(18,2,9,1),(20,3,6,4),(22,3,8,2),(24,4,4,6),(27,4,1,9).
The NONdescending first four alone have load 13>8; the strict descent to 27
is a different case. The same descending historical edge 2→4 is charged at
observers (n,A,delta_2,delta_4,interval mass):
(5,1,3,0,1),(6,2,3,0,2),(8,3,4,2,1),(16,10,8,5,3).
One observer's injectivity cannot be summed over observers with capacity one.

Historical validation: blocker named/reuse checkers directly tested every
original cross-product and every smaller trial through all 32 endpoints.
The threshold evaluator and literal j/k/h evaluator agreed on all 3239
endpoint-height rows through canonical n=80. This validates algorithms on that
finite domain, not universal lemmas. The independent proposed arbitrary-terrain
blocker exhaustive checker (root 0, other entries 0..3, n≤8,h≤5; all entries
0..2,n≤6; weighted A≤6) was NOT executed in the handoff. No PASS is claimed.

6. Infinite relaxed ramp family, spikeRampPrefix r, r≥1. Let T_k=k(k+1)/2,
m=2r+1, prefix 0,(1,...,m),(1,...,m-1),...,(1). Then N=1+T_m,
A=T_(r+1), b=1, N=4A-3r-2<4A. Every historical selected height has EXACT
selfcount and the FINAL A is least. Earlier leastness fails already at a_3=2,
where the true least root is 1; historical unit lowering also fails there.
This is not an arbitrary-prehistory-then-exact orbit, a prescribed orbit, or an
exact seeded trajectory. It is a selfconsistent nonleast history with one
final exact choice.

Substantive infinite certificate: let p_k be the position of peak k. An entry
s in later block 1,...,k occurs at t=p_(k+1)+s. It sees exactly preceding
peak k+1 and the s-1 earlier entries in its own block. Own-block visibility is
collinear. Older nonpeaks are blocked by their own peaks: survival would need
s≥ell+(t-p_ell), impossible. Older peak ell≥k+2 is blocked by peak k+1:
put D=p_(k+1)-p_ell=sum_(v=k+1)^(ell-1)v. Survival would need
D(k+1-s)≤s(ell-k-1), whereas D≥(ell-k-1)(k+1), k+1-s≥1, s≤k give the
strict reverse. Initial ramp selfcounts follow by collinearity.

Final activation thresholds: each nonpeak in block k has threshold 1+T_k;
its immediate successor forces it, and at that height all same-block normalized
q values are -1, later ones smaller. Peak k≥2 has distance 1+T_(k-1) and
threshold ceil(k/2-1/(k-1)). Against later peak ell its real threshold is
(k*ell-2)/(k+ell-1), maximal at ell=k-1. This covers nonpeaks too: for a
height-x point in block ell, q_x+1=(1+T_ell-h)/(1+T_ell-x), hence
q_x≤max(-1,q_peak_ell). Peak 1 activates at 0; root 0 activates at N.
Let s(h)=max({0}∪{k≤m:1+T_k≤h}). The COMPLETE final formula is
F(h)=P_m(h)+T_(s(h))-s(h)+1_(h≥N), with
P_m(0)=2, P_m(1)=3, P_m(h)=min(m,2h) for h≥2.
At A, s(A)=r and F(A)=m+T_r-r=A. For 2≤h<A, s≤r and h≤T_(s+1).
If 2h<m then F(h)≥2h>h; if 2h≥m and s<r then
F(h)-h≥m+T_s-s-T_(s+1)=2(r-s)>0; if s=r then F(h)=A>h.
Together with h=0,1 this excludes EVERY smaller trial, not just A-1.

Since N<4A, this refutes every superlinear LENGTH cost A*g(A)≤C*N with
g(A)→infinity in this relaxed class, including A(A-1)/2≤C(b+1)N.
But S=sum_(k=1)^m T_k=m(m+1)(m+2)/6 ~ (8sqrt(2)/3) A^(3/2).
It does NOT refute the weaker desired SUM cost c*A*log(A+1). Independent
original-predicate finite check for r=1,...,6 verified all historical selected
counts, the full threshold formula for h=0,...,N+1, every smaller final trial,
and N,S. Tuples (r,N,A,S): (1,7,3,10),(2,16,6,35),(3,29,10,84),
(4,46,15,165),(5,67,21,286),(6,92,28,455). Infinite validity rests on the
preceding analytic certificate, not finite survival.
-/

/-- Maximum over a prefix of N vertices, including root zero. -/
def spikePrefixMaximum (N : ℕ) : ℕ := (Finset.range N).sup term

/-- Independent unproved global estimate; not a consequence of local weights. -/
def spikeGlobalBudget : Prop :=
  ∃ C C0 : ℝ, 0 ≤ C ∧ 0 ≤ C0 ∧ ∀ N, 0 < N →
    (partialSum N : ℝ) ≤ 3 * ((N : ℝ) - 1) + C * (spikePrefixMaximum N : ℝ) + C0

/-- A logarithmic g would suffice; a power cost is stronger than necessary. -/
def spikeIsolatedSuperlinearCost : Prop :=
  ∃ (eta : ℝ) (g : ℕ → ℝ) (A0 : ℕ), 0 < eta ∧ eta < 1 ∧
    Filter.Tendsto g Filter.atTop Filter.atTop ∧
    ∀ n, 0 < n → A0 ≤ term n → (term (n - 1) : ℝ) < eta * (term n : ℝ) →
      (term n : ℝ) * g (term n) ≤ (partialSum n : ℝ)

/-- Complete conditional prose implication; BOTH substantial premises are open. -/
def SpikeConditionalMeanObligation : Prop :=
  spikeGlobalBudget → spikeIsolatedSuperlinearCost →
    Filter.Tendsto (fun N => (spikePrefixMaximum N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) ∧
    ∀ eps : ℝ, 0 < eps → ∃ N0, ∀ N, N0 ≤ N →
      (partialSum N : ℝ) / (N : ℝ) ≤ 3 + eps

/-
Conditional bridge (spike_analytic §5): at prefix N choose the FIRST occurrence
r of m=M_N. For m>0, b=a_(r-1)≤m. If b≥eta*m, the production adjacent
cubic bound gives S_(r-1)≥b²+(b³-b)/6≥eta³m³/6. Otherwise the isolated
hypothesis gives S_(r-1)≥m*g(m), for large m. Put
f(m)=min(g(m),eta³m²/6), so f(m)→infinity. The global estimate before r,
weakened using M_(r-1)≤m, gives m(f(m)-C)≤3N+C0. Large m then makes m/N
arbitrarily small; bounded exceptional m also give m/N→0. This covers EVERY
prefix, not only record times. Divide the global estimate by N to obtain the
mean conclusion. For isolated cost c*A^p with p>1, q=min(3,p)>1 and
K=min(c,eta³/6) give K*m^q≤3N+C*m+C0, hence M_N=O(N^(1/q)). Neither
isolated superlinear cost nor global budget has been proved here.

Earlier rejected shortcuts, not used above: local hull-gap mass U≥2e fails
at one-based n=112 on [96,107] (14<16), and n=3984 on [3899,3968]
(36<116). The tail h(h+1)(m_h-1)≤2L fails at N=32,L=31,h=8,m_h=2:
72>62; the constant-three variant separately fails at zero-based L=47,h=8,
m_h=3 (144>141). The latter is a reported larger-prefix witness, not rechecked
by this file's small-word test. Nonleast n=9 carry -7 does not refute a canonical
carry theorem, but forbids treating arbitrary stable history as canonical.
Planarity or a dense-graph slogan supplies no missing weighted-to-unweighted
conversion. Neighboring C4, ADT2, seeded/global and low-block results remain
with their owners, not silently assumed here.

Validation record for this retention:
* Managed `lake env bash -c 'export LEAN_PATH=<parent build lib>:$LEAN_PATH;
  lean Proofs/Sorry/Combinatorics/A400000SpikeHistory.lean'` is the targeted
  elaboration command. The parent build lib is
  /home/exedev/.yah/jj/01a175cf-eeff-7de7-92c0-2b67c70a3fe2/workspaces/dispatch-HfxLQdm/.lake/build/lib/lean.
  Initial exit 1: four unbound-index errors revealed sum/subtraction precedence.
  All subtraction summands were parenthesized, including two silent scope risks;
  the corrected file passed exit 0 before this final documentation/bridge addition.
  Final command/status is also returned in the owner report.
* Managed Python 3 original-predicate rerun exited 0: all 31 positive endpoints
  of spikeWord32 had selected equality AND every lower trial excluded; full n=8
  and n=16 count rows, n=8 fan, D_8=4 and D_16=49; all r=1,...,6 ramp historical
  selfcounts, final count formula for every h=0,...,N+1, final leastness, N,S.
  The checker computed each source by testing EVERY intermediate k with integer
  (n-i)*a_k≤(n-k)*a_i+(k-i)*h, and slopes with exact Fraction arithmetic.
  This rerun does NOT revalidate the old n≤1000 scan, 3239-row audit, stable-word
  enumeration, blocker-load tables, n=112 observations, or any universal claim.
* No production proof changed. No new theorem, axiom, or admission is declared.
  Formal proofs of all Obligation declarations remain explicit gaps; full-library
  compilation and production axiom checking were not claimed for this Sorry file.
-/

end

end Candidates.A400000Research
