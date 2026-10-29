import Sorry.Combinatorics.A400000ResearchInterface

/-!
# A400000: strict-hull accounting and the unpaid historical budget

Research retention, not a proof of the mean bound. Every `...Obligation` below is
an explicitly quantified proposition DEFINITION, not a theorem, axiom, or
assumption made available to production. Evidence categories are stated beside
the definitions. In particular, the boundary estimate and accounting have
complete audited prose proofs awaiting formalization; C4 and its packing step
remain conjectural. Compilation of this file proves none of those propositions.

Index ledger: `term j = a_(j+1)`; `N` is a NUMBER OF POINTS, including root 0.
`strictHull N` is after indices 0,...,N-1; insertion `n` uses `strictHull n`.
A historical extra at (j,n) is classified against THAT old hull, never against
the final hull. A current gap [r,s) owns its left endpoint and excludes its
right endpoint. `intervalSum r s` includes r+1,...,s, the opposite endpoint
convention required by the excursion identity. All bank subtraction is in ℤ.

Provenance: audit ATGcqKf seq101, early BXkSDTA seq56, middle GAedfKm seq70,
late cmYbQNW seq40 in session 01a175cf; consolidated handoff
`/tmp/a400000_audit_lane_handoffs_01a175cf.txt`. Exact sources include
`/tmp/removal-ancestry-round2-handoff.txt`, `/tmp/c4_actual_final_ledger_01a175cf.txt`,
`/tmp/c4_actual_support_interface_01a175cf.txt`, and the C4 finite result packets.
These paths supplement, not replace, the mathematics retained here.
-/

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility
open scoped BigOperators

noncomputable section

/-- Signed orientation: nonnegative means the middle vertex must be popped
from an upper hull. In particular, collinear intermediate vertices are removed. -/
def hullCross (x : ℕ → ℕ) (a b c : ℕ) : ℤ :=
  ((b : ℤ) - a) * ((x c : ℤ) - x b) -
    ((x b : ℤ) - x a) * ((c : ℤ) - b)

/-- Stack is newest-first. Remove b when slope(a,b) ≤ slope(b,n).
Weak visibility is NOT made strict by this strict-hull tie convention. -/
def hullPop (x : ℕ → ℕ) (n : ℕ) : List ℕ → List ℕ
  | b :: a :: rest =>
      if 0 ≤ hullCross x a b n then hullPop x n (a :: rest)
      else b :: a :: rest
  | stack => stack

/-- Chronological strict upper hull of a supplied terrain's first N points. -/
def strictHullOf (x : ℕ → ℕ) (N : ℕ) : List ℕ :=
  ((List.range N).foldl (fun stack n => n :: hullPop x n stack) []).reverse

def strictHull (N : ℕ) : List ℕ := strictHullOf term N

def hullSize (N : ℕ) : ℕ := (strictHull N).length

/-- Consecutive CURRENT vertices; arbitrary historical visible edges do not
satisfy the frozen-gap or autonomous-gap contracts. -/
def CurrentHullGap (N r s : ℕ) : Prop :=
  r < s ∧ s < N ∧ ∃ before after : List ℕ,
    strictHull N = before ++ r :: s :: after

/-- Selected-visible, but already absent from the hull BEFORE insertion n. -/
def ExtraEdge (j n : ℕ) : Prop := selectedEdge j n ∧ j ∉ strictHull n

noncomputable def extraCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun j => ExtraEdge j n)).card

/-- Includes insertion 0 with its empty source set; thus E_0=E_1=0. -/
noncomputable def extraTotal (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, extraCount n

def poppedCount (n : ℕ) : ℕ := hullSize n + 1 - hullSize (n + 1)

noncomputable def hullBank (N : ℕ) : ℤ :=
  (N : ℤ) - hullSize N - extraTotal N

/-- Historical debits owned by source interval [r,s), with observer n<N. -/
noncomputable def gapCharges (N r s : ℕ) : ℕ := by
  classical
  exact ∑ n ∈ Finset.range N,
    ((Finset.range n).filter (fun j => r ≤ j ∧ j < s ∧ ExtraEdge j n)).card

noncomputable def gapBank (N r s : ℕ) : ℤ :=
  (s : ℤ) - r - 1 - gapCharges N r s

noncomputable def sourceUses (N j : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun n => ExtraEdge j n)).card

noncomputable def unusedOffHull (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter
    (fun j => j ∉ strictHull N ∧ sourceUses N j = 0)).card

/-- Natural subtraction is intentional ONLY for the nonnegative repeats
beyond the first; the bank itself is signed. -/
noncomputable def repeatOffHull (N : ℕ) : ℕ := by
  classical
  exact ∑ j ∈ Finset.range N,
    if j ∈ strictHull N then 0 else sourceUses N j - 1

def UnusedMinusRepeatsObligation : Prop :=
  ∀ N : ℕ, hullBank N = (unusedOffHull N : ℤ) - repeatOffHull N

/-- Exact identities, complete prose proofs, not yet kernel proofs here.
The actual hull sources visible at insertion n are tangent survivor plus the
popped suffix. Every other visible source is counted by e_n. A hull source is
not charged as extra on the insertion that pops it. Telescoping hull sizes,
starting H_1=1, yields S_N=2N-1-H_N+E_N. Each off-hull source supplies one
initial token and spends one token on EACH later selected appearance, so bank
can be negative and repeated appearances are not renewed resources. -/
def HullAccountingObligation : Prop :=
  (∀ n : ℕ, 0 < n → term n = 1 + poppedCount n + extraCount n) ∧
  (∀ N : ℕ, 0 < N →
    (partialSum N : ℤ) = 2 * (N : ℤ) - 1 - hullSize N + extraTotal N) ∧
  (∀ N : ℕ, 0 < N →
    (partialSum N : ℤ) = 3 * (N : ℤ) - 1 - 2 * hullSize N - hullBank N)

def SourceBankIdentityObligation : Prop :=
  ∀ N : ℕ, 0 < N → hullBank N =
    ∑ j ∈ Finset.range N,
      if j ∈ strictHull N then 0 else (1 : ℤ) - sourceUses N j

/-!
## Paid unconditional boundary proof and exact asymptotic equivalence

For the first N≥1 canonical points, 0≤a_j≤N-1 by production leastness and
source count. The upper chain is concave, so its heights are unimodal. Its
horizontal variation is N-1 and its vertical variation is at most 2(N-1);
total edge ℓ¹-length is ≤3(N-1). Divide each integer displacement (u,v), u>0,
by gcd(u,|v|). Strict decreasing slopes give DISTINCT primitive directions,
including at most one horizontal direction. For u+|v|≤R the number even
without the coprimality restriction is
  ∑_{u=1}^R (2(R-u)+1) = R².
Each remaining edge consumes at least R+1 of the available ℓ¹-length.
This proves the displayed bound for every integer R≥1, without a height-growth
or mean-height hypothesis. Taking R of order N^(1/3) gives O(N^(2/3)).

The exact identity then gives S_N/N - (2+E_N/N) = -(1+H_N)/N →0.
Thus limsup S_N/N = 2+limsup E_N/N (also for infinite extended limsup).
The original ≤3 target is EQUIVALENT to E_N≤N+o(N), not merely implied by it.
Here epsilon formulations avoid treating an unspecified o(N) as an object.
Evidence: complete prose proofs KjQFCeX seq44,93; bWRpWAx seq56;
independently consolidated in final audit §5. Not newly Lean-checked.
-/

def PrimitiveDirectionBoundaryObligation : Prop :=
  ∀ N R : ℕ, 0 < N → 0 < R →
    (hullSize N : ℝ) - 1 ≤ (R : ℝ)^2 + 3 * ((N : ℝ) - 1) / (R + 1)

def HullBoundaryOrderObligation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    (hullSize N : ℝ) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)

def HullMeanTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (partialSum N : ℝ) ≤ (3 + ε) * N

def OffHullAsymptoticBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (extraTotal N : ℝ) ≤ (1 + ε) * N

def HullBoundaryNegligibleObligation : Prop :=
  Filter.Tendsto (fun N : ℕ => (hullSize N : ℝ) / N)
    Filter.atTop (nhds 0)

/-- Exact normalized asymptotic identity, stronger than a one-way bound.
The value at N=0 is immaterial to the limit. -/
def NormalizedHullIdentityObligation : Prop :=
  Filter.Tendsto (fun N : ℕ =>
    (partialSum N : ℝ) / N - (2 + (extraTotal N : ℝ) / N))
    Filter.atTop (nhds 0)

/-- Paid equivalence awaiting formalization; neither side is established. -/
def OffHullTargetEquivalenceObligation : Prop :=
  HullMeanTarget ↔ OffHullAsymptoticBudget

/-- Stronger pointwise sufficient bank target, OPEN, not an independent
potential discovered by rewriting the same sum identity. It gives S_N≤3N. -/
def PointwiseBankBudget : Prop :=
  ∀ N : ℕ, 0 < N → -2 * (hullSize N : ℤ) - 1 ≤ hullBank N

/-!
## Frozen current gaps: exact least autonomy, not selected equality alone

Permanent removal parent is the tangent survivor when a vertex is popped;
links are never reassigned. Visibility of a removed source implies visibility
of its permanent ancestor for EVERY later observer height. Current root
components are contiguous [r,s), with the final root a singleton. A suffix
merge absorbs exactly those components, giving B_new=∑B_old+p-e.

If r survives through s, every actual insertion t in (r,s] excludes every
source before r. Monotonicity excludes them at ALL smaller trials too. The
local suffix therefore equals the exact autonomous seeded least-choice orbit
from term r: equality at the chosen trial and exclusion of every lower trial
are both inherited. A later extra appearance sourced in [r,s) would make r
visible and pop s, contradicting that r,s are still consecutive current roots.
Thus historical source charges in a CURRENT gap freeze at its right endpoint.
Telescoping the local p/e account gives B=3(s-r)-2-∑_{r<t≤s}a_t.
This is not valid for an arbitrary old visible edge, arbitrary terrain, or a
nonleast historical branch. YBqMlyz seq62,68; ancestry handoff §§1,5.
-/

def CurrentGapAutonomyObligation : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s →
    ∀ t : ℕ, t ≤ s - r → term (r + t) = seededTerm (term r) t

def CurrentGapAllLowerTrialsObligation : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s →
    ∀ t h : ℕ, 0 < t → t ≤ s - r → h ≤ term (r + t) →
      count ((List.range (r + t)).map term) h =
        count ((List.range t).map (seededTerm (term r))) h

def CurrentGapFrozenChargesObligation : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s →
    gapCharges N r s = gapCharges (s + 1) r s

def CurrentGapExcursionIdentityObligation : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s →
    gapBank N r s = 3 * ((s : ℤ) - r) - 2 - intervalSum r s

/-- Signed C4 credit. The one-based U(r,s) has identical formula after shifting
both endpoints down by one. -/
def hullCredit (r s : ℕ) : ℤ :=
  3 * ((s : ℤ) - r) - 1 - intervalSum r s - term s + term r

/-- Actual canonical C4, OPEN. Universal seeded C4 is FALSE (H15,L39).
The seed counterexample is not an actual-orbit counterexample. -/
def CanonicalC4 : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s → 0 ≤ hullCredit r s

/-- Affected old gaps, precisely: both endpoints lie in the old visible hull
suffix. This avoids silently treating all historical visible edges as gaps. -/
noncomputable def affectedGaps (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range n).product (Finset.range n)).filter
    (fun rs => CurrentHullGap n rs.1 rs.2 ∧
      selectedEdge rs.1 n ∧ selectedEdge rs.2 n)

noncomputable def affectedCredit (n : ℕ) : ℤ :=
  ∑ rs ∈ affectedGaps n, hullCredit rs.1 rs.2

/-- Tangent is the least currently visible old-hull index. -/
def TangentAt (n q : ℕ) : Prop :=
  q ∈ strictHull n ∧ selectedEdge q n ∧
    ∀ j : ℕ, j ∈ strictHull n → selectedEdge j n → q ≤ j

/-- Exact local bank merge for the CURRENT newly born gap. The old affected
gaps are historical components of the old hull, not final-hull intervals. -/
def GapBankMergeObligation : Prop :=
  ∀ n q : ℕ, 0 < n → TangentAt n q →
    gapBank (n + 1) q n =
      (∑ rs ∈ affectedGaps n, gapBank n rs.1 rs.2) + poppedCount n - extraCount n

/-- Paid exact transfer, not payment. With q=h0<...<hp=n-1, these are
exactly p old gaps. The alternative form is ∑U_old+a_(n-1)-a_n+1-e.
Empty affected suffix p=0 has sum 0. Initial n=0 has no gap. -/
def CreditTransferIdentityObligation : Prop :=
  ∀ n q : ℕ, 0 < n → TangentAt n q →
    hullCredit q n = affectedCredit n + (term (n - 1) : ℤ) -
      poppedCount n - 2 * extraCount n

/-- The precise unpaid geometric/historical packing inequality. Defining U or
knowing only U_old≥0 does NOT prove this inequality. -/
def C4PackingObligation : Prop :=
  ∀ n : ℕ, 0 < n →
    (poppedCount n : ℤ) + 2 * extraCount n ≤
      (term (n - 1) : ℤ) + affectedCredit n

/-- Paid p=0 case: ancestor closure forces e=0 because tangent n-1 owns a
singleton. Hence a_n=1 and new U=term(n-1)≥0. -/
def ZeroPopCreditObligation : Prop :=
  ∀ n : ℕ, 0 < n → poppedCount n = 0 →
    extraCount n = 0 ∧ term n = 1 ∧ hullCredit (n - 1) n = (term (n - 1) : ℤ)

/-- Signed telescoping is essential: ∑(a_s-a_r-1)=a_last-(H_N-1),
since a_root=0. Replacing the signed change by its positive part loses this
transfer. Conditional bridge, complete prose proof, not a proof of C4. -/
def C4GlobalTransferObligation : Prop :=
  CanonicalC4 → ∀ N : ℕ, 0 < N →
    (extraTotal N : ℤ) ≤ (N : ℤ) - term (N - 1) - 1 ∧
    (partialSum N : ℤ) ≤ 3 * (N : ℤ) - 2 - hullSize N - term (N - 1)

/-- C2 is weaker and still conjectural; positive descent is meaningful here,
unlike the signed C4 escrow. -/
def HeightDropBankC2 : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s →
    -max ((term r : ℤ) - term s) 0 ≤ gapBank N r s

def prefixMaximum (N : ℕ) : ℕ := (Finset.range N).sup term

def SublinearMaximumObligation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (prefixMaximum N : ℝ) ≤ ε * N

/-- C2 alone only gives E_N≤N-H_N+M_N-a_last. The EXTRA hypothesis
M_N=o(N) is unpaid; no sublinear maximum follows just from a lower history
cost. C4 has no such additional growth hypothesis. -/
def C2ConditionalTransferObligation : Prop :=
  HeightDropBankC2 → SublinearMaximumObligation → OffHullAsymptoticBudget

/-!
## Refuted local banks and failed ticket conversions (finite certificates)

All labels in this paragraph are ONE-BASED. A full checker must regenerate
canonical least choices, classify each edge using its historical OLD hull,
list ALL debits owned by [r,s), and check current consecutiveness. Scalar bank
values alone do not certify these failures. Curated data/provenance is indexed
by `Programs/Combinatorics/A400000EvidenceData.json`. Its explicit entries,
not this comment, specify which bounded inputs are retained. In particular,
this module does not pretend its inline arithmetic contains the complete
10000-term prefix or every historical debit list from the original packets.

* C1, B≥0: first failure n1262. Old hull [1,2,16,112,1246,1261],
  q1246 of height111, chosen height11, p1,e9, carried bank6;
  B_new=6+1-9=-2. Trial counts h=0..11 are
  [2,3,4,4,5,6,8,8,9,11,11,11]. Thus all h<11 are excluded.
* C3, B≥-floor(sqrt L): n1291, gap [1246,1291), L45,
  capacity44, historical debit count52, B=-8<-6. Trial row h0..11:
  [2,3,4,5,6,6,7,8,9,11,11,11].
* Separate coefficient-TWO C3: n2783, [2721,2783), L62,
  capacity61, debits81, B=-20<-2*7=-14. Chosen height18; h0..18:
  [2,3,4,5,7,7,7,8,9,11,12,14,14,16,17,17,17,18,18].
* C5, isolated negatives paid by immediate predecessor: n9693 has consecutive
  gaps [9395,9677), [9677,9693), banks -4,-2, heights97,43,11.
  The earlier gap [7088,9395) has bank171. Newest capacity15 minus17
  debits=-2; old last bank6 plus1 minus9=-2. Thus both isolation and
  immediate-neighbor payment are FALSE, not open alternatives to C4.
New-vertex bank and tangent-component bank differ by storage-index shift;
they are not independent surviving potentials. Source: EanjJCm seq66,81,111;
round2_potential_{C1_first_failure,C3_coeff1_failure,C3_result,C5_isolation_failure}.json.

For h0<...<hp affected hull, e_i extras in [h_i,h_(i+1)),
T_k=∑_{i<k}(U_i-1-2e_i). Proposed T_k≥-1 is OPEN; U_new=a_last+T_p.
Do not replace it by per-gap payment: n112 gap[96,107] has U14,e8;
n3984 gap[3899,3968] has U36,e58. Historical edges are not current gaps:
U(3,4)=-1, U(4,16)=-1, U(6,16)=-4. At hypothetical height8 over the
actual prefix through8, insertion9 sees8 and terminal T=-7, but actual choice
is1. Integer clearance Δ≥k-j does not mean one vertical unit at EVERY point:
edge2→4 passes at height1.5 above height1 at3. On canonical word
[0,1,1,2,1,2,1,3], insertion8 sees4,6,7; incoming clearance of source6 is3,
but old edge6→7 clearance is1. The paid weighted identity is
7/4=(1/4)*1+(1/2)*3. Dropping distance weights or identifying incoming
clearance with historical edge capacity is invalid. Source c4_credit_handoff,
mAxSNNM seq57,61; YBqMlyz seq81,83,87.
-/

/-- Explicitly rejected C1 and square-root family, retained as failed targets,
not used by any conditional bridge. -/
def RejectedNonnegativeGapBanks : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s → 0 ≤ gapBank N r s

def RejectedWidthBankAllowance (c : ℕ) : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s →
    -((c * Nat.sqrt (s - r) : ℕ) : ℤ) ≤ gapBank N r s

/-- Also FALSE: every negative current gap has a nonnegative immediate-left
neighbor whose bank pays it. Its existence requirement handles first gaps
rather than hiding a boundary exception. -/
def RejectedNeighborBankPayment : Prop :=
  ∀ N r s : ℕ, CurrentHullGap N r s → gapBank N r s < 0 →
    ∃ p : ℕ, CurrentHullGap N p r ∧ 0 ≤ gapBank N p r ∧
      -gapBank N r s ≤ gapBank N p r

/-!
## C4 exact finite evidence: ten million is not a universal proof

Historical executables /tmp/c4_actual_01a175cf.cpp and
/tmp/c4_actual_transfer_01a175cf.cpp reached N=10,000,000:
9,999,999 creation events (one-based2..10m), 9,999,984 affected-prefix tests,
min U=0 only on boundary [1,2], min T=-1; S=29,328,290, mean2.932829.
Initial n1 hull[1] has no gap. Maximum observed hull size28 at n6,180,001;
final size16 (15 gaps). Corrected n16 data, NOT the earlier handwritten row:
U=[1,3,4,3,2], e=[0,1,2,1,0], T=[0,0,-1,-1,0].

Generator/checker contract:
1. Visibility = weak right-to-left slope records; support equality descends to
   leaves. Dyadic upper-hull blocks may be skipped only on STRICT failure.
2. Least search jumps h←F(h). Monotonicity of F, not of F(h)-h, proves every
   skipped q in [h,F(h)-1] impossible: F(q)≥F(h)>q.
3. Independent literal j,k predicates checked every trial0..n-1 and complete
   visible sets / least choices through n80. This is NOT ten million literal
   all-trial verifications.
4. Historical off-old-hull classification and independent direct source-debit
   banks checked through10000, including89572 gap states. This is distinct
   from the optimized creation/prefix scan through10m.
5. Signed __int128 for all geometry, sums, banks, debits; general generator
   program limit N≤10^9. For the actual10m run products≤10^14 and total debit
   count<5*10^13, well below 2^127. Strict hull cross≥0 pops collinear middles.
Record certificates include full selected sets and skipped-trial intervals.
Earlier exact-sequence packet reports record height mass3889 and positive
record excess3871; earlier hand totals were corrected. No rerun of this large
experiment is claimed by this retention module.
-/

/-!
## Historical nonleast branch: an induction counterexample, not canonical C4

Follow actual choices through one-based61; set a62=15 instead of least2;
then resume EXACT least choices. F62(14)=F62(15)=15, so fixed-point and unit
lowering survive, but historical leastness does not. New hull[1,2,16,62],
credits[0,1,8]. All current gaps nonnegative through100. At101 the exact least
choice is26; complete counts h0..26:
[2,2,3,4,5,6,7,9,11,12,13,13,16,17,17,18,19,19,21,21,23,24,25,26,26,26,26].
New hull[1,2,16,101], sum a17..a101=239 and
U(16,101)=255-1-239-26+10=-1, while U(2,16)=1.
Affected credits[8,25,8,3], extras[1,15,5,0], ticket increments[5,-6,-3,2],
prefixes[5,-1,-4,-2]; newU=44+1-4-42=-1.

Thus all past C4 + historical fixed/lowering + CURRENT full leastness does not
close induction. The branch satisfies the current hull-barrier restriction
too. It is NOT ExactHistory, NOT an exact seeded trajectory, and NOT a
canonical counterexample. Independent literal regeneration: imgmeXN seq32;
CITmeRa seq87,94; c4_relaxed_history_branch_result.json and independent/parent
checkers. A smaller separate failure with only final nonleast choice is word
[0,1,1,2,1,2,1,3,6], final hull[1,2,9] one-based; U(2,9)=-1.
Its first8 terms are canonical; F9(h0..8)=[1,1,1,1,3,6,6,7,8]; least is1,
not6. Neither example refutes an implication assuming full historical leastness.
-/

/-!
## Strict support-slope interface and the nonembedding boundary

At zero-based birth r>0 put H=term r and
m=min_{j<r}(H-term j)/(r-j). Before the root pops, (H,m) completely determines
its future suffix as the autonomous seedH orbit. Precisely: root r survives
through local time L iff EVERY (b_t-H)/t<m, 1≤t≤L. Equality POPS the root.
For L=0 the conjunction is empty. At r=0 no incoming slope exists, so do not
silently assign it a finite value. For a trial h<H+mt, root r blocks every
pre-root j, since (r+t-j)H>t*a_j+(r-j)h. All counts through the selected
endpoint therefore agree, giving exact leastness by induction; at first
crossing no smaller trial is fixed and r pops. No autonomy assertion at or
after crossing. At birth, unit lowering prevents two minimizing sources.

Canonical birth r=1 has H=m=1. The universal bound b_t≤t gives
(b_t-1)/t<1 forever, so canonical continuation is seed1 and permanent boundary
one-based[1,2] has U0. Any actual failure must be a NONROOT seed1 gap.

Seed15's bad root gap L39 has endpoint24, sum113, U=-6, outgoing slope3/13;
max preterminal slope=-9/31. The literal canonical prefix through one-based112
has height19 and no height15. Consequently every actual height15 birth is
later than112 and has m≤(15-19)/(r-112)<0. Its rising bad gap cannot embed at
ANY future actual birth. Near embeddings r4533 and9783 match38 steps then at
local trial24 see27 (including3 pre-root sources), yielding actual29 and27.
This is an exact all-future nonembedding argument from bounded prefix data,
not merely failure to find an embedding in a scan. Actual realizability of
(H,m) is a distinct obligation; birth rank constraints do not certify history.

Current leastness does imply this additional paid barrier: for affected old
edge v<w, extend its support line to n, let θ=max(0,ceil L(n)); then
θ≤#{currently visible j≥w}. At θ-1 all earlier sources are blocked; leastness
forces the count. It does not pay HISTORICAL extra charges. Source CITmeRa
seq37,49; YEqBtix seq61; jAxNocO seq62,66, support_h15_certificate.json.
-/

/-!
## Open exact-seeded negative-nonroot propagation candidate

This is an OPEN candidate, not a theorem or an input to any proved bridge.
For EVERY fully exact autonomous seeded orbit b_t=seededTerm H t (including
all historical least choices), suppose p<r<s are consecutive vertices of its
current strict upper hull after insertion t, with r>0. Define the signed gap
credit by
  U_b(u,v)=3*(v-u)-1-sum_{u<k<=v} b_k-b_v+b_u.
The proposed implication is U_b(r,s)<0 -> U_b(p,r)<0. Root gaps r=0 are
excluded; every nonroot gap has that immediate-left neighbor. This is about
credit on current consecutive gaps, not arbitrary historical visible edges
or the different raw gapBank. The incoming gap, while its right endpoint
survives, retains its endpoints and terrain sum, hence its credit. If the
candidate were proved, the canonical permanent initial gap of credit0
would rule out negative gaps by propagation to the left and yield C4.

Historical finite evidence is sharply limited: seeds H=0,...,512, times
1,...,4096 gave 2,101,248 insertions with no observed violation, but ONLY ONE
discriminating negative-nonroot birth: H=15,t=2117, incoming credit -6 and
new child credit -44. The 1980 negative occurrences mostly count persistence
of that one gap; high-seed tests were vacuous. Do not report 1980 independent
birth tests or infer universality from the insertion count. Low-checker
literal equivalence covered256; current hull triples were scanned through
4096. These are historical executed checks, NOT a new run or Lean proof.

The nonleast branch documented above, whose negative child has positive
parent credit, does not refute this exact-seeded candidate: its single
historical nonleast insertion violates the essential feasible class.
Provenance: consolidated audit cmYbQNW section9, lines1441--1445; CITmeRa
support interface36/37 and correction48/49; c4_actual_final_ledger_01a175cf.txt
(candidate and finite-test coverage), c4_actual_support_interface_01a175cf.txt.
The inline statement, witness credits and coverage distinction are retained
independently of those scratch locators. No global funding is thereby proved.
-/

/-- Use finite minimum on the nonempty range, with a harmless r=0 convention
excluded by the survival obligation. Rational differences are signed. -/
noncomputable def incomingSupport (r : ℕ) : ℚ :=
  ((List.range r).map (fun j =>
    ((term r : ℚ) - term j) / ((r : ℚ) - j))).foldl min
      ((term r : ℚ) / r)

def RootSurvives (r L : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ L → r ∈ strictHull (r + t + 1)

def StrictSupportAutonomyObligation : Prop :=
  ∀ r L : ℕ, 0 < r →
    (RootSurvives r L ↔ ∀ t : ℕ, 0 < t → t ≤ L →
      ((seededTerm (term r) t : ℚ) - term r) / t < incomingSupport r) ∧
    (RootSurvives r L → ∀ t : ℕ, t ≤ L →
      term (r + t) = seededTerm (term r) t)

/-!
## Residual graph, forests, record rays: exact reductions, no renewal funding

For the undirected extra graph on ALL N vertices, including isolated ones,
let T_N count tree components and D_N=∑_C max(|E(C)|-|V(C)|,0).
A tree contributes -1 to E-V; a unicyclic component 0; every other component
its positive surplus. Hence E_N-N=D_N-T_N EXACTLY. Missing transfer:
D_N≤T_N+o(N). Calling a component residual does not supply one token per edge.

Extras are not a pseudoforest: one-based vertices18,20,24,32, heights2,3,4,10,
have edges(18,20),(20,24),(24,32),(20,32),(18,32), real thresholds2,3,4,6,9.
Four vertices and five edges defeat component-local one-token funding.
The stronger three-forest sparsity fails at prefix197 on
U={181,183,184,185,186,187,189,190,191,192,197}, |U|11,e(U)31>3*11-3.
Minimality is supported by a partition of ALL494 selected prefix196 edges
into THREE forests (/tmp/round2_density_forest_N196.tsv), not just search
failure. The claimed first3|U|-6 violation at32 had only PROVISIONAL
minimality. Do not promote that separate claim. FcXtKFn seq49; ZDVlDSH seq83;
round2_density_parent_audit.json. The compact witness/forest preservation
status is indexed in `Programs/Combinatorics/A400000EvidenceData.json`; a
certificate claiming the minimal prefix must preserve and check BOTH the197
witness and the196 partition. The contract below makes that requirement exact.

For record (r,H), one-based notation, before next strict record s, for j<r:
d_j=max_{j<k≤r}(a_k-a_j)/(k-j)>0,
x_j=a_j+(r-j)d_j-H≥0,
q_j(r+t)=H+x_j+t*d_j, 1≤t≤s-r.
With C_t(h) the visible suffix count and R_t(z)=#{j<r:x_j+t*d_j≤z},
F_(r+t)(h)=C_t(h)+R_t(h-H) EXACTLY. A suffix-only or rounded histogram
model loses old sources that reactivate above H. Also s-r≥H+1.
Set D_r=3(r-1)-S_(r-1)-H,
T_r(t)=∑_{n=r}^{r+t-1}(a_n-3)-H. Then
S_(r+t-1)-3(r+t-1)=T_r(t)-D_r.
Uniform T_r(t)≤D_r+C would suffice; completed-record-block funding does NOT
control unfinished blocks. Simpler T≤0 is false at (r,H,t,T)=
(1246,111,148,5),(2721,148,90,17),(3984,165,62,12).
Source cgTteqn seq70,76; consolidated KjQFCeX seq93.

A distinct forest/ancestry fact is ancestor closure of visible off-hull sets,
not bounded reuse. Permanent-parent implications hold for every observer
height, and crossing-edge real-threshold order is strict even when integer
ceilings tie. Those geometry declarations belong to the companion fan module;
no forest decomposition here silently funds an unweighted global edge bound.
-/

/-- A finite graph certificate may use this exact selected edge set. Ordered
pairs have their earlier endpoint first; isolated vertices are not discarded. -/
noncomputable def selectedPrefixEdges (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range N).product (Finset.range N)).filter
    (fun e => selectedEdge e.1 e.2)

noncomputable def inducedEdgeCount (E : Finset (ℕ × ℕ)) (U : Finset ℕ) : ℕ := by
  classical
  exact (E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card

/-- For a simple undirected edge set represented by ordered endpoints, this
subset criterion is exactly acyclicity, not a traversal heuristic. The edge
format and domain checks remain part of the certificate contract. -/
def ForestSubsetContract (E : Finset (ℕ × ℕ)) (V : Finset ℕ) : Prop :=
  (∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V) ∧
    ∀ U : Finset ℕ, U ⊆ V → U.Nonempty → inducedEdgeCount E U ≤ U.card - 1

/-- The retained prefix196 partition must satisfy this contract for its three
literal edge classes; it is not a universal three-forest assertion. -/
def ThreeForestPartitionContract (N : ℕ) (F₀ F₁ F₂ : Finset (ℕ × ℕ)) : Prop :=
  Disjoint F₀ F₁ ∧ Disjoint F₀ F₂ ∧ Disjoint F₁ F₂ ∧
    F₀ ∪ F₁ ∪ F₂ = selectedPrefixEdges N ∧
    ForestSubsetContract F₀ (Finset.range N) ∧
    ForestSubsetContract F₁ (Finset.range N) ∧
    ForestSubsetContract F₂ (Finset.range N)

/-- FALSE at prefix197. The universal property is named to prevent confusing
the successful finite196 certificate with a general graph sparsity theorem. -/
def RejectedThreeForestSparsity : Prop :=
  ∀ N : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.range N → U.Nonempty →
    inducedEdgeCount (selectedPrefixEdges N) U ≤ 3 * (U.card - 1)

/-- Given the ACTUAL component counts of the full N-vertex extra graph, this
is the remaining residual budget. Graph identification is a separate contract;
free functions called D and T cannot by themselves certify that contract. -/
def ResidualRenewalBudget (D T : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (D N : ℝ) ≤ T N + ε * N

def ResidualIdentityContract (D T : ℕ → ℕ) : Prop :=
  ∀ N : ℕ, (extraTotal N : ℤ) - N = (D N : ℤ) - T N

def ResidualTransferObligation : Prop :=
  ∀ D T : ℕ → ℕ, ResidualIdentityContract D T →
    ResidualRenewalBudget D T → OffHullAsymptoticBudget

/-- Strict positive record, with the root explicitly excluded. -/
def HullStrictRecord (r : ℕ) : Prop :=
  0 < r ∧ ∀ j : ℕ, j < r → term j < term r

/-- Exact maximum slope from source j through record r. The initializer is
itself the k=r candidate whenever j<r, so negative values are not clipped. -/
def recordRaySlope (r j : ℕ) : ℚ :=
  ((List.range (r - j)).map (fun u =>
    ((term (j + u + 1) : ℚ) - term j) / (u + 1))).foldl max
      (((term r : ℚ) - term j) / ((r : ℚ) - j))

def recordRayOffset (r j : ℕ) : ℚ :=
  (term j : ℚ) + ((r : ℚ) - j) * recordRaySlope r j - term r

noncomputable def oldRecordRayCount (r t h : ℕ) : ℕ := by
  classical
  exact ((Finset.range r).filter (fun j =>
    recordRayOffset r j + t * recordRaySlope r j ≤ (h : ℚ) - term r)).card

/-- The local list includes the record as position zero and excludes observer t. -/
noncomputable def suffixRecordCount (r t h : ℕ) : ℕ :=
  count ((List.range t).map (fun i => term (r + i))) h

/-- Paid representation until and INCLUDING observation of the next record:
only the already inserted intermediate suffix must be ≤H. No approximation
of the two-dimensional (offset,slope) population is authorized. -/
def RecordRayRepresentationObligation : Prop :=
  ∀ r t : ℕ, HullStrictRecord r → 0 < t →
    (∀ u : ℕ, r < u → u < r + t → term u ≤ term r) →
    (∀ j : ℕ, j < r →
      0 < recordRaySlope r j ∧ 0 ≤ recordRayOffset r j) ∧
    (∀ h : ℕ, count ((List.range (r + t)).map term) h =
      suffixRecordCount r t h + oldRecordRayCount r t h)

def RecordSpacingObligation : Prop :=
  ∀ r s : ℕ, HullStrictRecord r → HullStrictRecord s → r < s →
    (∀ u : ℕ, r < u → u < s → term u ≤ term r) → term r + 1 ≤ s - r

def recordDeficit (r : ℕ) : ℤ :=
  3 * (r : ℤ) - partialSum r - term r

def recordTerminalExcess (r t : ℕ) : ℤ :=
  (∑ n ∈ Finset.Ico r (r + t), ((term n : ℤ) - 3)) - term r

def RecordExcessIdentityObligation : Prop :=
  ∀ r t : ℕ,
    (partialSum (r + t) : ℤ) - 3 * ((r : ℤ) + t) =
      recordTerminalExcess r t - recordDeficit r

/-- OPEN uniform control, including UNFINISHED record blocks. Earlier
completed-block estimates and exact frozen gaps do not establish this. -/
def RecordRayRenewalObligation : Prop :=
  ∃ C : ℤ, ∀ r t : ℕ, HullStrictRecord r → 0 < t →
    (∀ u : ℕ, r < u → u < r + t → term u ≤ term r) →
    recordTerminalExcess r t ≤ recordDeficit r + C

/-!
Coverage ledger: strict stack/ties → `hullCross`,`hullPop`,`strictHullOf`;
historical accounting → `ExtraEdge`,`HullAccountingObligation`, source bank;
unconditional boundary/equivalence → primitive/order/target obligations;
frozen gaps → autonomy/all-lower/frozen/excursion obligations;
C4 → credit/transfer/packing/p0/signed-global obligations;
C2 → height-drop AND separate sublinear maximum;
C1/C3/C5 → explicit failed predicates and complete decisive arithmetic above;
nonleast62→101 and support/nonembedding → separate scope comments and support
obligation; residual and record-ray renewal → exact identity contracts versus
OPEN budgets. No new search, no production import, no claimed Lean proof of a
prose theorem. Terminal-minus-aging slope identities are owned by SpikeHistory;
replay and endpoint cascades by SeededBudget. No duplicate theorem is assumed.
-/

end

end Candidates.A400000Research
