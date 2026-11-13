import Sorry.Combinatorics.A400000ResearchInterface
import Sorry.Combinatorics.A400000FanGeometry
import Sorry.Combinatorics.A400000HullBank
import Sorry.Combinatorics.A400000LocalStructure
import Sorry.Combinatorics.A400000ADT2
import Sorry.Combinatorics.A400000ADT2Evidence
import Sorry.Combinatorics.A400000SeededBudget
import Sorry.Combinatorics.A400000SpikeHistory
import Sorry.Combinatorics.A400000LogBound
import Sorry.Combinatorics.A400000LowParent
import Sorry.Combinatorics.A400000TailFunding
import Sorry.Combinatorics.A400000RecordBudget

/-!
# A400000: original open target and durable research map

This is the entry point for preserved research, including checked weaker
results and explicitly **unproved** targets. The requested original claim is
`EventualThreeEpsilon`, not an equality of a limit with three.
No proof or counterexample to that claim was obtained. This file does not
change production proofs or import research into production.

## Renewed investigation (session 01a1d70a)

The logarithmic and low-parent proofs below were recovered, independently
reviewed, compiled, and axiom-audited. Two new mathematical routes were then
investigated without exceeding the 4045-term ceiling. Neither closes the target.

* `A400000RecordBudget` gives a prose-checked conditional reduction that cancels
  the unfinished record boundary without assuming MaximumSublinear. For strict
  records H_i, let tau(H) be the first isolated-seed return to height >=H,
  A(H)=3*tau-sum_{0<t<tau} b_t, and Q(H) the maximum stopped surplus over 3L.
  Consecutive strict records consist of m_i in {1,2} stopped excursions. Put
  D_i=2*H_(i+1)+(m_i-2)*H_i-m_i*A(H_i),
  d_i=max(D_i,0), q_i=max(Q(H_i)-H_i,0).
  The UNPROVED estimates d_i/H_i -> 0 and q_i/H_i -> 0 suffice for the original
  target by telescoping and record spacing. The exact D_i<=0 variant already
  fails at the canonical 3->10 transition (D_i=4). Finite failure does not
  refute either eventual estimate. D_i=-U_i-1 is precisely negative record-chord
  credit, not new funding obtained by changing variables. Current hull-gap C4
  does not automatically apply to these record chords.
* `A400000TailFunding` gives a conditional Abel-summation reduction, retaining
  its unproved aggregate dense-charge hypothesis and the maximum-height boundary.
  Its proposed stronger sparse latency 16*(j-i)>=(B-1)^2 is FALSE: consecutive
  B=148 high indices i=2720,j=3983 have heights 148,165 and gap 1263, so
  20208<21609. `Programs/Combinatorics/A400000SparseLatency.py` checks the full
  canonical history through index 3983, plus independent all-intermediate
  threshold checks at both endpoints. This is bounded exact Python evidence,
  not a kernel certificate or an asymptotic disproof. No larger computation or
  fitted replacement constant was pursued.

Both new modules distinguish prose arguments from Lean theorems. The remaining
obligation is a historical unit-resource/negative-credit estimate, not another
local charging reformulation. This run pauses there: Neither investigated route
supplied such an invariant, and extending a finite screen would not pay it.

## Updated frontier (session 01a1978c; supersedes the older route map below)

Status discipline: a proposition definition is not its proof. The frontier
formulas below are research retention, not new Lean theorems, except where an
explicit checked declaration is cited. Recovered `A400000LogBound` and
`A400000LowParent` are imported research modules with proved endpoints; their
proofs remain outside production. Other reductions and obstructions below
are audited prose or finite evidence, not kernel certificates. Keep original
intermediate buildings and weak visibility ties throughout; deleting either
changes the problem.

### Established progress and still-open targets

Write x_n = term n, P_N = sum_{i<N} x_i, and M_N = max_{i<N} x_i.
Production A400000PartialSumBound proves P_N^2 <= 576*N^3. The stronger
research theorem `A400New.term_partialSum_log_bound`, now retained in
`Sorry.Combinatorics.A400000LogBound`, proves, including N=0,
  P_N <= 100*N*(Nat.log 3 N + 2).
Its proof uses exponential predecessor distances for high fans, threshold
spacing, and geometric layer counting. The exact original source was recovered
from `/tmp/A400000LogBound_vDFOBym.lean`, SHA256
abd4a446ea70ecd78c9d76a0b67ea1a5bcd73f1f27434c7a0f1080cf395fcd93.
The recovered proof is checked against current production dependencies, using
only propext, Classical.choice, and Quot.sound. It uses no sequence computation
or native execution and remains research, not production.

`Sorry.Combinatorics.A400000LowParent` retains the useful results from
`/tmp/LowParentFan.lean` and `/tmp/LowParentBlocks.lean`, sharing the local
proof rather than duplicating global envelope arguments. For arbitrary terrain
b, a selected target-parent block with all selected heights <=3 has interior
terrain <=3. Historical unit-lowering stability then forbids three nonseed
height-three parents in the block. If ALL selected nonseed target parents have
heights in [1,3], the selected count is b(t), and b(t)>3, then
  b(t)-3 <= sum_{j in resources(b,t)} (3-b(j)).
These are checked CONDITIONAL one-target/block statements. Canonical history
supplies selected count and lowering stability, not the low-parent hypothesis.
Distinct resources for one target are not a global payment across targets.
The original asymptotic target is not proved by either recovered module.

Neither P_N=O(N), MaximumSublinear, nor EventualThreeEpsilon is established.
Sublinear maximum alone would not prove the mean bound: it still needs a
separate global excess budget. Finite averages and OEIS empirical claims do
not establish the asymptotic target.

### Direct visibility Hall: exact reduction, unpaid geometric inequality

This is DISTINCT from the older ADT2 relay/low-slot allocation below. Take
E_n={(m,h):1<=m<n, 0<=h<x_m}, resources {0,...,n-1}, capacity three each,
and adjacency given by original trial visibility. Let
  D_n = max_Q (|Q|-3*|Gamma Q|),
  rho_n(B) = min_Q (D_n-|Q|+3*|Gamma Q union B|).
Then P_N <= 3*(N-1)+D_N for N>=1. For A=x_n, set V_0=empty and
V_q=Visible_n(q-1), 1<=q<=A. The exact append identities are
  delta = D_{n+1}-D_n = max_{0<=q<=A}(q-rho_n(V_q)),
  rho_{n+1}(B) = delta + min_{0<=q<=A}(rho_n(B union V_q)-q).
The new predecessor is isolated in the old event graph and belongs to every
nonempty V_q, giving 0<=delta<=max(A-3,0). Residual capacity consumed at a
maximizing bottleneck is not automatically replenished. Leastness gives
|V_q|>=q, NOT rho_n(V_q)>=q.

OPEN: prove enough geometric residual capacity, for example D_N<=M_N.
Together with MaximumSublinear this would imply the original target; with
only M_N<=N it would give a linear bound, not coefficient three asymptotically.
Exact capacity-three Hall (D_N=0) is FALSE: retained finite evidence has
139 events with only 41 resources, defect 16, persisting for N>=2783.
D_4045=128<=M_4045=165 is finite evidence only. A hull-cardinality bound on
D and local epoch funding fail. Abstract shared-source countermodels refute
local-count-only arguments, not the canonical geometric conjecture D<=M.

### Maximum growth: hidden pairs and record jumps

At endpoint n with x_n=M, the lowered visible fan S=Visible_n(M-1) has
|S|=M. Assign each hidden pair p<q in S to its FIRST ORIGINAL blocker b.
The edge p->b is genuinely visible historically. With F_{p,b} its fiber and
E=sum_{p in S, p<b<n} max(|F_{p,b}|-1,0), the retained accounting gives
  binom(M,2) <= 2*P_n + E.
OPEN: control fiber occupancy. Historical clearance gives a minimum drop
between threshold bins, not a bound on how many endpoints occupy a bin.
Adjacent descending blockers can be paid by P_n; flat, rising, and nonadjacent
blockers remain unpaid. With the logarithmic sum bound, a uniform estimate
E<=C*P_n*M^delta for some delta<1 would suffice for MaximumSublinear.
A claimed macrochain counterfamily was rejected because intermediate
macrovertices block its chords; no geometry-only counterfamily was obtained.

Strict records give disjoint incoming intervals of length at least H+1,
where H is the preceding strict-record height. Thus their completed costs
sum to at most the horizon. The candidate increment estimate
  (B-H)^2 <= C*(H+1)*(1+log(n+1))
for each new strict record B=x_n would imply
  M_N = O(N^(2/3)*(1+log(N+1))^(1/3)) = o(N).
This is a CONDITIONAL prose bridge, not a proved increment estimate. The
incoming interval pays for the current maximum even if its holding interval
is unfinished. Record increments bounded by one are FALSE.

### Record promotion and seeded replay: what failed, what is missing

Let R be a strict record of height H, and let appended heights through R+t-1
be <=H. For i<R put r_i=(H-x_i)/(R-i)>0,
M_i=max_{i<k<=R}(x_k-x_i)/(k-i), and delta_i=M_i-r_i>=0.
The EXACT old-source threshold at R+t is
  theta_i(t)=H+t*r_i+(R+t-i)*delta_i.
All original blockers are retained. At a fixed trial height these old visible
sets only shrink as t grows. The old fan is A={i:delta_i=0}, of size H.
At trial H+d, let ell(d) count lost old-fan sources, b(d) newly visible old
nonfan sources, and L(d) actual visible local sources. Then
  F_{R+t}(H+d)=H-ell(d)+b(d)+L(d),  L(d)<=t.
If B=H+D is the least choice, every integer 0<=d<D requires
  b(d)>=d+ell(d)-L(d)+1.
Without nonfan recruitment at B-1, stability forces D<=t-1. Thus old-fan
reuse alone cannot fund gain >= elapsed time. Conversely, when D<t, the
local term can pay everything in RELAXED threshold data. Such data do not
satisfy all earlier canonical choices and are NOT canonical counterexamples.
OPEN: a quantitative restriction from earlier local leastness, jointly with
old thresholds. Summing final-endpoint leastness inequalities does not remove
the negative local-source term or prove the proposed record-jump bound.

Below a weak-record height H, older history is screened, so the suffix agrees
with the isolated seed-H process until its first height >=H. Terminal equality
is FALSE for weak records: at one-based root 934 of height 21, the seed's
first ceiling is 21 after 312 steps, but the canonical next height is 111.
One old equal-height source kills the seed fixed point; 16 old sources are
active by the final choice. This is finite canonical amplification, not a
counterexample to the mean bound. More generally, six imported sources can
move a local root from 72 to 111; response <= number of imports is false.

For seed H, let tau(H) be its first return to height >=H and let B(H) be
max_{0<=L<tau(H)}(sum_{t=1}^L b_t-3L). A sufficient open record-envelope
condition is H_{i+1}+B(H_{i+1})=o(tau(H_i)) along successive WEAK records.
It pays each root and its future maximal PARTIAL excursion from the preceding
completed interval. Neither this condition nor B(H)=O(H) is proved. Paying
only completed excursions misses unfinished prefixes. A retained seed-441
witness gives B(441)>=121, refuting B=0 but not a linear budget.

### Routes not to restart without a new quantitative mechanism

* Planarity, hereditary three-arboricity/three-degeneracy, and endpoint
  capacity-three funding fail on canonical finite examples. This does not
  refute a whole-prefix asymptotic edge budget.
* Compressed histories, discarded ties, or a higher stable root substituted
  for the least root are invalid. Already at canonical index 7, the least
  root is 3 while a higher stable root is 5.
* Equal-height turnover, weighted reciprocal-slope telescoping, and source
  slope barriers do not provide distinct UNIT resources across time.
* Dense high-pair costs can be made small relative to total mass, but the
  remaining sparse threshold baseline is harmonic. Tilted-record density
  has coefficient 2*a/(1+a), not the falsely hoped-for a/(1+a).
* Stable-record cone restrictions do not prove a universal linear bound for
  stable terrains. No valid unbounded-average stable family was constructed.
* Leastness at the current endpoint, fresh-source assumptions, and repeated
  finite scans cannot replace the unpaid historical funding inequalities.

The next useful contribution must close one of the quantitative obligations
above, or give a genuine canonical obstruction to it. Renaming recruitment,
occupancy, or residual capacity as a new potential is not progress by itself.

## Earlier coverage ledger (read the owning module for statements and sketches)

* ResearchInterface: production-backed indexing, selected edges, canonical and
  seeded sums, and distinct semantic classes. Only its elementary bridge lemmas
  are newly kernel-checked; defining a proposition proves nothing about it.
* FanGeometry: fan-gap/root sentinel localization, terrain-universal latest
  child and static support, crossing thresholds/permanent ancestry, harmonic
  epoch resources, and the corrected strict/weak literature transfer.
* ADT2: every relay height, root-excluded shared physical capacity, arbitrary
  finite Hall families; allocation/pointwise consumers and deficiency/core
  reductions. Universal canonical Hall remains conjectural.
* ADT2Evidence: nonconvex/crossing/holed supports, failed restricted matchings,
  the complete 112-term seven-event peeling certificate and independent checker;
  precise historical 61,898-cut and 827,410-allocation coverage, not new large
  reruns. The 15MB assignment is not bundled; schema, hash, checking layers and
  regeneration contract are retained instead.
* HullBank: exact strict-hull/bank and frozen-gap accounting, the paid prose
  primitive-direction boundary proof, C4 transfer and missing historical packing
  step, C2's additional maximum-growth condition, failed C1/C3/C5 potentials,
  residual graph and unfinished record-ray obligations.
* SeededBudget: exact seeded budget, sufficient versus sharp maximal replay
  versus UNREVIEWED minimum-seed characterization, symbolic seed recursion,
  autonomy/exchanges/cascades and full underchoice/refuted-repeat corrections.
* LocalStructure: two-time transport/forbidden strip, capped quotient and
  seven-word grammar, weighted forward records, complete 17-versus-16 interval
  obstruction, corrected horizontal skeleton and noncanonical turnover family.
* SpikeHistory: ternary fan-word history cost, blocker/cell interfaces, signed
  slope aging and reciprocal-distance resources. Weighted reuse is not a global
  unweighted budget; no quadratic spike estimate or sublinear maximum is proved.
* LogBound: recovered unconditional canonical logarithmic prefix-sum bound;
  actual-list visibility bridge, high-fan geometry and generic layer counting.
* LowParent: recovered local selected-block envelope, at most two nonseed
  height-three parents under historical unit lowering, and conditional
  one-target low-resource capacity. No global allocation or low-parent
  hypothesis for every canonical fan is asserted.
* Asymptotic (this file): original eventual target, safe conditional consumers,
  prioritization and supersession map, importing the checked weaker research
  results without claiming the target solved.

## Route status and remaining mathematical bottleneck

1. Canonical ADT2 Hall would imply the stronger `RootExcludedThreeBound`:
   all positive excess above three is injectively paid by distinct physical low
   slots before the endpoint, with capacities two and one. Geometry identifies
   the slots but does not pay every Hall family. Finite success is not universal.
2. Exact hull accounting `S_N=2N-1-H_N+E_N` and the **prose-proved** boundary
   `H_N-1 ≤ R²+3(N-1)/(R+1)` give `H_N=o(N)`. Hence the target is equivalent
   to `E_N ≤ N+o(N)`, not conditional on an additional hull-growth conjecture.
   The global off-hull budget remains open; canonical C4 is one stronger route.
3. C4's signed transfer is exact; its missing inequality is
   `p+2e ≤ a_(n-1)+sum U_old`. Current full leastness plus historical selected
   equality/lowering and all past C4 do NOT prove it (nonleast choice at 62,
   failure at 101). Full historical leastness must supply another invariant.
4. The exact seeded bound `sum_(t=1)^L b_t ≤ 3L+H` is open. A seed-15 C4
   failure does not refute it and cannot simply be embedded into the canonical
   orbit. Underchoice budgets, even the proposed defect corrections, and the
   repeat-capacity bridge are FALSE. They are not merely unpaid lemmas.
5. Local low grammar, no-3AP, and weighted spike costs do not control cumulative
   turnover. The common unpaid obligation is global **unweighted funding across
   time**, not another local geometric reformulation. Even a proof about
   completed record blocks must bound unfinished blocks uniformly.

## Supersession and provenance guards

The audit is bounded evidence retention, not a claim that every historical
message was reverified. Original locators: session 01a175cf-eeff-7de7-92c0-
2b67c70a3fe2, ATGcqKf final seq101; complementary audits BXkSDTA final,
GAedfKm seq70, cmYbQNW final and yHDKkKZ final. Their mathematical content is
curated inline here and in the companions, not delegated to ephemeral links.

The final exact package acceptance supersedes earlier incomplete-check labels;
the first extended-assignment checker had a corrected offset bug, whose initial
failure log was not retained. Independent regeneration, selected-edge checking,
full all-trial checking, and assignment coverage have different horizons.

Delivered literature followed by cancellation is not 'no result'. Cancelled
ADT2-proof-lead delivered no accepted mathematical result. Malformed tool markup
from OTxoeZm did not execute a proof. Disposable axiom-audit workspaces are not
missing research to adopt. Wrong small terms from early anonymous reasoning were
rejected by exact generation, not alternative indexing conventions.

OEIS history is provenance only: A399633 was a dead duplicate, A397740 denotes
partial sums; a previous 'limit equals three' claim and purported simple proof
were withdrawn/weakened. Neither supplies validation of the present target.
No finite-alphabet or nested-recurrence literature transfer was established.
-/

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility

/-- The recovered logarithmic theorem at the shared canonical prefix-sum
interface. This is a weaker proved result, not `EventualThreeEpsilon`. -/
theorem partialSum_log_bound (N : ℕ) :
    partialSum N ≤ 100 * N * (Nat.log 3 N + 2) :=
  A400New.term_partialSum_log_bound N

/-- Original open asymptotic upper bound, with no assertion that the mean converges. -/
def EventualThreeEpsilon : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (partialSum N : ℝ) ≤ (3 + ε) * (N : ℝ)

/-- Stronger pointwise target. This too is open, not an adopted theorem. -/
def ThreePointwiseBound : Prop :=
  ∀ N : ℕ, partialSum N ≤ 3 * N

/-- The root-excluded pointwise consequence expected from canonical ADT2. -/
def RootExcludedThreeBound : Prop :=
  ∀ N : ℕ, 1 ≤ N → partialSum N ≤ 3 * (N - 1)

/-- A separate unpaid maximum-height condition needed by some weaker bank routes. -/
def MaximumSublinear : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ j < N, (term j : ℝ) ≤ ε * (N : ℝ)

/-- Safe elementary consumer, NOT a proof of its open hypothesis. -/
theorem pointwiseThree_implies_eventual (h : ThreePointwiseBound) :
    EventualThreeEpsilon := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro N _
  have hN : (partialSum N : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast h N
  have hnonneg : 0 ≤ ε * (N : ℝ) :=
    mul_nonneg (le_of_lt hε) (Nat.cast_nonneg N)
  nlinarith

/-- Root-excluded payment alone suffices for the original target. -/
theorem rootExcludedThree_implies_eventual (h : RootExcludedThreeBound) :
    EventualThreeEpsilon := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro N hN
  have hbudget : partialSum N ≤ 3 * N :=
    (h N hN).trans (Nat.mul_le_mul_left 3 (Nat.sub_le N 1))
  have hreal : (partialSum N : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast hbudget
  have hnonneg : 0 ≤ ε * (N : ℝ) :=
    mul_nonneg (le_of_lt hε) (Nat.cast_nonneg N)
  nlinarith

/-- The equivalent off-hull asymptotic budget, for the *actual* accounting
function, not a substitute arbitrary terrain count. HullBank identifies it. -/
def OffHullEpsilonBudget (extra : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (extra N : ℝ) ≤ (1 + ε) * (N : ℝ)

/-- Precise generic reduction interface. Reviewed prose proof: divide the exact
identity by N, use hull(N)/N→0 and 1/N→0. Conversely solve for extra(N).
The extra ε/2 in the reverse direction absorbs both boundary terms.
Formalization is unfinished; this is a proposition, not a theorem. -/
def HullAsymptoticReduction : Prop :=
  ∀ (hull extra : ℕ → ℕ),
    (∀ N, 1 ≤ N →
      (partialSum N : ℤ) = 2 * (N : ℤ) - 1 - (hull N : ℤ) + (extra N : ℤ)) →
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (hull N : ℝ) ≤ ε * (N : ℝ)) →
    (EventualThreeEpsilon ↔ OffHullEpsilonBudget extra)

/-- The hull research's mean target is literally the original epsilon target;
this bridge does not assume the hull accounting or prove either target. -/
theorem hullMeanTarget_iff_original : HullMeanTarget ↔ EventualThreeEpsilon :=
  Iff.rfl

/-- Likewise its canonical extra-count formulation is the generic budget above
at the actual, historically classified `extraTotal`, not an arbitrary proxy. -/
theorem hullExtraBudget_iff_originalForm :
    OffHullAsymptoticBudget ↔ OffHullEpsilonBudget extraTotal :=
  Iff.rfl

end Candidates.A400000Research

#print axioms Candidates.A400000Research.partialSum_log_bound
