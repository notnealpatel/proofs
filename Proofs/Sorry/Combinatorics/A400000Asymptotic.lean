import Sorry.Combinatorics.A400000ResearchInterface
import Sorry.Combinatorics.A400000FanGeometry
import Sorry.Combinatorics.A400000HullBank
import Sorry.Combinatorics.A400000LocalStructure
import Sorry.Combinatorics.A400000ADT2
import Sorry.Combinatorics.A400000ADT2Evidence
import Sorry.Combinatorics.A400000SeededBudget
import Sorry.Combinatorics.A400000SpikeHistory

/-!
# A400000: original open target and durable research map

This is the entry point for preserved, **unproved** research. The requested
original claim is `EventualThreeEpsilon`, not an equality of a limit with three.
No proof or counterexample to that claim was obtained. The seven existing
production modules remain the only adopted A400000 proofs; this package does
not change them or import research into production.

## Coverage ledger (read the owning module for statements and sketches)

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
* Asymptotic (this file): original eventual target, safe conditional consumers,
  prioritization and supersession map. It is not a new proof campaign.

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
