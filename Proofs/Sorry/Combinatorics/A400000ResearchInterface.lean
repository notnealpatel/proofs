import Combinatorics.A400000GreedyVisibility
import Combinatorics.A400000VisibilityBridge
import Combinatorics.A400000HighRootReplay
import Combinatorics.A400000RankWindowCost

/-!
# Shared vocabulary for the unadopted A400000 research

This directory retains research, not additional production theorems. All indices
in declarations are zero based: `term n = a (n+1)`. A prefix of length `N`
contains indices `0,…,N-1`; its sum is the one-based sum through `a N`.
The root is index zero. A seeded word has `b 0 = H`; its length `L` counts
ONLY positive-index terms. Thus `seededTerm 0 t = a (t+1)`, and seeded length
`L` corresponds to canonical prefix length `L+1`.

Visibility and the least choice are imported, not reimplemented. Weak ties count
at EVERY trial. Selected equality, exclusion of ALL smaller trials, and unit
lowering are different assertions. Only their actual production theorems may be
used as established Lean results. A named proposition below or in a companion
module states a target; its successful elaboration is not a proof of that target.

Evidence categories used throughout: kernel-checked production result;
reviewed prose proof awaiting formalization; unreviewed prose candidate;
finite exact computation with specified coverage; conditional implication;
open conjecture; refuted mechanism. Historical calculations are explicitly
separated from the bounded checks rerun by the retained Python validators.

Provenance: audited handoffs of session 01a175cf-eeff-7de7-92c0-2b67c70a3fe2,
ATGcqKf final seq101 and lanes BXkSDTA/GAedfKm/cmYbQNW/yHDKkKZ. Mathematical
content is retained in these modules and the curated Programs/Combinatorics
package; these identifiers are supplemental audit locators, not dependencies.
-/

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility

/-- Canonical selected historical edge, root included geometrically. -/
def selectedEdge (j n : ℕ) : Prop :=
  j < n ∧ Visible (prefixTerms n) (term n) j

/-- Same weak historical geometry on an arbitrary terrain. No leastness assumed. -/
def edgeOf (x : ℕ → ℕ) (j n : ℕ) : Prop :=
  j < n ∧ Visible ((List.range n).map x) (x n) j

/-- One-based sum through `a N`, equivalently sum of the first `N` zero-based terms. -/
noncomputable def partialSum (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, term j

/-- Signed sum on the zero-based interval `(r,s]`. -/
noncomputable def intervalSum (r s : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ioc r s, (term j : ℤ)

/-- Seed excluded: `b 1 + … + b L`, where `b 0 = H`. -/
noncomputable def seededSum (H L : ℕ) : ℕ :=
  ∑ t ∈ Finset.range L, seededTerm H (t + 1)

/-- Exact single-root dynamics after index zero. The seed itself is unrestricted. -/
def ExactHistory (x : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → x n = nextHeight ((List.range n).map x)

/-- Selected equality only: weaker than exact least choice. -/
def SelectedEquality (x : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → count ((List.range n).map x) (x n) = x n

/-- All smaller trials are excluded, without asserting equality at the selected height. -/
def LowerTrialExclusion (x : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → ∀ h < x n, h < count ((List.range n).map x) h

/-- Historical unit lowering alone is not historical leastness. -/
def UnitLowering (x : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → count ((List.range n).map x) (x n - 1) = x n

/-- Underchoice: a proposed height never exceeds the exact first crossing.
This is precisely the all-lower-trials condition, not selected equality. -/
def Underchoice (x : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → x n ≤ nextHeight ((List.range n).map x)

/-- The root-excluded canonical low resources. Nonroot positivity rules out zero. -/
def lowResource (j : ℕ) : Prop := 0 < j ∧ term j < 3

def spike (n : ℕ) : Prop := 3 < term n

noncomputable def resourceCapacity (j : ℕ) : ℕ := if j = 0 then 0 else 3 - term j

noncomputable def spikeDemand (n : ℕ) : ℕ := term n - 3

/-- Directly expose the actual production semantics at a canonical point. -/
theorem canonical_selected_and_lower_trials (n : ℕ) :
    count ((List.range n).map term) (term n) = term n ∧
      ∀ h < term n, h < count ((List.range n).map term) h :=
  term_isLeast n

/-- Canonical edge geometry agrees literally with the arbitrary-terrain interface. -/
theorem selectedEdge_iff_edgeOf (j n : ℕ) :
    selectedEdge j n ↔ edgeOf term j n := by
  simp only [selectedEdge, edgeOf, prefixTerms_eq]

end Candidates.A400000Research
