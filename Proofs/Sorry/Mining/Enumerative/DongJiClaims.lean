/-
# Dong–Ji: quartic-invariant conjectures for distinct-part partitions

Janet J. W. Dong and Kathy Q. Ji, *Higher Order Turán Inequalities for the
Distinct Partition Function*, arXiv:2303.05243v1 (9 March 2023).
Source `paper.tex`: q at lines 131–139; A, B, I at 1186–1188;
final conjecture at 1194–1201. Source SHA256:
d235195335f1ba8d7677d8a2e5415c354f1cbf70eb6768433ba9d085d7b31a64.

Exactly the final three conjectural clauses are admitted below. The support
lemmas are independent of those admissions. See DongJiLeanChecks.md for the
source-to-definition map, API probes, compiler results, and axiom audit.
-/
import Mathlib

set_option autoImplicit false

namespace Mining.Enumerative.DongJiClaims

/-- Actual unordered, unlabelled partitions of the integer `n` into distinct
positive parts. `Nat.Partition` uses a multiset with sum `n`, not a list of
length `n`. `Nodup` forbids repeated equal parts. The empty partition is allowed. -/
abbrev DistinctPartitions (n : ℕ) := {p : Nat.Partition n // p.parts.Nodup}

noncomputable instance distinctPartitionsFintype (n : ℕ) :
    Fintype (DistinctPartitions n) := by
  classical
  unfold DistinctPartitions
  infer_instance

/-- The source's q(n), not the unrelated q-ary partition family. -/
noncomputable def q (n : ℕ) : ℕ := Fintype.card (DistinctPartitions n)

/-- Exact bridge to mathlib's finite class of distinct-part partitions.
No recurrence or duplicate-bearing enumeration replaces the class count. -/
theorem q_eq_distincts_card (n : ℕ) : q n = (Nat.Partition.distincts n).card := by
  classical
  exact Fintype.card_subtype _

/-- The single-part partition of `n` (empty when `n = 0`) has no repeated parts. -/
theorem distinctPartitions_nonempty (n : ℕ) : Nonempty (DistinctPartitions n) := by
  refine ⟨⟨Nat.Partition.indiscrete n, ?_⟩⟩
  change (Multiset.filter (fun x : ℕ => x ≠ 0) {n}).Nodup
  exact Multiset.Nodup.filter _ (Multiset.nodup_singleton n)

/-- Nonvacuity at every size, including the empty-partition convention at zero. -/
theorem q_pos (n : ℕ) : 0 < q n :=
  Fintype.card_pos_iff.mpr (distinctPartitions_nonempty n)

theorem q_zero : q 0 = 1 := by
  classical
  obtain ⟨u⟩ := distinctPartitions_nonempty 0
  exact Fintype.card_eq_one_iff.mpr ⟨u, fun _ => Subsingleton.elim _ _⟩

theorem q_one : q 1 = 1 := by
  classical
  obtain ⟨u⟩ := distinctPartitions_nonempty 1
  exact Fintype.card_eq_one_iff.mpr ⟨u, fun _ => Subsingleton.elim _ _⟩

/-- Source A, evaluated in ℤ so subtraction is signed. -/
def quarticA (a₀ a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  a₀ * a₄ - 4 * a₁ * a₃ + 3 * a₂ ^ 2

/-- Source B, with exactly the printed signs and coefficients. -/
def quarticB (a₀ a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  -a₀ * a₂ * a₄ + a₂ ^ 3 + a₀ * a₃ ^ 2 + a₁ ^ 2 * a₄ - 2 * a₁ * a₂ * a₃

/-- Source I = A³ - 27 B². This is not a claim of positivity by definition. -/
def quarticI (a₀ a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  quarticA a₀ a₁ a₂ a₃ a₄ ^ 3 - 27 * quarticB a₀ a₁ a₂ a₃ a₄ ^ 2

/-- Substitute (q(n-1), q(n), q(n+1), q(n+2), q(n+3)), in that order.
The only natural subtraction is in the index; every claimed cutoff is ≥ 1. -/
noncomputable def qA (n : ℕ) : ℤ :=
  quarticA (q (n - 1) : ℤ) (q n : ℤ) (q (n + 1) : ℤ)
    (q (n + 2) : ℤ) (q (n + 3) : ℤ)

noncomputable def qB (n : ℕ) : ℤ :=
  quarticB (q (n - 1) : ℤ) (q n : ℤ) (q (n + 1) : ℤ)
    (q (n + 2) : ℤ) (q (n + 3) : ℤ)

noncomputable def qI (n : ℕ) : ℤ :=
  quarticI (q (n - 1) : ℤ) (q n : ℤ) (q (n + 1) : ℤ)
    (q (n + 2) : ℤ) (q (n + 3) : ℤ)

/-- Final conjecture, clause A (source line 1196). Admitted, not proved.
The cutoff is inclusive and the inequality is strict; no leastness is asserted. -/
theorem q_quarticA_pos (n : ℕ) (hn : 230 ≤ n) : 0 < qA n := by
  sorry

/-- Final conjecture, clause B (source line 1197). Admitted, not proved. -/
theorem q_quarticB_pos (n : ℕ) (hn : 272 ≤ n) : 0 < qB n := by
  sorry

/-- Final conjecture, clause I (source line 1198). Admitted, not proved. -/
theorem q_quarticI_pos (n : ℕ) (hn : 267 ≤ n) : 0 < qI n := by
  sorry

-- Full transitive audits, including each admission-free support theorem.
#print axioms q_eq_distincts_card
#print axioms distinctPartitions_nonempty
#print axioms q_pos
#print axioms q_zero
#print axioms q_one
#print axioms q_quarticA_pos
#print axioms q_quarticB_pos
#print axioms q_quarticI_pos

end Mining.Enumerative.DongJiClaims
