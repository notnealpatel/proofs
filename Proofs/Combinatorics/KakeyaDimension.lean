module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic

@[expose] public section

namespace FiniteFieldKakeya

open scoped BigOperators

private theorem finsupp_sum_eq_univ {k : ℕ} (s : Fin k →₀ ℕ) :
    s.sum (fun _ e => e) = ∑ i, s i := by
  classical
  exact s.sum_fintype (fun _ e => e) (fun _ => rfl)

/-- Adding a slack coordinate identifies exponent vectors of total degree at most `m`
with exponent vectors in one more variable whose total degree is exactly `m`. -/
private noncomputable def boundedDegreeEquivAntidiag (n m : ℕ) :
    {s : Fin n →₀ ℕ // s.sum (fun _ e => e) ≤ m} ≃
      (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag m where
  toFun s := ⟨Finsupp.cons (m - ∑ i, s.1 i) s.1, by
    rw [Finset.mem_finsuppAntidiag]
    constructor
    · rw [Fin.sum_univ_succ]
      simp only [Finsupp.cons_zero, Finsupp.cons_succ]
      exact Nat.sub_add_cancel (by simpa [finsupp_sum_eq_univ] using s.2)
    · exact Finset.subset_univ _⟩
  invFun t := ⟨Finsupp.tail t.1, by
    have ht := (Finset.mem_finsuppAntidiag.mp t.2).1
    rw [Fin.sum_univ_succ] at ht
    rw [finsupp_sum_eq_univ]
    simp only [Finsupp.tail_apply]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    exact Finsupp.tail_cons (y := m - ∑ i, s.1 i) (s := s.1)
  right_inv t := by
    apply Subtype.ext
    change Finsupp.cons (m - ∑ i, Finsupp.tail t.1 i) (Finsupp.tail t.1) = t.1
    have ht := (Finset.mem_finsuppAntidiag.mp t.2).1
    rw [Fin.sum_univ_succ] at ht
    have hzero : m - ∑ i, Finsupp.tail t.1 i = t.1 0 := by
      simp only [Finsupp.tail_apply]
      omega
    rw [hzero]
    exact Finsupp.cons_tail (t := t.1)

/-- The dimension of polynomials in `n` variables of total degree at most `m`. -/
theorem finrank_restrictTotalDegree (F : Type*) [Field F] (n m : ℕ) :
    Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F m) =
      Nat.choose (n + m) n := by
  classical
  change Module.finrank F (MvPolynomial.restrictSupport F
    {s : Fin n →₀ ℕ | s.sum (fun _ e => e) ≤ m}) = Nat.choose (n + m) n
  let b := MvPolynomial.basisRestrictSupport F
    {s : Fin n →₀ ℕ | s.sum (fun _ e => e) ≤ m}
  rw [Module.finrank_eq_nat_card_basis b]
  change Nat.card {s : Fin n →₀ ℕ // s.sum (fun _ e => e) ≤ m} =
    Nat.choose (n + m) n
  rw [Nat.card_congr (boundedDegreeEquivAntidiag n m)]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_coe]
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  have h : n + 1 + m - 1 = n + m := by omega
  rw [h]
  exact Nat.choose_symm_add.symm

end FiniteFieldKakeya
