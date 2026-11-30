module

public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace FiniteFieldKakeya

open scoped Polynomial

variable {F σ : Type*} [Field F]

/-- The restriction of a multivariate polynomial to the affine line
` t ↦ a + t • v `. -/
noncomputable def linePolynomial (p : MvPolynomial σ F) (a v : σ → F) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i ↦ Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) p

private lemma coeff_finset_prod_at_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hfi : (f i).natDegree ≤ n i := h i (Finset.mem_insert_self i s)
      have hprod : (∏ j ∈ s, f j).natDegree ≤ ∑ j ∈ s, n j := by
        calc
          (∏ j ∈ s, f j).natDegree ≤ ∑ j ∈ s, (f j).natDegree :=
            Polynomial.natDegree_prod_le s f
          _ ≤ ∑ j ∈ s, n j :=
            Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
        Polynomial.coeff_mul_add_eq_of_natDegree_le hfi hprod,
        ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

private lemma lineFactor_natDegree_le (a v : σ → F) (i : σ) :
    (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ 1 := by
  have hfactor :
      Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i) =
        Polynomial.C (v i) * Polynomial.X + Polynomial.C (a i) := by
    ring
  rw [hfactor]
  exact Polynomial.natDegree_linear_le

private lemma lineFactorPow_natDegree_le (a v : σ → F) (i : σ) (n : ℕ) :
    ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ n).natDegree ≤ n := by
  simpa only [Nat.mul_one] using
    Polynomial.natDegree_pow_le_of_le n (lineFactor_natDegree_le a v i)

private lemma lineFactor_coeff_one (a v : σ → F) (i : σ) :
    (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)).coeff 1 = v i := by
  simp

private lemma lineMonomial_natDegree_le [DecidableEq σ] (a v : σ → F) (m : σ →₀ ℕ) :
    (∏ i ∈ m.support,
      (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ m i).natDegree ≤
        ∑ i ∈ m.support, m i := by
  classical
  induction m.support using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (lineFactorPow_natDegree_le a v i (m i)) ih)

private lemma lineMonomial_coeff_degree [DecidableEq σ] (a v : σ → F) (m : σ →₀ ℕ) :
    (∏ i ∈ m.support,
      (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ m i).coeff
        (∑ i ∈ m.support, m i) =
      ∏ i ∈ m.support, v i ^ m i := by
  classical
  calc
    (∏ i ∈ m.support,
      (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ m i).coeff
        (∑ i ∈ m.support, m i) =
      ∏ i ∈ m.support,
        ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ m i).coeff (m i) := by
        apply coeff_finset_prod_at_sum
        intro i _
        simpa using Polynomial.natDegree_pow_le_of_le (m i) (lineFactor_natDegree_le a v i)
    _ = ∏ i ∈ m.support, v i ^ m i := by
      apply Finset.prod_congr rfl
      intro i _
      simpa [lineFactor_coeff_one] using Polynomial.coeff_pow_of_natDegree_le
        (m := m i) (lineFactor_natDegree_le a v i)

private lemma coeff_lineMonomial [DecidableEq σ] (a v : σ → F) (m : σ →₀ ℕ) (d : ℕ)
    (hm : (∑ i ∈ m.support, m i) ≤ d) :
    (∏ i ∈ m.support,
      (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ m i).coeff d =
      if (∑ i ∈ m.support, m i) = d then ∏ i ∈ m.support, v i ^ m i else 0 := by
  split_ifs with hmd
  · subst d
    exact lineMonomial_coeff_degree a v m
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact (lineMonomial_natDegree_le a v m).trans_lt (lt_of_le_of_ne hm hmd)

/-- The coefficient at a fixed upper bound on the total degree is the evaluation of
that homogeneous component in the line direction. This remains valid when the actual
univariate degree drops. -/
theorem coeff_linePolynomial (p : MvPolynomial σ F) (a v : σ → F) (d : ℕ)
    (hp : p.totalDegree ≤ d) :
    (linePolynomial p a v).coeff d =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent d p) := by
  classical
  rw [linePolynomial, MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul]
  rw [MvPolynomial.homogeneousComponent_apply, map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_degree : (∑ i ∈ m.support, m i) ≤ d := by
    simpa [Finsupp.sum] using (MvPolynomial.le_totalDegree hm).trans hp
  rw [coeff_lineMonomial a v m d hm_degree]
  change MvPolynomial.coeff m p *
      (if (∑ i ∈ m.support, m i) = d then ∏ i ∈ m.support, v i ^ m i else 0) =
    (if (∑ i ∈ m.support, m i) = d then
      MvPolynomial.coeff m p * ∏ i ∈ m.support, v i ^ m i else 0)
  simp

end FiniteFieldKakeya
