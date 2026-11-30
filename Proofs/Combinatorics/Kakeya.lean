/-
The polynomial-method lower bound for finite-field Kakeya sets.

The positive-dimensional hypothesis is essential: in dimension zero the
condition on nonzero directions is vacuous, including for the empty set.
-/
module

public import Mathlib
public import Combinatorics.KakeyaDimension
public import Combinatorics.KakeyaLine

@[expose] public section

set_option autoImplicit false

namespace FiniteFieldKakeya

open MvPolynomial

/-- The top homogeneous component of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero {σ F : Type*} [Field F]
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s, hs, hd⟩ := Finset.exists_mem_eq_sup p.support hs
    (fun s : σ →₀ ℕ => s.sum fun _ e => e)
  have hdeg : s.degree = p.totalDegree := hd.symm
  intro hzero
  have hc := congrArg (coeff s) hzero
  rw [coeff_homogeneousComponent, ite_eq_left hdeg, coeff_zero] at hc
  exact (mem_support_iff.mp hs) hc

/-- The value at zero of a positive-degree homogeneous component is zero. -/
theorem eval_zero_homogeneousComponent {σ F : Type*} [Field F]
    (p : MvPolynomial σ F) {d : ℕ} (hd : 0 < d) :
    eval (0 : σ → F) (homogeneousComponent d p) = 0 := by
  rw [eval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp [Ne.symm (Nat.ne_of_gt hd)]

/-- Evaluation on a finite set, restricted to bounded-total-degree polynomials. -/
noncomputable def evaluationMap {F : Type*} [Field F] {n : ℕ}
    (K : Finset (Fin n → F)) (m : ℕ) :
    restrictTotalDegree (Fin n) F m →ₗ[F] (K → F) where
  toFun p x := eval x.1 p.1
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- Too few evaluation constraints leave a nonzero bounded-degree polynomial. -/
theorem exists_vanishing_polynomial {F : Type*} [Field F] {n m : ℕ}
    (K : Finset (Fin n → F))
    (hcard : K.card < Module.finrank F (restrictTotalDegree (Fin n) F m)) :
    ∃ p : MvPolynomial (Fin n) F,
      p ≠ 0 ∧ p.totalDegree ≤ m ∧ ∀ x ∈ K, eval x p = 0 := by
  classical
  have hdim : Module.finrank F (K → F) <
      Module.finrank F (restrictTotalDegree (Fin n) F m) := by
    simpa using hcard
  obtain ⟨p, hpker, hp⟩ := (LinearMap.ker (evaluationMap K m)).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := evaluationMap K m) hdim)
  refine ⟨p.1, ?_, (mem_restrictTotalDegree _ _ _).mp p.2, ?_⟩
  · intro h
    exact hp (Subtype.ext h)
  · intro x hx
    exact congrFun hpker ⟨x, hx⟩

/-- In positive dimension the line condition forces the set to be nonempty. -/
theorem nonempty_of_contains_lines {F : Type*} [Field F] {n : ℕ}
    (hn : 0 < n) (K : Finset (Fin n → F))
    (hK : ∀ v : Fin n → F, v ≠ 0 →
      ∃ a, ∀ t : F, a + t • v ∈ K) : K.Nonempty := by
  have hv : (fun _ : Fin n => (1 : F)) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    exact one_ne_zero this
  obtain ⟨a, ha⟩ := hK _ hv
  exact ⟨a, by simpa using ha 0⟩

/-- A nonconstant polynomial of degree below the field size has a direction
where its top homogeneous component evaluates nontrivially. -/
theorem exists_direction_eval_top_ne_zero {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {p : MvPolynomial (Fin n) F} (hp : p ≠ 0)
    (hd : 0 < p.totalDegree) (hdeg : p.totalDegree ≤ Fintype.card F - 1) :
    ∃ v : Fin n → F, v ≠ 0 ∧
      eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply homogeneousComponent_totalDegree_ne_zero hp
  apply (homogeneousComponent_isHomogeneous p.totalDegree p).eq_zero_of_forall_eval_eq_zero_of_le_card
  · intro v
    by_cases hv : v = 0
    · subst v
      exact eval_zero_homogeneousComponent p hd
    · exact h v hv
  · rw [Cardinal.mk_fintype]
    exact_mod_cast (hdeg.trans (Nat.sub_le _ _))

/-- Any nonzero polynomial vanishing on a nonempty set has positive total degree. -/
theorem totalDegree_pos_of_vanish {F : Type*} [Field F] {n : ℕ}
    {K : Finset (Fin n → F)} (hK : K.Nonempty) {p : MvPolynomial (Fin n) F}
    (hp : p ≠ 0) (hvan : ∀ x ∈ K, eval x p = 0) : 0 < p.totalDegree := by
  by_contra hd
  have hconst := totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
  obtain ⟨x, hx⟩ := hK
  have hc := hvan x hx
  rw [hconst, eval_C] at hc
  exact hp (by rw [hconst, hc, map_zero])

/-- The rising-factorial identity converts the binomial bound to the usual
factorial-denominator bound, without division or casts. -/
theorem pow_le_factorial_mul_choose (q n : ℕ) :
    q ^ n ≤ n.factorial * Nat.choose (q + n - 1) n := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose']
  exact Nat.pow_succ_le_ascFactorial q n

/-- Evaluation of the univariate restriction agrees with evaluation on the line. -/
theorem eval_linePolynomial {F σ : Type*} [Field F]
    (p : MvPolynomial σ F) (a v : σ → F) (t : F) :
    (linePolynomial p a v).eval t = eval (a + t • v) p := by
  rw [linePolynomial, polynomial_eval_eval₂]
  congr 1
  · ext c
    simp
  · ext i
    simp
    exact mul_comm _ _

/-- Affine specialization cannot increase total degree. -/
theorem natDegree_linePolynomial_le {F σ : Type*} [Field F]
    (p : MvPolynomial σ F) (a v : σ → F) :
    (linePolynomial p a v).natDegree ≤ p.totalDegree := by
  have h := aeval_natDegree_le p (le_refl p.totalDegree)
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i))
    (n := 1) (fun i => ?_)
  · simpa [aeval_def, linePolynomial] using h
  · have heq : Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i) =
        Polynomial.C (v i) * Polynomial.X + Polynomial.C (a i) := by ring
    rw [heq]
    exact Polynomial.natDegree_linear_le

/-- **Dvir's finite-field Kakeya bound.** A positive-dimensional set containing
an affine line in every nonzero direction has at least `choose (q+n-1) n` points,
where `q` is the cardinality of the field. -/
theorem card_lower_bound {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (K : Finset (Fin n → F))
    (hK : ∀ v : Fin n → F, v ≠ 0 →
      ∃ a, ∀ t : F, a + t • v ∈ K) :
    Nat.choose (Fintype.card F + n - 1) n ≤ K.card := by
  classical
  have hq : 0 < Fintype.card F := Fintype.card_pos
  by_contra hcard
  have hdim : K.card < Module.finrank F
      (restrictTotalDegree (Fin n) F (Fintype.card F - 1)) := by
    rw [finrank_restrictTotalDegree]
    have heq : n + (Fintype.card F - 1) = Fintype.card F + n - 1 := by omega
    rw [heq]
    omega
  obtain ⟨p, hp, hpdeg, hvan⟩ := exists_vanishing_polynomial K hdim
  have hd : 0 < p.totalDegree :=
    totalDegree_pos_of_vanish (nonempty_of_contains_lines hn K hK) hp hvan
  obtain ⟨v, hv, heval⟩ := exists_direction_eval_top_ne_zero hp hd hpdeg
  obtain ⟨a, ha⟩ := hK v hv
  have hline : linePolynomial p a v = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (linePolynomial p a v) (f := id) Function.injective_id
    · intro t
      rw [eval_linePolynomial]
      exact hvan _ (ha t)
    · exact (natDegree_linePolynomial_le p a v).trans_lt (by omega)
  have hcoeff := coeff_linePolynomial p a v p.totalDegree le_rfl
  rw [hline, Polynomial.coeff_zero] at hcoeff
  exact heval hcoeff.symm

/-- The usual factorial-denominator form, stated as an integer-free inequality. -/
theorem pow_le_factorial_mul_card {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (K : Finset (Fin n → F))
    (hK : ∀ v : Fin n → F, v ≠ 0 →
      ∃ a, ∀ t : F, a + t • v ∈ K) :
    Fintype.card F ^ n ≤ n.factorial * K.card := by
  exact (pow_le_factorial_mul_choose (Fintype.card F) n).trans
    (Nat.mul_le_mul_left n.factorial (card_lower_bound hn K hK))

end FiniteFieldKakeya
