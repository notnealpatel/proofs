module

public import Erdos.Erdos132.TwoInteriorCircle

@[expose] public section

set_option autoImplicit false

open Erdos132.TwoInteriorCircle

namespace Erdos132.RationalRankThreeDiagonal

/-- In three rational coordinates, a vector with full support is determined up to
simultaneous sign by its off-diagonal products. -/
theorem eq_or_eq_neg_of_full_support
    (u v : Fin 3 → ℚ) (hu : ∀ i, u i ≠ 0)
    (hprod : ∀ i j, i ≠ j → u i * u j = v i * v j) :
    v = u ∨ v = -u := by
  have h01 := hprod 0 1 (by decide)
  have h02 := hprod 0 2 (by decide)
  have h12 := hprod 1 2 (by decide)
  have hsq : v 0 * v 0 = u 0 * u 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (hu 1) (hu 2))
    calc
      (v 0 * v 0) * (u 1 * u 2) = (v 0 * v 1) * (v 0 * v 2) := by
        rw [h12]
        ring
      _ = (u 0 * u 1) * (u 0 * u 2) := by rw [← h01, ← h02]
      _ = (u 0 * u 0) * (u 1 * u 2) := by ring
  have hsign : v 0 = u 0 ∨ v 0 = -u 0 := by
    have hz : (v 0 - u 0) * (v 0 + u 0) = 0 := by nlinarith [hsq]
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hsign with h | h
  · left
    have h1 : v 1 = u 1 := mul_left_cancel₀ (hu 0) (by simpa [h] using h01.symm)
    have h2 : v 2 = u 2 := mul_left_cancel₀ (hu 0) (by simpa [h] using h02.symm)
    ext i
    fin_cases i <;> assumption
  · right
    have h1 : v 1 = -u 1 := by
      apply mul_left_cancel₀ (hu 0)
      rw [h] at h01
      nlinarith [h01]
    have h2 : v 2 = -u 2 := by
      apply mul_left_cancel₀ (hu 0)
      rw [h] at h02
      nlinarith [h02]
    ext i
    fin_cases i <;> assumption

example : (fun _ : Fin 3 => (1 : ℚ)) = (fun _ : Fin 3 => 1) ∨
    (fun _ : Fin 3 => (1 : ℚ)) = -(fun _ : Fin 3 => 1) :=
  eq_or_eq_neg_of_full_support _ _ (by intro i; norm_num) (by intros; rfl)

/-- Equal oriented displacements at the diameter have identical endpoints.
Only the two cross-distance bounds are needed. -/
theorem diameter_endpoints_eq_of_sub_eq
    (a b c d : Plane) (hsub : a - b = c - d)
    (had : dist a d ≤ dist a b) (hcb : dist c b ≤ dist a b) :
    a = c ∧ b = d := by
  have hdc : d - c = b - a := by
    simpa only [neg_sub] using congrArg Neg.neg hsub.symm
  have hd : d = (b - a) + c := (sub_eq_iff_eq_add).mp hdc
  have hplus : (a - c) + (a - b) = a - d := by rw [hd]; abel
  have hminus : (a - c) - (a - b) = -(c - b) := by abel
  have hpara := parallelogram_law_with_norm ℝ (a - c) (a - b)
  rw [hplus, hminus, norm_neg] at hpara
  simp only [dist_eq_norm] at had hcb
  have hw : ‖a - c‖ = 0 := by
    nlinarith [norm_nonneg (a - c), norm_nonneg (a - d),
      norm_nonneg (c - b), norm_nonneg (a - b)]
  have hac : a = c := sub_eq_zero.mp (norm_eq_zero.mp hw)
  refine ⟨hac, ?_⟩
  rw [hac] at hsub
  exact (sub_right_inj).mp hsub

/-- Under the concrete diagonal collision condition, every realized full-support
displacement has only antipodal equal-length partners. -/
theorem full_support_collision_free
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (X : Finset (Fin 3 → ℚ))
    (hdiag : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖B (a - b)‖ = ‖B (c - d)‖ →
      ∀ i j, i ≠ j → (a - b) i * (a - b) j = (c - d) i * (c - d) j)
    (a b : Fin 3 → ℚ) (ha : a ∈ X) (hb : b ∈ X)
    (hsupp : ∀ i, (a - b) i ≠ 0) :
    ∀ c ∈ X, ∀ d ∈ X, ‖B (a - b)‖ = ‖B (c - d)‖ →
      c - d = a - b ∨ c - d = -(a - b) := by
  intro c hc d hd heq
  exact eq_or_eq_neg_of_full_support (a - b) (c - d) hsupp
    (hdiag a ha b hb c hc d hd heq)

/-- At a diameter, a single antipodal rational displacement class contributes
at most one unordered pair. This does not assert uniqueness of arbitrary diameter pairs. -/
theorem pair_eq_of_antipodal_of_diameter
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset (Fin 3 → ℚ))
    (a b c d : Fin 3 → ℚ) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X)
    (hmax : ∀ x ∈ X, ∀ y ∈ X, ‖B (x - y)‖ ≤ ‖B (a - b)‖)
    (hsub : c - d = a - b ∨ c - d = -(a - b)) :
    s(a, b) = s(c, d) := by
  have hdist : ∀ x ∈ X, ∀ y ∈ X, dist (B x) (B y) ≤ dist (B a) (B b) := by
    simpa only [dist_eq_norm, ← map_sub] using hmax
  rcases hsub with hsub | hsub
  · have heq : B a - B b = B c - B d := by simpa only [← map_sub] using congrArg B hsub.symm
    obtain ⟨hac, hbd⟩ := diameter_endpoints_eq_of_sub_eq
      (B a) (B b) (B c) (B d) heq (hdist a ha d hd) (hdist c hc b hb)
    exact Sym2.eq_iff.mpr (Or.inl ⟨hB hac, hB hbd⟩)
  · have hrev : d - c = a - b := by
      simpa only [neg_sub, neg_neg] using congrArg Neg.neg hsub
    have heq : B a - B b = B d - B c := by simpa only [← map_sub] using congrArg B hrev.symm
    obtain ⟨had, hbc⟩ := diameter_endpoints_eq_of_sub_eq
      (B a) (B b) (B d) (B c) heq (hdist a ha c hc) (hdist d hd b hb)
    exact Sym2.eq_iff.mpr (Or.inr ⟨hB had, hB hbc⟩)

/-- Under diagonal collision containment and the explicit geometric premise that
collision-free occurring classes are diameters, any two full-support pairs coincide.
The diameter premise is a separate standing-negation bridge, not part of diagonality. -/
theorem full_support_pair_unique
    (B : (Fin 3 → ℚ) →ₗ[ℚ] Plane) (hB : Function.Injective B)
    (X : Finset (Fin 3 → ℚ))
    (hdiag : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖B (a - b)‖ = ‖B (c - d)‖ →
      ∀ i j, i ≠ j → (a - b) i * (a - b) j = (c - d) i * (c - d) j)
    (hfreeDiameter : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      (∀ c ∈ X, ∀ d ∈ X, ‖B (a - b)‖ = ‖B (c - d)‖ →
        c - d = a - b ∨ c - d = -(a - b)) →
      ∀ c ∈ X, ∀ d ∈ X, ‖B (c - d)‖ ≤ ‖B (a - b)‖)
    (a b c d : Fin 3 → ℚ) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X)
    (hab : ∀ i, (a - b) i ≠ 0) (hcd : ∀ i, (c - d) i ≠ 0) :
    s(a, b) = s(c, d) := by
  have hneab : a ≠ b := by
    intro heq
    exact hab 0 (by simp [heq])
  have hnecd : c ≠ d := by
    intro heq
    exact hcd 0 (by simp [heq])
  have hfreeab := full_support_collision_free B X hdiag a b ha hb hab
  have hfreecd := full_support_collision_free B X hdiag c d hc hd hcd
  have hmaxab := hfreeDiameter a ha b hb hneab hfreeab
  have hmaxcd := hfreeDiameter c hc d hd hnecd hfreecd
  have heq : ‖B (a - b)‖ = ‖B (c - d)‖ :=
    le_antisymm (hmaxcd a ha b hb) (hmaxab c hc d hd)
  exact pair_eq_of_antipodal_of_diameter B hB X a b c d ha hb hc hd hmaxab
    (hfreeab c hc d hd heq)

/-- Three points cannot have the same nonzero off-diagonal displacement product
on all three edges. This gives triangle-freeness without a quadratic-root count. -/
theorem no_triangle_of_nonzero_product
    (a b c : Fin 3 → ℚ) (i j : Fin 3) (K : ℚ) (hK : K ≠ 0)
    (hab : (a - b) i * (a - b) j = K)
    (hbc : (b - c) i * (b - c) j = K)
    (hac : (a - c) i * (a - c) j = K) : False := by
  have hcross : (a - b) i * (b - c) j + (a - b) j * (b - c) i = -K := by
    have hi : (a - c) i = (a - b) i + (b - c) i := by simp
    have hj : (a - c) j = (a - b) j + (b - c) j := by simp
    rw [hi, hj] at hac
    nlinarith [hab, hbc, hac]
  have hdet : ((a - b) i * (b - c) j - (a - b) j * (b - c) i) ^ 2 =
      -3 * K ^ 2 := by
    calc
      _ = ((a - b) i * (b - c) j + (a - b) j * (b - c) i) ^ 2 -
          4 * ((a - b) i * (a - b) j) * ((b - c) i * (b - c) j) := by ring
      _ = -3 * K ^ 2 := by rw [hcross, hab, hbc]; ring
  have hpos : 0 < K ^ 2 := sq_pos_of_ne_zero hK
  nlinarith [sq_nonneg ((a - b) i * (b - c) j - (a - b) j * (b - c) i)]

/-- A global bound on full-support pairs makes the failure of a fibre cross unique.
The comparison point is outside the fibre, independent of any selected length. -/
theorem fibre_cross_exception_unique
    (X : Finset (Fin 3 → ℚ)) (i j k : Fin 3)
    (hcover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hglobal : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      (∀ l, (a - b) l ≠ 0) → (∀ l, (c - d) l ≠ 0) → s(a, b) = s(c, d))
    (w p q : Fin 3 → ℚ) (hw : w ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    (hpk : p k ≠ w k) (hqk : q k ≠ w k)
    (hpi : p i ≠ w i) (hpj : p j ≠ w j)
    (hqi : q i ≠ w i) (hqj : q j ≠ w j) : p = q := by
  have hpsupp : ∀ l, (p - w) l ≠ 0 := by
    intro l
    rcases hcover l with rfl | rfl | rfl
    · exact sub_ne_zero.mpr hpi
    · exact sub_ne_zero.mpr hpj
    · exact sub_ne_zero.mpr hpk
  have hqsupp : ∀ l, (q - w) l ≠ 0 := by
    intro l
    rcases hcover l with rfl | rfl | rfl
    · exact sub_ne_zero.mpr hqi
    · exact sub_ne_zero.mpr hqj
    · exact sub_ne_zero.mpr hqk
  have heq := hglobal p hp w hw q hq w hw hpsupp hqsupp
  rcases Sym2.eq_iff.mp heq with heq | heq
  · exact heq.1
  · exact False.elim (hpk (congrFun heq.1 k))

/-- On a two-arm coordinate cross in one fibre, a nonzero fixed product gives
at most one neighbor per vertex. Thus the selected-length graph there is a matching. -/
theorem cross_partner_unique
    (i j k : Fin 3) (hcover : ∀ l, l = i ∨ l = j ∨ l = k)
    (w p q r : Fin 3 → ℚ) (K : ℚ) (hK : K ≠ 0)
    (hp : p i = w i ∨ p j = w j)
    (hq : q i = w i ∨ q j = w j)
    (hr : r i = w i ∨ r j = w j)
    (hk : q k = r k)
    (hpq : (p - q) i * (p - q) j = K)
    (hpr : (p - r) i * (p - r) j = K) : q = r := by
  have hpq0 : (p - q) i ≠ 0 ∧ (p - q) j ≠ 0 :=
    mul_ne_zero_iff.mp (hpq.trans_ne hK)
  have hpr0 : (p - r) i ≠ 0 ∧ (p - r) j ≠ 0 :=
    mul_ne_zero_iff.mp (hpr.trans_ne hK)
  rcases hp with hpi | hpj
  · have hqj : q j = w j := hq.resolve_left (by
      intro hqi
      exact hpq0.1 (by simp [hpi, hqi]))
    have hrj : r j = w j := hr.resolve_left (by
      intro hri
      exact hpr0.1 (by simp [hpi, hri]))
    have hfac : p j - w j ≠ 0 := by simpa only [Pi.sub_apply, hqj] using hpq0.2
    have heq : (p i - q i) * (p j - w j) = (p i - r i) * (p j - w j) := by
      simpa only [Pi.sub_apply, hqj, hrj] using hpq.trans hpr.symm
    have hqi : q i = r i := by
      have hcancel := mul_right_cancel₀ hfac heq
      linarith
    ext l
    rcases hcover l with rfl | rfl | rfl
    · exact hqi
    · exact hqj.trans hrj.symm
    · exact hk
  · have hqi : q i = w i := hq.resolve_right (by
      intro hqj
      exact hpq0.2 (by simp [hpj, hqj]))
    have hri : r i = w i := hr.resolve_right (by
      intro hrj
      exact hpr0.2 (by simp [hpj, hrj]))
    have hfac : p i - w i ≠ 0 := by simpa only [Pi.sub_apply, hqi] using hpq0.1
    have heq : (p i - w i) * (p j - q j) = (p i - w i) * (p j - r j) := by
      simpa only [Pi.sub_apply, hqi, hri] using hpq.trans hpr.symm
    have hqj : q j = r j := by
      have hcancel := mul_left_cancel₀ hfac heq
      linarith
    ext l
    rcases hcover l with rfl | rfl | rfl
    · exact hqi.trans hri.symm
    · exact hqj
    · exact hk

end Erdos132.RationalRankThreeDiagonal
