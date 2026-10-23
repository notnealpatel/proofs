import Sorry.Enumerative.A005148ProductLambert

set_option autoImplicit false

namespace Candidates.A005148Cloitre

open Finset PowerSeries

/-- The rational divisor-sum series, with empty divisor sum at zero. -/
noncomputable def Sigma : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : ℚ)

/-- The divisor-sum series has zero constant coefficient, since zero has no divisors. -/
theorem coeff_zero_Sigma : coeff 0 Sigma = 0 := by simp [Sigma]

example : coeff 1 Sigma = 1 := by simp [Sigma]

private noncomputable def oddSum (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors.filter Odd, (d : ℚ)

example : oddSum 0 = 0 := by simp [oddSum]
example : oddSum 1 = 1 := by norm_num [oddSum, Finset.sum_filter, Nat.odd_iff]

private theorem odd_dvd_double_iff (d n : ℕ) (hd : Odd d) :
    d ∣ 2 * n ↔ d ∣ n := by
  have hc : Nat.Coprime d 2 := by
    exact Nat.coprime_two_right.mpr hd
  exact hc.dvd_mul_left

private theorem oddSum_double (n : ℕ) : oddSum (2*n) = oddSum n := by
  by_cases hn : n = 0
  · subst n; simp
  · unfold oddSum
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, ho⟩
      exact ⟨⟨(odd_dvd_double_iff d n ho).mp hd, hn⟩, ho⟩
    · rintro ⟨⟨hd, _⟩, ho⟩
      exact ⟨⟨(odd_dvd_double_iff d n ho).mpr hd, by omega⟩, ho⟩

private theorem sigma_double (n : ℕ) :
    coeff (2*n) Sigma = oddSum n + 2 * coeff n Sigma := by
  by_cases hn : n = 0
  · subst n; simp [Sigma, oddSum]
  have hsplit := sum_filter_add_sum_filter_not (2*n).divisors Odd (fun d => (d : ℚ))
  have heven : (∑ d ∈ (2*n).divisors.filter (fun d => ¬Odd d), (d : ℚ)) =
      2 * ∑ d ∈ n.divisors, (d : ℚ) := by
    rw [mul_sum]
    symm
    apply sum_bij (fun d _ => 2*d)
    · intro d hd
      obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 hdn, by omega⟩, ?_⟩
      simp [Nat.odd_iff]
    · intro d hd e he hde
      omega
    · intro d hd
      obtain ⟨hdmem, hdo⟩ := mem_filter.mp hd
      obtain ⟨hddiv, _⟩ := Nat.mem_divisors.mp hdmem
      have hd2 : 2 ∣ d := by
        have hm : d % 2 ≠ 1 := by simpa only [Nat.odd_iff] using hdo
        omega
      obtain ⟨e, rfl⟩ := hd2
      refine ⟨e, Nat.mem_divisors.mpr ⟨?_, hn⟩, rfl⟩
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hddiv
    · intro d hd
      simp
  simp only [Sigma, coeff_mk]
  rw [← hsplit, heven]
  change oddSum (2*n) + _ = _
  rw [oddSum_double]

private theorem coeff_lambert_double (n : ℕ) :
    coeff (2*n) oddLambertSeries = -oddSum n := by
  by_cases hn : n = 0
  · subst n; simp [oddLambertSeries, oddSum]
  rw [oddLambertSeries, coeff_mk, ← oddSum_double]
  unfold oddSum
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdmem, hdo⟩ := mem_filter.mp hd
  obtain ⟨hddiv, hne⟩ := Nat.mem_divisors.mp hdmem
  have hquot : Even (2*n/d) := by
    have he := Nat.div_mul_cancel hddiv
    have hod := Nat.odd_iff.mp hdo
    have hemod := congrArg (fun k => k % 2) he
    rw [Nat.mul_mod, hod] at hemod
    exact Nat.even_iff.mpr (by omega)
  have hd0 : d ≠ 0 := by
    intro hz
    subst d
    simp only [zero_dvd_iff] at hddiv
    omega
  have hpos : 0 < 2*n/d := Nat.div_pos (Nat.le_of_dvd (by omega) hddiv)
      (Nat.pos_of_ne_zero hd0)
  have hodd : Odd (2*n/d-1) := Nat.odd_iff.mpr (by
    have hm := Nat.even_iff.mp hquot
    omega)
  rw [hodd.neg_one_pow]
  ring

private theorem coeff_lambert_odd (n : ℕ) (hn : Odd n) :
    coeff n oddLambertSeries = coeff n Sigma := by
  have hall : n.divisors.filter Odd = n.divisors := by
    apply filter_eq_self.mpr
    intro d hd
    exact hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  rw [oddLambertSeries, coeff_mk, hall, Sigma, coeff_mk]
  apply sum_congr rfl
  intro d hd
  have hddiv := Nat.dvd_of_mem_divisors hd
  have hq : Odd (n/d) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hddiv)
  have he : Even (n/d-1) := Nat.even_iff.mpr (by
    have hm := Nat.odd_iff.mp hq
    omega)
  rw [he.neg_one_pow, mul_one]

private theorem sigma_eq_oddSum_of_odd (n : ℕ) (hn : Odd n) :
    coeff n Sigma = oddSum n := by
  have hall : n.divisors.filter Odd = n.divisors := by
    apply filter_eq_self.mpr
    intro d hd
    exact hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  simp only [Sigma, coeff_mk, oddSum, hall]

/-- The signed odd-divisor Lambert series is the exact level-four
combination of the divisor-sum series. -/
theorem oddLambertSeries_eq_sigma_expands :
    oddLambertSeries = Sigma - C 4 * expand 2 (by decide) Sigma +
      C 4 * expand 4 (by decide) Sigma := by
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_expand]
  by_cases hn : Odd n
  · have h2 : ¬2 ∣ n := by
      have hm := Nat.odd_iff.mp hn
      omega
    have h4 : ¬4 ∣ n := by omega
    simp only [h2, h4, ↓reduceIte, mul_zero, sub_zero, add_zero]
    exact coeff_lambert_odd n hn
  · have h2 : 2 ∣ n := by
      have hm : n % 2 ≠ 1 := by simpa only [Nat.odd_iff] using hn
      omega
    obtain ⟨m, rfl⟩ := h2
    rw [coeff_lambert_double, sigma_double]
    have h2m : 2 ∣ 2*m := dvd_mul_right 2 m
    simp only [h2m, ↓reduceIte, Nat.mul_div_cancel_left m (by decide : 0 < 2)]
    by_cases hm : Odd m
    · have h4 : ¬4 ∣ 2*m := by
        have hmod := Nat.odd_iff.mp hm
        omega
      simp only [h4, ↓reduceIte, mul_zero, add_zero]
      rw [sigma_eq_oddSum_of_odd m hm]
      ring
    · have hm2 : 2 ∣ m := by
        have hmod : m % 2 ≠ 1 := by simpa only [Nat.odd_iff] using hm
        omega
      obtain ⟨k, rfl⟩ := hm2
      have h4 : 4 ∣ 2*(2*k) := by omega
      have hdiv : 2*(2*k)/4 = k := by omega
      simp only [h4, ↓reduceIte, hdiv]
      rw [oddSum_double, sigma_double]
      ring

/-- The weight-two divisor-sum coordinate with constant term one. -/
noncomputable def E2 : PowerSeries ℚ := 1 - C 24 * Sigma

example : coeff 0 E2 = 1 := by simp [E2, Sigma]
example : coeff 1 E2 = -24 := by simp [E2, Sigma]

/-- The actual Lambert coordinate, defined from the signed odd divisors. -/
noncomputable def A : PowerSeries ℚ := 1 - C 24 * oddLambertSeries

example : coeff 0 A = 1 := by simp [A, oddLambertSeries]
example : coeff 1 A = -24 := by
  simp only [A, map_sub, coeff_one, coeff_C_mul, oddLambertSeries, coeff_mk]
  norm_num [Finset.sum_filter, Nat.odd_iff]

/-- The genuine Lambert coordinate expressed in the three Eisenstein coordinates. -/
theorem A_eq_E2_expands :
    A = E2 - C 4 * expand 2 (by decide) E2 +
      C 4 * expand 4 (by decide) E2 := by
  unfold A E2
  rw [oddLambertSeries_eq_sigma_expands]
  simp only [map_sub, map_one, map_mul, expand_C]
  ring

/-- The Lambert coordinate has constant coefficient one. -/
theorem constantCoeff_A : constantCoeff A = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [A, oddLambertSeries]

/-- Multiplication of the actual odd product by its Lambert coordinate
is the product minus twenty-four times its Euler derivative. -/
theorem oddProductSeries_mul_A :
    oddProductSeries * A = oddProductSeries -
      C 24 * X * derivative ℚ oddProductSeries := by
  unfold A
  calc
    _ = oddProductSeries - C 24 * (oddProductSeries * oddLambertSeries) := by ring
    _ = _ := by rw [oddProductSeries_mul_oddLambertSeries]; ring

end Candidates.A005148Cloitre
