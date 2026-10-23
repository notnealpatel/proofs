import Sorry.Enumerative.A005148ProductSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand

set_option autoImplicit false

namespace Candidates.A005148Cloitre

open Finset PowerSeries

/-- The signed odd-divisor Lambert series, including its zero constant term. -/
noncomputable def oddLambertSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors.filter Odd,
    (d : ℚ) * (-1 : ℚ) ^ (n / d - 1)

example : coeff 0 oddLambertSeries = 0 := by simp [oddLambertSeries]
example : coeff 1 oddLambertSeries = 1 := by
  simp only [oddLambertSeries, coeff_mk, Finset.sum_filter]
  norm_num [Nat.odd_iff]

private noncomputable def alternatingTail : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n - 1)

example : coeff 0 alternatingTail = 0 := by simp [alternatingTail]
example : coeff 1 alternatingTail = 1 := by simp [alternatingTail]
example : coeff 2 alternatingTail = -1 := by simp [alternatingTail]

/-- The geometric-series identity with its initial zero coefficient retained. -/
theorem one_add_X_mul_alternatingTail :
    (1 + X) * alternatingTail = (X : PowerSeries ℚ) := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero => simp [alternatingTail]
  | succ n =>
    rw [coeff_succ_X_mul]
    cases n with
    | zero => simp [alternatingTail]
    | succ n =>
      simp only [alternatingTail, coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, pow_succ, coeff_X]
      have hne : n + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      ring

private noncomputable def lambertTerm (d : ℕ) (hd : d ≠ 0) : PowerSeries ℚ :=
  C (d : ℚ) * expand d hd alternatingTail

example : coeff 0 (lambertTerm 1 one_ne_zero) = 0 := by
  simp [lambertTerm, alternatingTail]
example : coeff 1 (lambertTerm 1 one_ne_zero) = 1 := by
  simp [lambertTerm, alternatingTail]

/-- A single factor cancels its signed Lambert summand. -/
theorem factor_mul_lambertTerm (d : ℕ) (hd : d ≠ 0) :
    (1 + X ^ d) * lambertTerm d hd = C (d : ℚ) * X ^ d := by
  have h := congrArg (expand d hd) one_add_X_mul_alternatingTail
  simp only [map_mul, map_add, map_one, expand_X] at h
  unfold lambertTerm
  calc
    (1 + X ^ d) * (C (d : ℚ) * expand d hd alternatingTail) =
        C (d : ℚ) * ((1 + X ^ d) * expand d hd alternatingTail) := by ring
    _ = _ := by rw [h]

/-- The explicit coefficients of a single signed geometric summand. -/
theorem coeff_lambertTerm (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    coeff n (lambertTerm d hd) =
      if d ∣ n ∧ n ≠ 0 then (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) else 0 := by
  unfold lambertTerm
  rw [coeff_C_mul, coeff_expand]
  by_cases hn : n = 0
  · subst n
    simp [alternatingTail]
  · by_cases hdiv : d ∣ n
    · have hquot : n / d ≠ 0 := by
        intro hz
        have he := Nat.div_mul_cancel hdiv
        rw [hz, zero_mul] at he
        exact hn he.symm
      simp [alternatingTail, hn, hdiv, hquot]
    · simp [hdiv]

/-- Euler differentiation of a single positive-degree factor. -/
theorem euler_factor (d : ℕ) (hd : d ≠ 0) :
    X * derivative ℚ (1 + X ^ d) = C (d : ℚ) * X ^ d := by
  rw [map_add, derivative_one, zero_add, derivative_pow, derivative_X, mul_one]
  have hp : X * (X : PowerSeries ℚ) ^ (d - 1) = X ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
  rw [← mul_assoc, mul_comm X (d : PowerSeries ℚ), mul_assoc, hp]
  simp

/-- The logarithmic-derivative identity for every finite odd-factor product. -/
theorem finite_product_lambert (N : ℕ) :
    (∏ j ∈ range N, (1 + X ^ (2*j+1) : PowerSeries ℚ)) *
      (∑ j ∈ range N, lambertTerm (2*j+1) (by omega)) =
    X * derivative ℚ (∏ j ∈ range N, (1 + X ^ (2*j+1) : PowerSeries ℚ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, sum_range_succ, (derivative ℚ).leibniz]
    simp only [smul_eq_mul]
    let A : PowerSeries ℚ := ∏ j ∈ range N, (1 + X ^ (2*j+1))
    let B : PowerSeries ℚ := ∑ j ∈ range N, lambertTerm (2*j+1) (by omega)
    change A * (1 + X ^ (2*N+1)) * (B + lambertTerm (2*N+1) _) = _
    have ht := factor_mul_lambertTerm (2*N+1) (by omega)
    have he := euler_factor (2*N+1) (by omega)
    calc
      _ = (1 + X ^ (2*N+1)) * (A * B) +
          A * ((1 + X ^ (2*N+1)) * lambertTerm (2*N+1) _) := by ring
      _ = (1 + X ^ (2*N+1)) * (X * derivative ℚ A) +
          A * (X * derivative ℚ (1 + X ^ (2*N+1))) := by rw [ih, ht, he]
      _ = _ := by ring

/-- Stabilization of the Lambert sum in all degrees covered by the cutoff. -/
theorem coeff_finite_lambert {n N : ℕ} (hN : n ≤ N) :
    coeff n (∑ j ∈ range N, lambertTerm (2*j+1) (by omega)) =
      coeff n oddLambertSeries := by
  rw [map_sum, oddLambertSeries, coeff_mk]
  simp_rw [coeff_lambertTerm]
  rw [← sum_filter]
  symm
  apply sum_bij (fun d _ => d / 2)
  · intro d hd
    obtain ⟨hdmem, hdodd⟩ := mem_filter.mp hd
    obtain ⟨hdiv, hn⟩ := Nat.mem_divisors.mp hdmem
    have hodd := Nat.odd_iff.mp hdodd
    have heq : 2 * (d / 2) + 1 = d := by omega
    have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [heq] using And.intro hdiv hn⟩
  · intro d hd e he hde
    have hdodd := Nat.odd_iff.mp (mem_filter.mp hd).2
    have heodd := Nat.odd_iff.mp (mem_filter.mp he).2
    omega
  · intro j hj
    obtain ⟨hjN, hjdiv, hn⟩ := mem_filter.mp hj
    refine ⟨2*j+1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hjdiv, hn⟩, ?_⟩, ?_⟩
    · exact ⟨j, by omega⟩
    · omega
  · intro d hd
    have hodd := Nat.odd_iff.mp (mem_filter.mp hd).2
    have heq : 2 * (d / 2) + 1 = d := by omega
    simp only [heq]

/-- The finite product has exactly the stabilized product's low coefficients. -/
theorem coeff_finite_product {n N : ℕ} (hN : n ≤ N) :
    coeff n oddProductSeries =
      coeff n (∏ j ∈ range N, (1 + X ^ (2*j+1) : PowerSeries ℚ)) := by
  rw [coeff_oddProductSeries_eq hN]
  let p : Polynomial ℤ := ∏ j ∈ range N, (1 + Polynomial.X ^ (2*j+1))
  change (p.coeff n : ℚ) = _
  have hm : (p.map (Int.castRingHom ℚ) : PowerSeries ℚ) =
      ∏ j ∈ range N, (1 + X ^ (2*j+1) : PowerSeries ℚ) := by
    dsimp [p]
    clear hN n p
    induction N with
    | zero => simp
    | succ N ih =>
      simpa only [prod_range_succ, Polynomial.map_mul, Polynomial.coe_mul,
        Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
        congrArg (fun f : PowerSeries ℚ => f * (1 + X ^ (2*N+1))) ih
  rw [← hm, Polynomial.coeff_coe, Polynomial.coeff_map]
  rfl

/-- The genuine stabilized odd product satisfies its signed odd-divisor Lambert identity. -/
theorem oddProductSeries_mul_oddLambertSeries :
    oddProductSeries * oddLambertSeries = X * derivative ℚ oddProductSeries := by
  ext n
  let A : PowerSeries ℚ := ∏ j ∈ range n, (1 + X ^ (2*j+1))
  let B : PowerSeries ℚ := ∑ j ∈ range n, lambertTerm (2*j+1) (by omega)
  have hmul : coeff n (oddProductSeries * oddLambertSeries) = coeff n (A * B) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_finite_product (N := n) (by omega), ← coeff_finite_lambert (N := n) (by omega)]
  rw [hmul]
  change coeff n ((∏ j ∈ range n, (1 + X ^ (2*j+1) : PowerSeries ℚ)) *
      (∑ j ∈ range n, lambertTerm (2*j+1) (by omega))) = _
  rw [finite_product_lambert]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    rw [coeff_finite_product (N := n+1) le_rfl]

end Candidates.A005148Cloitre
