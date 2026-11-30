module

public import Mathlib

/-!
# Wooley's factorial refinement

Source: Trevor D. Wooley, *A superpowered Euclidean prime generator*,
arXiv:1607.05267v1, final reader exercise, TeX lines 253--256 (credited to
Andrew Booker and Andrew Granville). The expression is `(N!)^(N!)-1`, not the
triple tower of Theorem 3. Both strict prime minimality and minimality among all
natural divisors exceeding one are retained, including the zero-valued cases
`N = 0,1`.

For `N ≥ 4`, a prime `N < q ≤ 2*N` has `q-1 = 2*k` with `2 ≤ k ≤ N`.
If `k = 2`, then `4 ∣ N!`; otherwise `2 ∣ (k-1)!`, so again `q-1 ∣ N!`.
Fermat gives `q ∣ (N!)^(N!)-1`. Bertrand supplies such a prime and bounds the
least prime factor. Every prime at most `N` divides `N!` and therefore cannot
divide this expression. The small cases are separate; in particular `N = 3`
does not satisfy the auxiliary divisibility `q-1 ∣ N!` for its next prime `q = 5`.
-/

set_option autoImplicit false

namespace WooleyClaims

/-- Least among every natural divisor exceeding one, including composite divisors. -/
@[expose] public def leastDivisorOverOne (a p : ℕ) : Prop :=
  1 < p ∧ p ∣ a ∧ ∀ d : ℕ, 1 < d → d ∣ a → p ≤ d

/-- The least prime strictly above the given bound. -/
@[expose] public def smallestPrimeAbove (N p : ℕ) : Prop :=
  Nat.Prime p ∧ N < p ∧ ∀ q : ℕ, Nat.Prime q → N < q → p ≤ q

private theorem prime_pred_dvd_factorial (N q : ℕ) (hN : 4 ≤ N)
    (hq : Nat.Prime q) (hNq : N < q) (hqN : q ≤ 2 * N) :
    q - 1 ∣ Nat.factorial N := by
  obtain ⟨k, hk⟩ := hq.even_sub_one (by omega)
  have hk2 : 2 ≤ k := by omega
  have hkN : k ≤ N := by omega
  have heq : q - 1 = 2 * k := by omega
  rw [heq]
  by_cases hk' : k = 2
  · subst k
    exact dvd_trans (by norm_num : 2 * 2 ∣ Nat.factorial 4)
      (Nat.factorial_dvd_factorial hN)
  · have h2 : 2 ∣ Nat.factorial (k - 1) :=
      Nat.dvd_factorial (by omega) (by omega)
    have hdiv : 2 * k ∣ Nat.factorial k := by
      rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]
      simpa [Nat.mul_comm] using (mul_dvd_mul_left k h2)
    exact dvd_trans hdiv (Nat.factorial_dvd_factorial hkN)

private theorem minFac_is_least (a : ℕ) (ha : a ≠ 1) :
    leastDivisorOverOne a (Nat.minFac a) := by
  exact ⟨(Nat.minFac_prime ha).one_lt, Nat.minFac_dvd a,
    fun d hd hda => Nat.minFac_le_of_dvd hd hda⟩

private theorem minFac_factorial_pow_sub_gt (N : ℕ)
    (ha : Nat.factorial N ^ Nat.factorial N - 1 ≠ 1) :
    N < Nat.minFac (Nat.factorial N ^ Nat.factorial N - 1) := by
  let p := Nat.minFac (Nat.factorial N ^ Nat.factorial N - 1)
  have hp : Nat.Prime p := Nat.minFac_prime ha
  by_contra h
  have hpf : p ∣ Nat.factorial N := hp.dvd_factorial.mpr (by omega)
  have hpw : p ∣ Nat.factorial N ^ Nat.factorial N :=
    dvd_pow hpf (Nat.factorial_pos N).ne'
  have hpow : 1 ≤ Nat.factorial N ^ Nat.factorial N :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_pos N).ne')
  have hp1 : p ∣ 1 := (Nat.dvd_sub_iff_right hpow hpw).mp (Nat.minFac_dvd _)
  exact hp.not_dvd_one hp1

private theorem small_cases (N : ℕ) (hN : N < 4) :
    let a := Nat.factorial N ^ Nat.factorial N - 1
    smallestPrimeAbove N (Nat.minFac a) ∧ leastDivisorOverOne a (Nat.minFac a) := by
  have hleast (a : ℕ) (ha : a ≠ 1) := minFac_is_least a ha
  interval_cases N
  · norm_num [Nat.factorial]
    exact ⟨⟨Nat.prime_two, by omega, fun q hq _ => hq.two_le⟩,
      by simpa using hleast 0 (by omega)⟩
  · norm_num [Nat.factorial]
    exact ⟨⟨Nat.prime_two, by omega, fun q hq _ => hq.two_le⟩,
      by simpa using hleast 0 (by omega)⟩
  · norm_num [Nat.factorial]
    exact ⟨⟨by norm_num, by omega, fun q _ hq => by omega⟩,
      by
        convert hleast 3 (by omega) using 1
        norm_num⟩
  · norm_num [Nat.factorial]
    refine ⟨⟨by norm_num, by omega, ?_⟩,
      by
        convert hleast 46655 (by omega) using 1
        norm_num⟩
    intro q hq hq3
    have hq4 : q ≠ 4 := by rintro rfl; norm_num at hq
    omega

private theorem prime_dvd_factorial_pow_sub (N q : ℕ) (hq : Nat.Prime q)
    (hNq : N < q) (hdiv : q - 1 ∣ Nat.factorial N) :
    q ∣ Nat.factorial N ^ Nat.factorial N - 1 := by
  have hnot : ¬ q ∣ Nat.factorial N := by
    rw [hq.dvd_factorial]
    exact Nat.not_le_of_lt hNq
  have hcop : (Nat.factorial N).Coprime q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    exact hnot
  have hF : Nat.factorial N ^ (q - 1) ≡ 1 [MOD q] :=
    Nat.ModEq.pow_card_sub_one_eq_one hq hcop
  obtain ⟨k, hk⟩ := hdiv
  have hmod : Nat.factorial N ^ Nat.factorial N ≡ 1 [MOD q] := by
    simpa [hk, pow_mul] using hF.pow k
  have hone : 1 ≤ Nat.factorial N ^ Nat.factorial N :=
    Nat.one_le_pow _ _ (Nat.factorial_pos N)
  exact (Nat.modEq_iff_dvd' hone).mp hmod.symm

/-- The final reader exercise of Wooley, arXiv:1607.05267v1:
the least divisor above one of `(N!)^(N!) - 1` is the least prime above `N`.
The boundary cases `N = 0, 1` use the totalized value `Nat.minFac 0 = 2`. -/
public theorem factorial_refinement_next_prime :
    ∀ N : ℕ, let a := Nat.factorial N ^ Nat.factorial N - 1
      smallestPrimeAbove N (Nat.minFac a) ∧ leastDivisorOverOne a (Nat.minFac a) := by
  intro N
  by_cases hsmall : N < 4
  · exact small_cases N hsmall
  have hN : 4 ≤ N := by omega
  have hf : 4 ≤ Nat.factorial N :=
    Nat.le_of_dvd (Nat.factorial_pos N) (Nat.dvd_factorial (by omega) hN)
  have hpow : Nat.factorial N ≤ Nat.factorial N ^ Nat.factorial N :=
    Nat.le_self_pow (Nat.factorial_pos N).ne' _
  have ha : Nat.factorial N ^ Nat.factorial N - 1 ≠ 1 := by omega
  have hdiv (q : ℕ) (hq : Nat.Prime q) (hNq : N < q) (hqN : q ≤ 2 * N) :
      q ∣ Nat.factorial N ^ Nat.factorial N - 1 :=
    prime_dvd_factorial_pow_sub N q hq hNq (prime_pred_dvd_factorial N q hN hq hNq hqN)
  obtain ⟨r, hr, hNr, hrN⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have hminr : Nat.minFac (Nat.factorial N ^ Nat.factorial N - 1) ≤ r :=
    Nat.minFac_le_of_dvd hr.two_le (hdiv r hr hNr hrN)
  refine ⟨⟨Nat.minFac_prime ha, minFac_factorial_pow_sub_gt N ha, ?_⟩,
    minFac_is_least _ ha⟩
  intro q hq hNq
  by_cases hqN : q ≤ 2 * N
  · exact Nat.minFac_le_of_dvd hq.two_le (hdiv q hq hNq hqN)
  · omega

end WooleyClaims
