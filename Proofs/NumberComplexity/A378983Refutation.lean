/-
# A378983 — Karttunen: the square-or-twice-square terms are exactly A202274

Antti Karttunen's conjecture in OEIS A378983 (2024). A003961 is completely
multiplicative with `prime(i) ↦ prime(i+1)`; A028982 consists of positive
squares and twice squares, and A202274 of positive `k` with `σ(k)+1=2^m`.

The conjecture fails at `k = 970225`:

* `k = 5^2 · 197^2 = 985^2`, a square, so `k ∈ A028982`;
* `A003961(k) = 7^2 · 199^2 = 1393^2 = 1940449`, so `A003961(k) - 2k = -1`
  (the Pell identity `1393^2 - 2 · 985^2 = -1`), which divides everything,
  so `k ∈ A378983`;
* `sigma(k) = 31 · 39007 = 1209217` and `sigma(k) + 1 = 1209218 = 2 · 604609`
  is not a power of two, so `k ∉ A202274`.

## Formal conventions

* `nextPrime p` is the least prime `> p`; on primes it is `prime(i) ↦
  prime(i+1)`.  `a003961 n` is `∏ p^e ∥ n, nextPrime(p)^e` via
  `Nat.factorization`, so `a003961 1 = 1` and (junk) `a003961 0 = 1`.
* Divisibility is in `ℤ`, with both naturals cast before subtracting.
  `A003961(k)` is odd, so `A003961(k) - 2k ≠ 0` and the `0 ∣ x` convention
  never matters.
* All three sets are restricted to positive `k`; this guard is load-bearing
  for A202274, since `σ 1 0 = 0 = 2^0 - 1`.  A202274's condition is stated as
  `σ 1 k + 1 = 2^m`, avoiding `ℕ` subtraction.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Candidates.A378983Refutation

/-! ## Definitions -/

/-- The least prime strictly greater than `p`; on the `i`-th prime it returns
the `(i+1)`-th prime. -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- A003961: the completely multiplicative function with
`a(prime(i)) = prime(i+1)`, i.e. `n = ∏ p^e ↦ ∏ nextPrime(p)^e`. -/
def a003961 (n : ℕ) : ℕ := n.factorization.prod fun p e => nextPrime p ^ e

/-- A378983 membership: `k ≥ 1` and
`(A003961(k) - 2k) ∣ (A003961(k) - (1 + σ(k)))` in `ℤ`. -/
def IsA378983 (k : ℕ) : Prop :=
  0 < k ∧ ((a003961 k : ℤ) - 2 * k) ∣ ((a003961 k : ℤ) - (1 + σ 1 k))

/-- A028982 membership: `k ≥ 1` is a square or twice a square. -/
def IsA028982 (k : ℕ) : Prop := 0 < k ∧ (IsSquare k ∨ ∃ m : ℕ, k = 2 * m ^ 2)

/-- A202274 membership: `k ≥ 1` and `σ(k) = 2^m - 1` for some `m`, written as
`σ(k) + 1 = 2^m`. -/
def IsA202274 (k : ℕ) : Prop := 0 < k ∧ ∃ m : ℕ, σ 1 k + 1 = 2 ^ m

/-- Membership in A378983 is decidable (used only for the examples). -/
instance (k : ℕ) : Decidable (IsA378983 k) := by
  unfold IsA378983
  infer_instance

/-! ## Basic lemmas -/

/-- `A003961(m · n) = A003961(m) · A003961(n)` for nonzero `m, n`. -/
theorem a003961_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    a003961 (m * n) = a003961 m * a003961 n := by
  unfold a003961
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- `A003961(p^e) = nextPrime(p)^e` for prime `p`. -/
theorem a003961_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a003961 (p ^ e) = nextPrime p ^ e := by
  unfold a003961
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero _)

/-- To identify `nextPrime p`: a prime `q > p` with no prime strictly between. -/
theorem nextPrime_eq {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (hgap : ∀ n, p < n → n < q → ¬ n.Prime) : nextPrime p = q := by
  unfold nextPrime
  rw [Nat.find_eq_iff]
  exact ⟨⟨hpq, hq⟩, fun n hn hprime => hgap n hprime.1 hn hprime.2⟩

/-- The prime after `2` is `3`. -/
theorem nextPrime_two : nextPrime 2 = 3 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by omega

/-- The prime after `3` is `5`. -/
theorem nextPrime_three : nextPrime 3 = 5 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    obtain rfl : n = 4 := by omega
    norm_num

/-- The prime after `5` is `7`. -/
theorem nextPrime_five : nextPrime 5 = 7 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    obtain rfl : n = 6 := by omega
    norm_num

/-- The prime after `7` is `11`. -/
theorem nextPrime_seven : nextPrime 7 = 11 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    interval_cases n <;> norm_num

/-- The prime after `11` is `13`. -/
theorem nextPrime_eleven : nextPrime 11 = 13 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    obtain rfl : n = 12 := by omega
    norm_num

/-- The prime after `13` is `17`. -/
theorem nextPrime_thirteen : nextPrime 13 = 17 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    interval_cases n <;> norm_num

/-- The prime after `17` is `19`. -/
theorem nextPrime_seventeen : nextPrime 17 = 19 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    obtain rfl : n = 18 := by omega
    norm_num

/-- The prime after `23` is `29`. -/
theorem nextPrime_twentythree : nextPrime 23 = 29 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    interval_cases n <;> norm_num

/-- The prime after `29` is `31`. -/
theorem nextPrime_twentynine : nextPrime 29 = 31 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    obtain rfl : n = 30 := by omega
    norm_num

/-- The prime after `31` is `37`. -/
theorem nextPrime_thirtyone : nextPrime 31 = 37 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    interval_cases n <;> norm_num

/-- The prime after `41` is `43`. -/
theorem nextPrime_fortyone : nextPrime 41 = 43 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    obtain rfl : n = 42 := by omega
    norm_num


/-- The prime after `19` is `23`. -/
theorem nextPrime_nineteen : nextPrime 19 = 23 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    interval_cases n <;> norm_num

/-- The prime after `37` is `41`. -/
theorem nextPrime_thirtyseven : nextPrime 37 = 41 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    interval_cases n <;> norm_num

/-- The prime after `197` is `199`. -/
theorem nextPrime_197 : nextPrime 197 = 199 :=
  nextPrime_eq (by norm_num) (by norm_num) fun n hlo hhi => by
    obtain rfl : n = 198 := by omega
    norm_num

/-! ## Examples -/

-- `A003961(1..10) = 1, 3, 5, 9, 7, 15, 11, 27, 25, 21` (OEIS A003961).
example : (List.range 10).map (fun n => a003961 (n + 1)) =
    [1, 3, 5, 9, 7, 15, 11, 27, 25, 21] := by
  have h1 : a003961 1 = 1 := by simp [a003961]
  have h2 : a003961 2 = 3 := by
    rw [← pow_one 2, a003961_prime_pow (by norm_num), nextPrime_two, pow_one]
  have h3 : a003961 3 = 5 := by
    rw [← pow_one 3, a003961_prime_pow (by norm_num), nextPrime_three, pow_one]
  have h4 : a003961 4 = 9 := by
    rw [show 4 = 2 * 2 by norm_num, a003961_mul (by norm_num) (by norm_num), h2]
  have h5 : a003961 5 = 7 := by
    rw [← pow_one 5, a003961_prime_pow (by norm_num), nextPrime_five, pow_one]
  have h6 : a003961 6 = 15 := by
    rw [show 6 = 2 * 3 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h3]
  have h7 : a003961 7 = 11 := by
    rw [← pow_one 7, a003961_prime_pow (by norm_num), nextPrime_seven, pow_one]
  have h8 : a003961 8 = 27 := by
    rw [show 8 = 2 * 4 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h4]
  have h9 : a003961 9 = 25 := by
    rw [show 9 = 3 * 3 by norm_num, a003961_mul (by norm_num) (by norm_num), h3]
  have h10 : a003961 10 = 21 := by
    rw [show 10 = 2 * 5 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h5]
  change [a003961 1, a003961 2, a003961 3, a003961 4, a003961 5,
      a003961 6, a003961 7, a003961 8, a003961 9, a003961 10] =
    [1, 3, 5, 9, 7, 15, 11, 27, 25, 21]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- `19 ∉ A378983`: `A003961(19) - 38 = -15` does not divide `23 - 21 = 2`. -/
theorem not_isA378983_nineteen : ¬ IsA378983 19 := by
  rintro ⟨-, hdvd⟩
  have hf : a003961 19 = 23 := by
    rw [← pow_one 19, a003961_prime_pow (by norm_num), nextPrime_nineteen, pow_one]
  have hs : σ 1 19 = 20 := by decide +kernel
  rw [hf, hs] at hdvd
  norm_num at hdvd

/-- `37 ∉ A378983`: `A003961(37) - 74 = -33` does not divide `41 - 39 = 2`. -/
theorem not_isA378983_thirtyseven : ¬ IsA378983 37 := by
  rintro ⟨-, hdvd⟩
  have hf : a003961 37 = 41 := by
    rw [← pow_one 37, a003961_prime_pow (by norm_num), nextPrime_thirtyseven, pow_one]
  have hs : σ 1 37 = 38 := by decide +kernel
  rw [hf, hs] at hdvd
  norm_num at hdvd

/-- `38 ∉ A378983`: `A003961(38) - 76 = -7` does not divide `69 - 61 = 8`. -/
theorem not_isA378983_thirtyeight : ¬ IsA378983 38 := by
  rintro ⟨-, hdvd⟩
  have hf : a003961 38 = 69 := by
    rw [show (38 : ℕ) = 2 ^ 1 * 19 ^ 1 by norm_num, a003961_mul (by norm_num) (by norm_num),
      a003961_prime_pow (by norm_num), a003961_prime_pow (by norm_num),
      nextPrime_nineteen]
    rw [nextPrime_two]
    norm_num
  have hs : σ 1 38 = 60 := by decide +kernel
  rw [hf, hs] at hdvd
  norm_num at hdvd

-- The terms of A378983 below `42` are exactly the listed
-- `1, 2, 3, 4, 5, 8, 10, 11, 15, 16, 17, 25, 26, 29, 32, 33, 35, 39, 41`.
-- (`19`, `37`, `38` go through the lemmas above: kernel evaluation of
-- `nextPrime 19` and `nextPrime 37` by `decide` is very slow.)
example (k : ℕ) (hk : k < 42) :
    IsA378983 k ↔ k ∈ [1, 2, 3, 4, 5, 8, 10, 11, 15, 16, 17, 25, 26, 29, 32, 33, 35, 39, 41] := by
  have h0 : a003961 0 = 1 := by simp [a003961]
  have h1 : a003961 1 = 1 := by simp [a003961]
  have h2 : a003961 2 = 3 := by
    rw [← pow_one 2, a003961_prime_pow (by norm_num), nextPrime_two, pow_one]
  have h3 : a003961 3 = 5 := by
    rw [← pow_one 3, a003961_prime_pow (by norm_num), nextPrime_three, pow_one]
  have h4 : a003961 4 = 9 := by
    rw [show 4 = 2 * 2 by norm_num, a003961_mul (by norm_num) (by norm_num), h2]
  have h5 : a003961 5 = 7 := by
    rw [← pow_one 5, a003961_prime_pow (by norm_num), nextPrime_five, pow_one]
  have h6 : a003961 6 = 15 := by
    rw [show 6 = 2 * 3 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h3]
  have h7 : a003961 7 = 11 := by
    rw [← pow_one 7, a003961_prime_pow (by norm_num), nextPrime_seven, pow_one]
  have h8 : a003961 8 = 27 := by
    rw [show 8 = 2 * 4 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h4]
  have h9 : a003961 9 = 25 := by
    rw [show 9 = 3 * 3 by norm_num, a003961_mul (by norm_num) (by norm_num), h3]
  have h10 : a003961 10 = 21 := by
    rw [show 10 = 2 * 5 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h5]
  have h11 : a003961 11 = 13 := by
    rw [← pow_one 11, a003961_prime_pow (by norm_num), nextPrime_eleven, pow_one]
  have h12 : a003961 12 = 45 := by
    rw [show 12 = 3 * 4 by norm_num, a003961_mul (by norm_num) (by norm_num), h3, h4]
  have h13 : a003961 13 = 17 := by
    rw [← pow_one 13, a003961_prime_pow (by norm_num), nextPrime_thirteen, pow_one]
  have h14 : a003961 14 = 33 := by
    rw [show 14 = 2 * 7 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h7]
  have h15 : a003961 15 = 35 := by
    rw [show 15 = 3 * 5 by norm_num, a003961_mul (by norm_num) (by norm_num), h3, h5]
  have h16 : a003961 16 = 81 := by
    rw [show 16 = 2 ^ 4 by norm_num, a003961_prime_pow (by norm_num), nextPrime_two]
    norm_num
  have h17 : a003961 17 = 19 := by
    rw [← pow_one 17, a003961_prime_pow (by norm_num), nextPrime_seventeen, pow_one]
  have h18 : a003961 18 = 75 := by
    rw [show 18 = 2 * 9 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h9]
  have h19 : a003961 19 = 23 := by
    rw [← pow_one 19, a003961_prime_pow (by norm_num), nextPrime_nineteen, pow_one]
  have h20 : a003961 20 = 63 := by
    rw [show 20 = 4 * 5 by norm_num, a003961_mul (by norm_num) (by norm_num), h4, h5]
  have h21 : a003961 21 = 55 := by
    rw [show 21 = 3 * 7 by norm_num, a003961_mul (by norm_num) (by norm_num), h3, h7]
  have h22 : a003961 22 = 39 := by
    rw [show 22 = 2 * 11 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h11]
  have h23 : a003961 23 = 29 := by
    rw [← pow_one 23, a003961_prime_pow (by norm_num), nextPrime_twentythree, pow_one]
  have h24 : a003961 24 = 135 := by
    rw [show 24 = 3 * 8 by norm_num, a003961_mul (by norm_num) (by norm_num), h3, h8]
  have h25 : a003961 25 = 49 := by
    rw [show 25 = 5 ^ 2 by norm_num, a003961_prime_pow (by norm_num), nextPrime_five]
    norm_num
  have h26 : a003961 26 = 51 := by
    rw [show 26 = 2 * 13 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h13]
  have h27 : a003961 27 = 125 := by
    rw [show 27 = 3 ^ 3 by norm_num, a003961_prime_pow (by norm_num), nextPrime_three]
    norm_num
  have h28 : a003961 28 = 99 := by
    rw [show 28 = 4 * 7 by norm_num, a003961_mul (by norm_num) (by norm_num), h4, h7]
  have h29 : a003961 29 = 31 := by
    rw [← pow_one 29, a003961_prime_pow (by norm_num), nextPrime_twentynine, pow_one]
  have h30 : a003961 30 = 105 := by
    rw [show 30 = 5 * 6 by norm_num, a003961_mul (by norm_num) (by norm_num), h5, h6]
  have h31 : a003961 31 = 37 := by
    rw [← pow_one 31, a003961_prime_pow (by norm_num), nextPrime_thirtyone, pow_one]
  have h32 : a003961 32 = 243 := by
    rw [show 32 = 2 ^ 5 by norm_num, a003961_prime_pow (by norm_num), nextPrime_two]
    norm_num
  have h33 : a003961 33 = 65 := by
    rw [show 33 = 3 * 11 by norm_num, a003961_mul (by norm_num) (by norm_num), h3, h11]
  have h34 : a003961 34 = 57 := by
    rw [show 34 = 2 * 17 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h17]
  have h35 : a003961 35 = 77 := by
    rw [show 35 = 5 * 7 by norm_num, a003961_mul (by norm_num) (by norm_num), h5, h7]
  have h36 : a003961 36 = 225 := by
    rw [show 36 = 4 * 9 by norm_num, a003961_mul (by norm_num) (by norm_num), h4, h9]
  have h37 : a003961 37 = 41 := by
    rw [← pow_one 37, a003961_prime_pow (by norm_num), nextPrime_thirtyseven, pow_one]
  have h38 : a003961 38 = 69 := by
    rw [show 38 = 2 * 19 by norm_num, a003961_mul (by norm_num) (by norm_num), h2, h19]
  have h39 : a003961 39 = 85 := by
    rw [show 39 = 3 * 13 by norm_num, a003961_mul (by norm_num) (by norm_num), h3, h13]
  have h40 : a003961 40 = 189 := by
    rw [show 40 = 8 * 5 by norm_num, a003961_mul (by norm_num) (by norm_num), h8, h5]
  have h41 : a003961 41 = 43 := by
    rw [← pow_one 41, a003961_prime_pow (by norm_num), nextPrime_fortyone, pow_one]
  interval_cases k <;>
    simp only [IsA378983, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
    h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41] <;> decide +kernel


/-! ## The conjecture -/

/-- **Karttunen's conjecture (A378983, Antti Karttunen, 2024).**

Formalized: a natural number is a square-or-twice-square term of A378983 if
and only if it is a term of A202274. -/
def Conjecture : Prop :=
  ∀ k : ℕ, IsA028982 k ∧ IsA378983 k ↔ IsA202274 k

/-! ## Refutation -/

/-- `970225 = 5^2 · 197^2`. -/
theorem witness_eq : (970225 : ℕ) = 5 ^ 2 * 197 ^ 2 := by norm_num

/-- `A003961(970225) = 7^2 · 199^2 = 1940449`. -/
theorem a003961_witness : a003961 970225 = 1940449 := by
  rw [witness_eq, a003961_mul (by norm_num) (by norm_num),
    a003961_prime_pow (by norm_num), a003961_prime_pow (by norm_num),
    nextPrime_five, nextPrime_197]
  norm_num

/-- `σ(970225) = σ(5^2) · σ(197^2) = 31 · 39007 = 1209217`. -/
theorem sigma_witness : σ 1 970225 = 1209217 := by
  rw [witness_eq, isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]
  simp [Finset.sum_range_succ]

/-- `970225 = 985^2` is a square, hence in A028982. -/
theorem isA028982_witness : IsA028982 970225 :=
  ⟨by norm_num, Or.inl ⟨985, by norm_num⟩⟩

/-- `970225 ∈ A378983`: here `A003961(k) - 2k = -1`. -/
theorem isA378983_witness : IsA378983 970225 := by
  refine ⟨by norm_num, ?_⟩
  rw [a003961_witness]
  have hunit : ((1940449 : ℕ) : ℤ) - 2 * ((970225 : ℕ) : ℤ) = -1 := by norm_num
  rw [hunit]
  exact isUnit_neg_one.dvd

/-- `970225 ∉ A202274`: `σ(970225) + 1 = 1209218` lies strictly between
`2^20` and `2^21`. -/
theorem not_isA202274_witness : ¬ IsA202274 970225 := by
  rintro ⟨-, m, hm⟩
  rw [sigma_witness] at hm
  rcases Nat.lt_or_ge m 21 with hlt | hge
  · have hle : 2 ^ m ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hle : 2 ^ 21 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hge
    omega

/-- **Karttunen's A378983 conjecture is false.**

Counterexample: `k = 970225 = 985^2 = 5^2 · 197^2`.  It is a square, and
`A003961(k) = 1393^2` with `1393^2 - 2 · 985^2 = -1` (a Pell coincidence), so
`-1 ∣ A003961(k) - (1 + σ(k))` puts `k` in A378983.  But
`σ(k) + 1 = 1209218 = 2 · 604609` is not a power of two, so `k ∉ A202274`.
The same mechanism admits `25` (`A003961(25) - 50 = -1`), where it happens
that `σ(25) = 31` is a Mersenne number. -/
theorem conjecture_false : ¬ Conjecture := by
  intro hconj
  exact not_isA202274_witness
    ((hconj 970225).mp ⟨isA028982_witness, isA378983_witness⟩)

end Candidates.A378983Refutation
