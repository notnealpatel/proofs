import Sorry.NumberTheory.EuclidMullin

/-!
# Chua prefix invariants and the divisor/subset bridge

Source: Andrew R. Booker, *A variant of the Euclid--Mullin sequence containing every
prime*, arXiv:1605.08929v1 (2016), Introduction paragraphs 3--5. This module proves
support properties of the actual `factorProduct`, `chuaProduct`, and `chua` definitions
in `EuclidMullin`, without using any of its five admitted claims. Lean index `0` is
source `p₁`; `chuaProduct n` contains exactly the indices in `Finset.range n`.

## Load-bearing invariants and exact maps

For squarefree `N`, an old prime dividing both `N` and `d + N/d`, with `d ∣ N`,
would divide both complementary factors and hence have its square divide `N`.
`prime_not_dvd_divisor_sum` formalizes this contradiction; taking the product over
all divisors yields `coprime_factorProduct`. Induction then gives squarefree actual
prefixes and fresh selected primes. Earlier terms divide later prefixes, so freshness
gives `chua_injective`. These are consequences of the deterministic recurrence,
not extra path hypotheses.

The generic squarefree divisor/subset bridge sends a divisor `d` to
`d.primeFactors`; the inverse multiplies a subset of `N.primeFactors`. For the actual
orbit, `chuaProduct_primeFactors` identifies those primes with the image of earlier
indices. `chua_mem_divisors_iff_unique_subset_product` therefore gives the precise
bijection `s ↦ s.prod chua` for `s ⊆ range n`; its inverse is obtained by lifting the
divisor's prime-factor set through the injective map `chua`. Taking prime-factor sets
proves `chua_subset_product_injective`.

`chua_complement_product` proves the quotient is exactly the complementary subset
product, using positivity and `Finset.prod_sdiff`. Empty and full subsets are allowed:
at `n = 0` there is one empty subset, both products are `1`, and the factor sum is `2`.
`factorProduct_chua_eq_subset_product` reindexes the *entire* product, retaining repeated
sums from complementary subsets, not just its prime support. Finally
`chua_dvd_subset_choice` supplies an actual available sum and
`chua_le_prime_dvd_subset_choice` supplies global leastness over every subset and every
prime divisor. `chua_zero` proves the first term independently of Alekseyev's admission.

## Remaining target boundary

These completed proofs justify using Booker's subset language for the divisor-product
orbit; they do not prove coverage, least quadratic-residue-prime selection, or the
existence theorem for arbitrary generalized paths. For quadratic-character work, start
with the supplied subset witness, use freshness to make its product invertible modulo
the selected prime, and derive `x² = -chuaProduct n`. Proving that the least prime with
that residue condition is realizable by an actual divisor is the unpaid converse,
not a consequence of the bijection alone. Keep the initial denominator `2` separate
from ordinary odd-prime Legendre notation.

All named theorems here have completed proof bodies. Existing focused Lean 4.33.0-rc1
checks reported no transitive `sorryAx` for them; imported admissions are not used.
The in-file `#print axioms` commands allow that boundary to be checked again. Finite
sequence agreement is neither needed for these proofs nor evidence for the admissions.
-/
set_option autoImplicit false

namespace EuclidMullinClaims

/-- A prime already in a squarefree product cannot divide any generalized choice. -/
theorem prime_not_dvd_divisor_sum {N p d : ℕ} (hN : Squarefree N)
    (hp : Nat.Prime p) (hpN : p ∣ N) (hd : d ∣ N) : ¬ p ∣ d + N / d := by
  intro hsum
  have hpMul : p ∣ d * (N / d) := by rwa [Nat.mul_div_cancel' hd]
  have hboth : p ∣ d ∧ p ∣ N / d := by
    rcases hp.dvd_mul.mp hpMul with hpd | hpq
    · exact ⟨hpd, (Nat.dvd_add_iff_right hpd).mpr hsum⟩
    · exact ⟨(Nat.dvd_add_iff_left hpq).mpr hsum, hpq⟩
  apply (Nat.squarefree_iff_prime_squarefree.mp hN) p hp
  have := mul_dvd_mul hboth.1 hboth.2
  rwa [Nat.mul_div_cancel' hd] at this

/-- No prime factor of a squarefree state divides Booker's complete factor product. -/
theorem prime_not_dvd_factorProduct {N p : ℕ} (hN : Squarefree N)
    (hp : Nat.Prime p) (hpN : p ∣ N) : ¬ p ∣ factorProduct N := by
  intro h
  obtain ⟨d, hd, hpd⟩ := hp.prime.dvd_finsetProd_iff (fun d => d + N / d) |>.mp h
  exact prime_not_dvd_divisor_sum hN hp hpN (Nat.mem_divisors.mp hd).1 hpd

/-- Every squarefree state is coprime to the product used to choose the next prime. -/
theorem coprime_factorProduct {N : ℕ} (hN : Squarefree N) :
    Nat.Coprime N (factorProduct N) := by
  apply Nat.coprime_of_dvd
  intro p hp hpN
  exact prime_not_dvd_factorProduct hN hp hpN

/-- The orbit's successor equation, using the existing next-term function. -/
theorem chuaProduct_succ (n : ℕ) :
    chuaProduct (n + 1) = chuaProduct n * chua n := by rfl

/-- The actual Chua prefix states are squarefree, including the empty state `1`. -/
theorem chuaProduct_squarefree : ∀ n : ℕ, Squarefree (chuaProduct n)
  | 0 => by simp [chuaProduct]
  | n + 1 => by
      rw [chuaProduct_succ]
      apply Nat.squarefree_mul_iff.mpr
      have hcop : Nat.Coprime (chuaProduct n) (chua n) := by
        apply (coprime_factorProduct (chuaProduct_squarefree n)).of_dvd_right
        exact Nat.minFac_dvd _
      exact ⟨hcop, chuaProduct_squarefree n, (chua_prime n).prime.squarefree⟩

/-- The selected prime is new: it does not divide the preceding state. -/
theorem chua_not_dvd_prefix (n : ℕ) : ¬ chua n ∣ chuaProduct n := by
  intro h
  exact prime_not_dvd_factorProduct (chuaProduct_squarefree n) (chua_prime n) h
    (Nat.minFac_dvd _)

/-- Every earlier term divides the prefix containing it. -/
theorem chua_dvd_prefix {i n : ℕ} (hi : i < n) : chua i ∣ chuaProduct n := by
  rw [chuaProduct_eq_prod_range]
  exact Finset.dvd_prod_of_mem chua (Finset.mem_range.mpr hi)

/-- Earlier and later terms of the actual deterministic Chua sequence differ. -/
theorem chua_ne_of_lt {i j : ℕ} (hij : i < j) : chua i ≠ chua j := by
  intro h
  exact chua_not_dvd_prefix j (h ▸ chua_dvd_prefix hij)

/-- The Chua sequence is injective; freshness is a consequence, not an assumption. -/
theorem chua_injective : Function.Injective chua := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (chua_ne_of_lt hij h)
  · exact hij
  · exact False.elim (chua_ne_of_lt hij h.symm)

/-- For a squarefree natural number, every divisor is a product of a subset of
its distinct prime factors, and every such subset gives a divisor. -/
theorem squarefree_mem_divisors_iff_subset_product {N d : ℕ} (hN : Squarefree N) :
    d ∈ N.divisors ↔ ∃ s : Finset ℕ, s ⊆ N.primeFactors ∧ s.prod id = d := by
  constructor
  · intro hd
    have hdN := (Nat.mem_divisors.mp hd).1
    exact ⟨d.primeFactors, Nat.primeFactors_mono hdN hN.ne_zero,
      Nat.prod_primeFactors_of_squarefree (hN.squarefree_of_dvd hdN)⟩
  · rintro ⟨s, hs, rfl⟩
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hN.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hN]
    exact Finset.prod_dvd_prod_of_subset s N.primeFactors id hs

/-- The prime factors of any finite collection of Chua terms are precisely those
terms. Injectivity justifies passing from an indexed product to its image set. -/
theorem chua_primeFactors_prod (s : Finset ℕ) :
    (s.prod chua).primeFactors = s.image chua := by
  have hprod : (s.image chua).prod id = s.prod chua :=
    Finset.prod_image (fun _ _ _ _ h => chua_injective h)
  rw [← hprod]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact chua_prime i

/-- The reachable state's prime factors are exactly its earlier terms. -/
theorem chuaProduct_primeFactors (n : ℕ) :
    (chuaProduct n).primeFactors = (Finset.range n).image chua := by
  rw [chuaProduct_eq_prod_range, chua_primeFactors_prod]

/-- Distinct subsets of indices have distinct products; this is stronger than an
image-equality statement. -/
theorem chua_subset_product_injective : Function.Injective (fun s : Finset ℕ => s.prod chua) := by
  intro s t h
  change s.prod chua = t.prod chua at h
  apply Finset.image_injective chua_injective
  rw [← chua_primeFactors_prod, ← chua_primeFactors_prod, h]

/-- Every subset product is positive, including the empty subset product `1`. -/
theorem chua_subset_product_pos (s : Finset ℕ) : 0 < s.prod chua := by
  exact Finset.prod_pos (fun i _ => (chua_prime i).pos)

/-- Exact correspondence between all positive divisors and all subsets of the
actual earlier indices. The full subset and the empty subset are both permitted. -/
theorem chua_mem_divisors_iff_subset_product (n d : ℕ) :
    d ∈ (chuaProduct n).divisors ↔
      ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ s.prod chua = d := by
  rw [squarefree_mem_divisors_iff_subset_product (chuaProduct_squarefree n),
    chuaProduct_primeFactors]
  constructor
  · rintro ⟨t, ht, htd⟩
    obtain ⟨s, hs, hst⟩ := Finset.subset_image_iff.mp ht
    refine ⟨s, hs, ?_⟩
    rw [← hst] at htd
    have hprod : (s.image chua).prod id = s.prod chua :=
      Finset.prod_image (fun _ _ _ _ h => chua_injective h)
    rwa [hprod] at htd
  · rintro ⟨s, hs, hsd⟩
    refine ⟨s.image chua, Finset.image_subset_image hs, ?_⟩
    rw [Finset.prod_image (fun _ _ _ _ h => chua_injective h)]
    exact hsd

/-- Each divisor has exactly one earlier-index subset representation. -/
theorem chua_mem_divisors_iff_unique_subset_product (n d : ℕ) :
    d ∈ (chuaProduct n).divisors ↔
      ∃! s : Finset ℕ, s ⊆ Finset.range n ∧ s.prod chua = d := by
  constructor
  · intro hd
    obtain ⟨s, hs, hsd⟩ := (chua_mem_divisors_iff_subset_product n d).mp hd
    refine ⟨s, ⟨hs, hsd⟩, ?_⟩
    intro t ht
    exact chua_subset_product_injective (ht.2.trans hsd.symm)
  · rintro ⟨s, hs, _⟩
    exact (chua_mem_divisors_iff_subset_product n d).mpr ⟨s, hs⟩

/-- Truncated natural division is exact here: the quotient is the complementary
subset product, since the divisor product is positive and divides the state. -/
theorem chua_complement_product (n : ℕ) {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    ((Finset.range n) \ s).prod chua = chuaProduct n / s.prod chua := by
  symm
  apply Nat.div_eq_of_eq_mul_left (chua_subset_product_pos s)
  rw [chuaProduct_eq_prod_range]
  exact (Finset.prod_sdiff hs).symm

/-- Boundary cases of the bridge, with no nonempty/proper-subset restriction. -/
theorem chua_subset_product_boundaries (n : ℕ) :
    (∅ : Finset ℕ).prod chua = 1 ∧
    (Finset.range n).prod chua = chuaProduct n ∧
    chuaProduct n / 1 = chuaProduct n ∧
    chuaProduct n / chuaProduct n = 1 := by
  exact ⟨Finset.prod_empty, (chuaProduct_eq_prod_range n).symm,
    Nat.div_one _, Nat.div_self (chuaProduct_pos n)⟩

/-- Booker's divisor factor product is exactly the product over all subsets of
earlier indices, with the two complementary products in every factor. This is an
identity of products, not merely of their prime supports or least factors. -/
theorem factorProduct_chua_eq_subset_product (n : ℕ) :
    factorProduct (chuaProduct n) =
      ((Finset.range n).powerset).prod
        (fun s => s.prod chua + ((Finset.range n) \ s).prod chua) := by
  symm
  unfold factorProduct
  apply Finset.prod_bij (fun s _ => s.prod chua)
  · intro s hs
    exact (chua_mem_divisors_iff_subset_product n (s.prod chua)).mpr
      ⟨s, Finset.mem_powerset.mp hs, rfl⟩
  · intro s _ t _ h
    exact chua_subset_product_injective h
  · intro d hd
    obtain ⟨s, hs, hsd⟩ := (chua_mem_divisors_iff_subset_product n d).mp hd
    exact ⟨s, Finset.mem_powerset.mpr hs, hsd⟩
  · intro s hs
    rw [chua_complement_product n (Finset.mem_powerset.mp hs)]

/-- At every stage the actual selected prime divides an available subset sum. -/
theorem chua_dvd_subset_choice (n : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range n ∧
      chua n ∣ s.prod chua + ((Finset.range n) \ s).prod chua := by
  have hd : chua n ∣ factorProduct (chuaProduct n) := Nat.minFac_dvd _
  rw [factorProduct_chua_eq_subset_product] at hd
  obtain ⟨s, hs, hsd⟩ := (chua_prime n).prime.dvd_finsetProd_iff
    (fun s => s.prod chua + ((Finset.range n) \ s).prod chua) |>.mp hd
  exact ⟨s, Finset.mem_powerset.mp hs, hsd⟩

/-- Global leastness: not just a prime divisor of one arbitrarily chosen subset
sum, but no larger than any prime divisor of any permitted subset sum. -/
theorem chua_le_prime_dvd_subset_choice (n p : ℕ) (hp : Nat.Prime p)
    {s : Finset ℕ} (hs : s ⊆ Finset.range n)
    (hd : p ∣ s.prod chua + ((Finset.range n) \ s).prod chua) : chua n ≤ p := by
  apply Nat.minFac_le_of_dvd hp.two_le
  rw [factorProduct_chua_eq_subset_product]
  exact hd.trans (Finset.dvd_prod_of_mem
    (fun s => s.prod chua + ((Finset.range n) \ s).prod chua)
    (Finset.mem_powerset.mpr hs))

/-- The forced initial Chua prime is `2`, without using the admitted C4 claim. -/
theorem chua_zero : chua 0 = 2 := by
  norm_num [chua, chuaProduct, factorProduct, Nat.minFac]

#print axioms prime_not_dvd_divisor_sum
#print axioms prime_not_dvd_factorProduct
#print axioms coprime_factorProduct
#print axioms chuaProduct_succ
#print axioms chuaProduct_squarefree
#print axioms chua_not_dvd_prefix
#print axioms chua_dvd_prefix
#print axioms chua_ne_of_lt
#print axioms chua_injective
#print axioms squarefree_mem_divisors_iff_subset_product
#print axioms chua_primeFactors_prod
#print axioms chuaProduct_primeFactors
#print axioms chua_subset_product_injective
#print axioms chua_subset_product_pos
#print axioms chua_mem_divisors_iff_subset_product
#print axioms chua_mem_divisors_iff_unique_subset_product
#print axioms chua_complement_product
#print axioms chua_subset_product_boundaries
#print axioms factorProduct_chua_eq_subset_product
#print axioms chua_dvd_subset_choice
#print axioms chua_le_prime_dvd_subset_choice
#print axioms chua_zero

end EuclidMullinClaims
