module

public import Enumerative.A211480Definitions
public import Enumerative.A211480Lattice

/-!
A211480: proved cardinalities of two disjoint overflow regions.

After adding n to each signed coordinate, the signed box becomes
0 ≤ r,s,t ≤ 2n at coin weight 6n+1. Here `badW` is r > 2n and `badX` is
s > 2n in the UNRESTRICTED finite coin class. Adding/subtracting 2n+1 in
the first coordinate proves card(badW) = P(4n); doing so in the second
proves card(badX) = P(2n−1) for n ≥ 1. The latter hypothesis prevents a
false truncated-predecessor identity at zero. Both regions cannot meet:
their weighted contribution would already be at least 6n+3.

These bijections and disjointness do not depend on the structural conjecture.
The bounded class and the signed-box shift below complete the exhaustive finite
decomposition P(6n+1) = S(n)+P(4n)+P(2n−1) for positive n. Together with
the lattice residue formulas and proved partition bridge, this supplies the
remaining counting bridge described in `A211480Claims`.
-/

@[expose] public section

set_option autoImplicit false

namespace Enumerative.A211480Signed
open Enumerative.A211480Lattice
open Enumerative.A211480

/-- Coin triples at level `6n+1` whose first two coordinates lie in the
shifted box. The weight equation forces the same bound on the third. -/
def boundedCoinTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (coinTriples (6 * n + 1)).filter fun p =>
    p.1 ≤ 2 * n ∧ p.2.1 ≤ 2 * n

/-- Membership in the bounded class also bounds the third coordinate. -/
theorem boundedCoinTriples_third_le (n : ℕ) (p : ℕ × ℕ × ℕ)
    (hp : p ∈ boundedCoinTriples n) : p.2.2 ≤ 2 * n := by
  have hw : p.1 + 2 * p.2.1 + 3 * p.2.2 = 6 * n + 1 :=
    (mem_coinTriples _ _).mp (Finset.mem_filter.mp hp).1
  omega

/-- Adding `n` to each signed coordinate identifies the signed box with the
bounded nonnegative coin triples. -/
theorem card_boundedCoinTriples (n : ℕ) :
    (boundedCoinTriples n).card = signedTripleCount n := by
  unfold signedTripleCount
  symm
  apply Finset.card_bij (fun p _ =>
    ((p.1 + (n : ℤ)).toNat, (p.2.1 + (n : ℤ)).toNat,
      (p.2.2 + (n : ℤ)).toNat))
  · intro p hp
    rcases p with ⟨w, x, y⟩
    simp only [signedTriples, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_Icc] at hp
    have hw : 0 ≤ w + (n : ℤ) := by omega
    have hx : 0 ≤ x + (n : ℤ) := by omega
    have hy : 0 ≤ y + (n : ℤ) := by omega
    have hcw := Int.toNat_of_nonneg hw
    have hcx := Int.toNat_of_nonneg hx
    have hcy := Int.toNat_of_nonneg hy
    simp only [boundedCoinTriples, Finset.mem_filter, mem_coinTriples]
    omega
  · intro p hp q hq heq
    rcases p with ⟨w, x, y⟩
    rcases q with ⟨w', x', y'⟩
    simp only [signedTriples, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_Icc] at hp hq
    simp only [Prod.mk.injEq] at heq ⊢
    omega
  · intro p hp
    rcases p with ⟨r, s, t⟩
    have ht : t ≤ 2 * n := boundedCoinTriples_third_le n (r, s, t) hp
    simp only [boundedCoinTriples, Finset.mem_filter, mem_coinTriples] at hp
    refine ⟨((r : ℤ) - n, (s : ℤ) - n, (t : ℤ) - n), ?_, ?_⟩
    · simp only [signedTriples, Finset.mem_filter, Finset.product_eq_sprod,
        Finset.mem_product, Finset.mem_Icc]
      omega
    · simp

/-- Solutions at level `6n+1` whose first coordinate exceeds the shifted box. -/
def badW (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (coinTriples (6 * n + 1)).filter fun p => 2 * n < p.1

/-- Solutions at level `6n+1` whose second coordinate exceeds the shifted box. -/
def badX (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (coinTriples (6 * n + 1)).filter fun p => 2 * n < p.2.1

/-- Shifting the first coordinate down by `2n+1` identifies the first bad region
with the coin triples at level `4n`. -/
theorem card_badW (n : ℕ) : (badW n).card = coinCount (4 * n) := by
  unfold coinCount
  symm
  apply Finset.card_bij (fun p _ => (p.1 + (2 * n + 1), p.2.1, p.2.2))
  · intro p hp
    simp [coinTriples] at hp
    simp [badW, coinTriples]
    omega
  · intro p hp q hq heq
    rcases p with ⟨r, s, t⟩
    rcases q with ⟨r', s', t'⟩
    simp only [Prod.mk.injEq] at heq ⊢
    omega
  · intro p hp
    rcases p with ⟨w, x, y⟩
    simp [badW, coinTriples] at hp
    refine ⟨(w - (2 * n + 1), x, y), ?_, ?_⟩
    · simp [coinTriples]
      omega
    · simp
      omega

/-- Shifting the second coordinate down by `2n+1` identifies the second bad
region with the coin triples at level `2n-1`. -/
theorem card_badX (n : ℕ) (hn : 1 ≤ n) : (badX n).card = coinCount (2 * n - 1) := by
  unfold coinCount
  symm
  apply Finset.card_bij (fun p _ => (p.1, p.2.1 + (2 * n + 1), p.2.2))
  · intro p hp
    simp [coinTriples] at hp
    simp [badX, coinTriples]
    omega
  · intro p hp q hq heq
    rcases p with ⟨r, s, t⟩
    rcases q with ⟨r', s', t'⟩
    simp only [Prod.mk.injEq] at heq ⊢
    omega
  · intro p hp
    rcases p with ⟨w, x, y⟩
    simp [badX, coinTriples] at hp
    refine ⟨(w, x - (2 * n + 1), y), ?_, ?_⟩
    · simp [coinTriples]
      omega
    · simp
      omega

/-- The two bad regions cannot overlap: their first two weighted coordinates
already contribute at least `6n+3`. -/
theorem badW_disjoint_badX (n : ℕ) : Disjoint (badW n) (badX n) := by
  rw [Finset.disjoint_left]
  intro p hpw hpx
  simp [badW, badX, coinTriples] at hpw hpx
  omega

/-- Every coin triple is uniquely accounted for by the bounded region or one
of the two disjoint overflow regions. -/
theorem card_bounded_bad_decomposition (n : ℕ) :
    (coinTriples (6 * n + 1)).card =
      (boundedCoinTriples n).card + (badW n).card + (badX n).card := by
  have h_exhaustive :
      coinTriples (6 * n + 1) =
        boundedCoinTriples n ∪ (badW n ∪ badX n) := by
    ext p
    simp only [boundedCoinTriples, badW, badX, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · intro hp
      by_cases hw : p.1 ≤ 2 * n
      · by_cases hx : p.2.1 ≤ 2 * n
        · exact Or.inl ⟨hp, hw, hx⟩
        · exact Or.inr (Or.inr ⟨hp, by omega⟩)
      · exact Or.inr (Or.inl ⟨hp, by omega⟩)
    · rintro (hp | hp | hp) <;> exact hp.1
  have h_bounded_disjoint :
      Disjoint (boundedCoinTriples n) (badW n ∪ badX n) := by
    rw [Finset.disjoint_left]
    intro p hp hbad
    simp only [boundedCoinTriples, badW, badX, Finset.mem_union,
      Finset.mem_filter] at hp hbad
    rcases hp with ⟨_, hw, hx⟩
    rcases hbad with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> omega
  rw [h_exhaustive,
    Finset.card_union_of_disjoint h_bounded_disjoint,
    Finset.card_union_of_disjoint (badW_disjoint_badX n)]
  omega

/-- The unrestricted three-coin class decomposes into the shifted signed box
and the two overflow classes. -/
theorem signed_decomposition (n : ℕ) (hn : 1 ≤ n) :
    coinCount (6 * n + 1) = signedTripleCount n +
      coinCount (4 * n) + coinCount (2 * n - 1) := by
  change (coinTriples (6 * n + 1)).card = signedTripleCount n +
    coinCount (4 * n) + coinCount (2 * n - 1)
  rw [card_bounded_bad_decomposition, card_boundedCoinTriples,
    card_badW, card_badX n hn]

end Enumerative.A211480Signed
