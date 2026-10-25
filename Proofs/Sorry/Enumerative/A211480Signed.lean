import Sorry.Enumerative.A211480Claims
import Sorry.Enumerative.A211480Lattice

/-!
A211480: proved cardinalities of two disjoint overflow regions.

After adding n to each signed coordinate, the desired box should become
0 ≤ r,s,t ≤ 2n at coin weight 6n+1. Here `badW` is r > 2n and `badX` is
s > 2n in the UNRESTRICTED finite coin class. Adding/subtracting 2n+1 in
the first coordinate proves card(badW) = P(4n); doing so in the second
proves card(badX) = P(2n−1) for n ≥ 1. The latter hypothesis prevents a
false truncated-predecessor identity at zero. Both regions cannot meet:
their weighted contribution would already be at least 6n+3.

These bijections and disjointness do not depend on the admitted conjecture.
UNPAID: construct the actual signed-box ↔ bounded-natural-triples bijection,
show the third bound automatic from 3(2n+1) > 6n+1, and prove the exhaustive
finite decomposition P(6n+1) = S(n)+P(4n)+P(2n−1). Then the lattice residue
formulas and proved partition bridge complete the route in `A211480Claims`.
No main equality is proved simply by importing these bad-region lemmas.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.A211480Signed
open Sorry.Enumerative.A211480Lattice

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

end Sorry.Enumerative.A211480Signed
