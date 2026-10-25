import Sorry.Mining.Enumerative.A211480Claims
import Sorry.Mining.Enumerative.A211480Lattice

set_option autoImplicit false

namespace Mining.Enumerative.A211480Signed
open Mining.Enumerative.A211480Lattice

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

end Mining.Enumerative.A211480Signed
