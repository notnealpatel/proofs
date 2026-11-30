module

public import Erdos.Erdos132.TwoInteriorCircle

@[expose] public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreeMixed

/-- With a unique pair differing in both transverse coordinates, every remaining
point projects to one of the two opposite corners of that pair's rectangle. -/
theorem transverse_corner {X : Finset (Fin 3 → ℚ)}
    {A B p : Fin 3 → ℚ} (hp : p ∈ X) (hpA : p ≠ A) (hpB : p ≠ B)
    (hAB1 : A 1 ≠ B 1) (hAB2 : A 2 ≠ B 2)
    (hunique : ∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
      (x = A ∧ y = B) ∨ (x = B ∧ y = A))
    (hA : A ∈ X) (hB : B ∈ X) :
    (p 1 = A 1 ∧ p 2 = B 2) ∨ (p 1 = B 1 ∧ p 2 = A 2) := by
  have hcoverA : p 1 = A 1 ∨ p 2 = A 2 := by
    by_contra hn
    push Not at hn
    rcases hunique p hp A hA hn.1 hn.2 with h | h
    · exact hpA h.1
    · exact hpB h.1
  have hcoverB : p 1 = B 1 ∨ p 2 = B 2 := by
    by_contra hn
    push Not at hn
    rcases hunique p hp B hB hn.1 hn.2 with h | h
    · exact hpA h.1
    · exact hpB h.1
  rcases hcoverA with ha | ha
  · rcases hcoverB with hb | hb
    · exact False.elim (hAB1 (ha.symm.trans hb))
    · exact Or.inl ⟨ha, hb⟩
  · rcases hcoverB with hb | hb
    · exact Or.inr ⟨hb, ha⟩
    · exact False.elim (hAB2 (ha.symm.trans hb))

/-- The complete affine two-plane reduction: after deleting the unique exceptional
pair, every remaining point lies on one line parallel to the planes' intersection.
The two alternatives explicitly retain the transverse nonzero arms. -/
theorem core_on_one_line {X : Finset (Fin 3 → ℚ)}
    {A B : Fin 3 → ℚ} (hA : A ∈ X) (hB : B ∈ X)
    (hAB1 : A 1 ≠ B 1) (hAB2 : A 2 ≠ B 2)
    (hunique : ∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
      (x = A ∧ y = B) ∨ (x = B ∧ y = A)) :
    (∀ p ∈ X, p ≠ A → p ≠ B → p 1 = A 1 ∧ p 2 = B 2) ∨
    (∀ p ∈ X, p ≠ A → p ≠ B → p 1 = B 1 ∧ p 2 = A 2) := by
  classical
  by_cases hc : ∃ p ∈ X, p ≠ A ∧ p ≠ B ∧ p 1 = A 1 ∧ p 2 = B 2
  · obtain ⟨p, hp, hpA, hpB, hp1, hp2⟩ := hc
    left
    intro q hq hqA hqB
    rcases transverse_corner hq hqA hqB hAB1 hAB2 hunique hA hB with hqcorner | hqcorner
    · exact hqcorner
    · have hpq1 : p 1 ≠ q 1 := by rw [hp1, hqcorner.1]; exact hAB1
      have hpq2 : p 2 ≠ q 2 := by rw [hp2, hqcorner.2]; exact hAB2.symm
      rcases hunique p hp q hq hpq1 hpq2 with h | h
      · exact False.elim (hpA h.1)
      · exact False.elim (hpB h.1)
  · right
    intro p hp hpA hpB
    rcases transverse_corner hp hpA hpB hAB1 hAB2 hunique hA hB with h | h
    · exact False.elim (hc ⟨p, hp, hpA, hpB, h⟩)
    · exact h

/-- A collision-free exceptional length is strictly larger than every core-line
length when it is a diameter. Equality is excluded using its entire length class,
not a false uniqueness assertion for arbitrary diameter classes. -/
theorem core_dist_lt_exceptional
    (F : (Fin 3 → ℚ) →ₗ[ℚ] TwoInteriorCircle.Plane)
    {X : Finset (Fin 3 → ℚ)} {A B C D : Fin 3 → ℚ}
    (hA : A ∈ X) (hB : B ∈ X) (hC : C ∈ X) (hD : D ∈ X)
    (hAB1 : A 1 ≠ B 1) (hCD1 : C 1 = D 1)
    (hclass : ∀ x ∈ X, ∀ y ∈ X,
      dist (F x) (F y) = dist (F A) (F B) → x - y = A - B ∨ x - y = -(A - B))
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist (F x) (F y) ≤ dist (F A) (F B)) :
    dist (F C) (F D) < dist (F A) (F B) := by
  apply lt_of_le_of_ne (hdiam C hC D hD)
  intro heq
  rcases hclass C hC D hD heq with h | h
  · have hcoord := congrFun h 1
    simp only [Pi.sub_apply, hCD1, sub_self] at hcoord
    exact hAB1 (sub_eq_zero.mp hcoord.symm)
  · have hcoord := congrFun h 1
    simp only [Pi.sub_apply, Pi.neg_apply, hCD1, sub_self] at hcoord
    exact hAB1 (sub_eq_zero.mp (neg_eq_zero.mp hcoord.symm))

example :
    let A : Fin 3 → ℚ := ![0, 0, 0]
    let B : Fin 3 → ℚ := ![0, 1, 1]
    let X : Finset (Fin 3 → ℚ) := {A, B, ![0, 0, 1], ![1, 0, 1], ![2, 0, 1]}
    A ∈ X ∧ B ∈ X ∧ A 1 ≠ B 1 ∧ A 2 ≠ B 2 ∧
      (∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
        (x = A ∧ y = B) ∨ (x = B ∧ y = A)) ∧ X.card = 5 := by
  decide

end Erdos132.RationalRankThreeMixed
