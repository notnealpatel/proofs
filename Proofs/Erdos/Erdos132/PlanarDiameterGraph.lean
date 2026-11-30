/-
Adapted from CollinYuanjieRen/awards, branch jsp-000202-formalization, PR #449.
Source commit: 1c5823696118c256186050444b85955f4aff7955
Source: submissions/jsp-000202-cyr/Jsp202/DiameterGraph.lean

MIT License

Copyright (c) 2026 The Justin Sun Prize contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Classical

namespace HopfPannwitz

variable {n : ℕ}

/-- The "diameter graph" of a finite point configuration `P : Fin n → ℝ²`: two indices are
adjacent when they are distinct and their points are at distance exactly `D`. -/
def diameterGraph (P : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dist (P i) (P j) = D
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

noncomputable instance (P : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ) :
    DecidableRel (diameterGraph P D).Adj := Classical.decRel _

/-- Handshake corollary: if every vertex of the diameter graph has degree at most `2`,
then it has at most `n` edges. -/
theorem card_edges_le_of_degree_le_two (P : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ)
    (h : ∀ i, (diameterGraph P D).degree i ≤ 2) :
    (diameterGraph P D).edgeFinset.card ≤ n := by
  have key : 2 * (diameterGraph P D).edgeFinset.card ≤ 2 * n := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc ∑ v, (diameterGraph P D).degree v ≤ ∑ _v : Fin n, 2 :=
          Finset.sum_le_sum (fun i _ => h i)
      _ = 2 * n := by simp [mul_comm]
  omega

example (i j : Fin 2) :
    (diameterGraph (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin 2))) 0).Adj i j ↔
      i ≠ j := by
  simp [diameterGraph]

example : Function.Injective (fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 2))) ∧
    (∀ _i _j : Fin 1, dist (0 : EuclideanSpace ℝ (Fin 2)) 0 ≤ (0 : ℝ)) := by
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ => by simp⟩

end HopfPannwitz
