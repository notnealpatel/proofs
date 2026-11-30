/-
A finite nested-set selection lemma used by the ranked visibility argument.
At rank `p`, exactly `p` values have already been chosen, while `s p`
contains strictly more than `p` values.
-/
module

public import Combinatorics.A400000GreedyVisibility

public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

/-- A monotone family of finite sets with more than `p` elements at every
rank `p < q` admits distinct representatives, each chosen at its own rank. -/
theorem exists_ranked_selection (s : ℕ → Finset ℕ) (hs : Monotone s) (q : ℕ)
    (hc : ∀ p < q, p < (s p).card) :
    ∃ f : Fin q → ℕ, Function.Injective f ∧ ∀ p, f p ∈ s p.val := by
  classical
  induction q with
  | zero =>
      refine ⟨fun p => Fin.elim0 p, ?_, ?_⟩
      · intro p
        exact Fin.elim0 p
      · intro p
        exact Fin.elim0 p
  | succ q ih =>
      have hc' : ∀ p < q, p < (s p).card := by
        intro p hp
        exact hc p (hp.trans (Nat.lt_succ_self q))
      obtain ⟨f, hf, hfs⟩ := ih hc'
      let used : Finset ℕ := Finset.univ.image f
      have hused : used.card = q := by
        dsimp [used]
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ,
          Fintype.card_fin]
      have hnsub : ¬s q ⊆ used := by
        intro hsub
        have hcards := Finset.card_le_card hsub
        have hlarge := hc q (Nat.lt_succ_self q)
        omega
      obtain ⟨x, hxs, hxused⟩ := Finset.not_subset.mp hnsub
      let g : Fin (q + 1) → ℕ := Fin.lastCases x f
      have hg : Function.Injective g := by
        intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · intro j
          refine Fin.lastCases ?_ (fun b => ?_) j
          · intro _
            rfl
          · intro heq
            exfalso
            apply hxused
            apply Finset.mem_image.mpr
            exact ⟨b, Finset.mem_univ b, by simpa [g] using heq.symm⟩
        · intro j
          refine Fin.lastCases ?_ (fun b => ?_) j
          · intro heq
            exfalso
            apply hxused
            apply Finset.mem_image.mpr
            exact ⟨a, Finset.mem_univ a, by simpa [g] using heq⟩
          · intro heq
            exact congrArg Fin.castSucc (hf (by simpa [g] using heq))
      refine ⟨g, hg, ?_⟩
      intro p
      refine Fin.lastCases ?_ (fun i => ?_) p
      · simpa [g] using hxs
      · have hi := hfs i
        apply hs (Nat.le_refl i.val)
        simpa [g] using hi

end Candidates.A400000GreedyVisibility
