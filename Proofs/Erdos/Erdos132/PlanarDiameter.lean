module

public import Erdos.Erdos132.TwoInteriorCircle
public import Erdos.Erdos132.PlanarDiameterUpper

public section

set_option autoImplicit false

namespace Erdos132.TwoInteriorCircle

/-- Enumerating a planar set injectively does not change its number of unordered
pairs at a given distance: This is the edge count of its diameter graph. -/
theorem multiplicity_image_eq_card_diameterGraph {n : ℕ} (P : Fin n → Plane)
    (hinj : Function.Injective P) (D : ℝ) :
    multiplicity (Finset.univ.image P) D =
      (HopfPannwitz.diameterGraph P D).edgeFinset.card := by
  classical
  have himage : (Finset.univ.image P |> pairs).filter (fun e => pairDist e = D) =
      (HopfPannwitz.diameterGraph P D).edgeFinset.image (Sym2.map P) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · intro he
        obtain ⟨hp, hd⟩ := Finset.mem_filter.mp he
        obtain ⟨ha, hb, hab⟩ := (mk_mem_pairs _ a b).mp hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        refine Finset.mem_image.mpr ⟨s(i, j), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨fun hij => hab (congrArg P hij), hd⟩
      · intro he
        obtain ⟨e, he, heq⟩ := Finset.mem_image.mp he
        induction e using Sym2.ind with
        | _ i j =>
          change s(P i, P j) = s(a, b) at heq
          rw [← heq]
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          refine Finset.mem_filter.mpr ⟨?_, he.2⟩
          exact (mk_mem_pairs _ _ _).mpr
            ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
              Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩,
              fun hij => he.1 (hinj hij)⟩
  unfold multiplicity
  rw [himage, Finset.card_image_of_injective _ (Sym2.map.injective hinj)]

/-- Hopf–Pannwitz: At most `X.card` distinct unordered pairs of a finite planar
set realize a positive upper bound for all its pairwise distances. -/
theorem multiplicity_le_card_of_dist_le (X : Finset Plane) {D : ℝ} (_hD : 0 < D)
    (hbound : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) :
    multiplicity X D ≤ X.card := by
  classical
  let P : Fin X.card → Plane := fun i => (X.equivFin.symm i).val
  have hinj : Function.Injective P :=
    Subtype.val_injective.comp X.equivFin.symm.injective
  have hX : Finset.univ.image P = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (X.equivFin.symm i).property
    · intro hx
      exact Finset.mem_image.mpr
        ⟨X.equivFin ⟨x, hx⟩, Finset.mem_univ _, by simp [P]⟩
  conv_lhs => rw [← hX, multiplicity_image_eq_card_diameterGraph P hinj]
  exact HopfPannwitz.hopf_pannwitz_upper X.card P hinj D
    (fun i j => hbound _ (X.equivFin.symm i).property _ (X.equivFin.symm j).property)

example : ∃ (X : Finset Plane) (D : ℝ), 0 < D ∧ X.card = 2 ∧
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) ∧ multiplicity X D = 1 := by
  classical
  let q : Plane := WithLp.toLp 2 ![1, 0]
  have hq : q ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Plane => p 0) h
    norm_num [q] at h0
  have hn : ‖q‖ = 1 := by
    norm_num [q, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_eq_iff_mul_self_eq]
  have hd : dist (0 : Plane) q = 1 := by simpa [dist_eq_norm] using hn
  refine ⟨{0, q}, 1, by norm_num, by simp [hq.symm], ?_, ?_⟩
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hd, dist_comm q (0 : Plane)]
  · have hp : pairs ({0, q} : Finset Plane) = {s(0, q)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mk_mem_pairs, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨ha, hb, hab⟩
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hq, hq.symm]
    rw [multiplicity, hp]
    simp [Finset.filter_singleton, pairDist_mk, hd]

end Erdos132.TwoInteriorCircle
