module

public import Erdos.Erdos132.RationalRankThree

public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreeCoordinates

open TwoInteriorCircle RationalRankThree

/-- An affine finite coordinate lift whose physical linear range is the intrinsic
difference span has full rational difference span. -/
theorem full_span_of_affine_image (X : Finset Plane) (Y : Finset Q3)
    (B : Q3 →ₗ[ℚ] Plane) (hB : Function.Injective B) (o : Plane)
    (himage : Y.image (fun u => B u + o) = X)
    (hrange : B.range = differenceSpan X) :
    Submodule.span ℚ {u | ∃ a ∈ Y, ∃ b ∈ Y, u = a - b} = ⊤ := by
  classical
  let S : Submodule ℚ Q3 := Submodule.span ℚ {u | ∃ a ∈ Y, ∃ b ∈ Y, u = a - b}
  have hmap : S.map B = differenceSpan X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro v ⟨a, ha, b, hb, rfl⟩
      change B (a - b) ∈ differenceSpan X
      apply Submodule.subset_span
      apply (mem_differences X _).mpr
      refine ⟨B a + o, ?_, B b + o, ?_, ?_⟩
      · rw [← himage]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      · rw [← himage]
        exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      · rw [map_sub]
        abel
    · apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨x, hx, y, hy, rfl⟩ := (mem_differences X v).mp hv
      rw [← himage] at hx hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨a - b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
      rw [map_sub]
      abel
  apply top_unique
  intro u _
  have hBu : B u ∈ S.map B := by
    rw [hmap, ← hrange]
    exact ⟨u, rfl⟩
  obtain ⟨v, hv, hveq⟩ := hBu
  exact hB hveq ▸ hv

/-- Every intrinsic rational rank-three configuration has a finite injective
coordinate lift of identical cardinality and full rational affine span. -/
theorem exists_finite_rational_coordinates (X : Finset Plane)
    (hrank : Module.finrank ℚ (differenceSpan X) = 3) (o : Plane) (ho : o ∈ X) :
    ∃ (B : Q3 →ₗ[ℚ] Plane) (Y : Finset Q3), Function.Injective B ∧
      B.range = differenceSpan X ∧ Y.card = X.card ∧
      Y.image (fun u => B u + o) = X ∧
      Submodule.span ℚ {u | ∃ a ∈ Y, ∃ b ∈ Y, u = a - b} = ⊤ := by
  classical
  obtain ⟨B, hB, hrange, hcoords⟩ := exists_rational_coordinates X hrank o ho
  let f : {x // x ∈ X} → Q3 := fun x => Classical.choose (hcoords x.val x.property)
  have hf : ∀ x : {x // x ∈ X}, B (f x) + o = x.val := by
    intro x
    dsimp only [f]
    rw [Classical.choose_spec (hcoords x.val x.property)]
    abel
  let Y : Finset Q3 := X.attach.image f
  have himage : Y.image (fun u => B u + o) = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      rw [hf p]
      exact p.property
    · intro hx
      refine Finset.mem_image.mpr ⟨f ⟨x, hx⟩, ?_, hf ⟨x, hx⟩⟩
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  have hcard : Y.card = X.card := by
    dsimp only [Y]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y heq
      apply Subtype.ext
      rw [← hf x, ← hf y, heq]
  exact ⟨B, Y, hB, hrange, hcard, himage,
    full_span_of_affine_image X Y B hB o himage hrange⟩

/-- An injective distance-preserving map preserves the genuine unordered-pair
multiplicity, not an ordered-pair or surrogate graph count. -/
theorem multiplicity_image_of_dist_preserving {α β : Type*}
    [MetricSpace α] [MetricSpace β] [DecidableEq β] (X : Finset α) (f : α → β)
    (hf : Function.Injective f) (hdist : ∀ x y, dist (f x) (f y) = dist x y)
    (d : ℝ) : multiplicity (X.image f) d = multiplicity X d := by
  classical
  have hmapdist : ∀ e : Sym2 α, pairDist (e.map f) = pairDist e := by
    intro e
    induction e using Sym2.ind with
    | _ a b => exact hdist a b
  have hfilter : (pairs (X.image f)).filter (fun e => pairDist e = d) =
      ((pairs X).filter (fun e => pairDist e = d)).image (Sym2.map f) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ p q =>
        obtain ⟨hepair, hed⟩ := Finset.mem_filter.mp he
        obtain ⟨hp, hq, hpq⟩ := (mk_mem_pairs (X.image f) p q).mp hepair
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.mem_image.mpr ⟨s(a, b), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨(mk_mem_pairs X a b).mpr ⟨ha, hb, ?_⟩, ?_⟩
        · exact fun heq => hpq (congrArg f heq)
        · exact (hdist a b).symm.trans hed
    · intro he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hppair, hpd⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨?_, (hmapdist p).trans hpd⟩
      induction p using Sym2.ind with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := (mk_mem_pairs X a b).mp hppair
        exact (mk_mem_pairs (X.image f) (f a) (f b)).mpr
          ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
            fun heq => hab (hf heq)⟩
  unfold TwoInteriorCircle.multiplicity
  rw [hfilter, Finset.card_image_of_injective _ (Sym2.map.injective hf)]

/-- Translation preserves the two distinct positive occurring sparse distances,
including the exact unordered multiplicities and vertex count. -/
theorem twoSparseDistances_image_add_iff (X : Finset Plane) (o : Plane) :
    TwoSparseDistances (X.image (fun x => x + o)) ↔ TwoSparseDistances X := by
  classical
  have hcard : (X.image (fun x => x + o)).card = X.card :=
    Finset.card_image_of_injective X (fun _ _ heq => add_right_cancel heq)
  have hmult : ∀ d : ℝ, multiplicity (X.image (fun x => x + o)) d = multiplicity X d :=
    fun d => multiplicity_image_of_dist_preserving X (fun x => x + o)
      (fun _ _ heq => add_right_cancel heq) (fun _ _ => dist_add_right _ _ _) d
  simp only [TwoSparseDistances, hmult, hcard]

end Erdos132.RationalRankThreeCoordinates
