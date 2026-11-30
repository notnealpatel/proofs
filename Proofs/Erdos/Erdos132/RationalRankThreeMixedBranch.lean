module

public import Erdos.Erdos132.RationalRankThreeMixedCounting
public import Erdos.Erdos132.RationalRankThreeNegation
public import Erdos.Erdos132.PlanarDiameter

public section

set_option autoImplicit false

namespace Erdos132.RationalRankThreeMixedBranch

open TwoInteriorCircle RationalRankThree

/-- Two oriented diameter pairs with the same displacement have identical endpoints. -/
theorem diameter_pair_eq_of_sub_eq (X : Finset Plane) (a b x y : Plane)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (heq : x - y = a - b)
    (hdiam : ∀ p ∈ X, ∀ q ∈ X, dist p q ≤ dist a b) : x = a ∧ y = b := by
  have hplus : (a - b) + (x - a) = x - b := by abel
  have hminus : (a - b) - (x - a) = a - y := by rw [← heq]; abel
  have hpar := parallelogram_law_with_norm ℝ (a - b) (x - a)
  rw [hplus, hminus] at hpar
  have hxb : ‖x - b‖ ≤ ‖a - b‖ := hdiam x hx b hb
  have hay : ‖a - y‖ ≤ ‖a - b‖ := hdiam a ha y hy
  have hxb2 := sq_le_sq₀ (norm_nonneg (x - b)) (norm_nonneg (a - b)) |>.mpr hxb
  have hay2 := sq_le_sq₀ (norm_nonneg (a - y)) (norm_nonneg (a - b)) |>.mpr hay
  have hzero : ‖x - a‖ = 0 := by nlinarith [norm_nonneg (x - a)]
  have hxa : x = a := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨hxa, ?_⟩
  rw [hxa] at heq
  exact (sub_right_inj.mp heq)

/-- Full rational affine span forces a displacement outside the union of the two
coordinate planes, without any collision or metric assumptions. -/
theorem exists_transverse_pair (X : Finset Q3)
    (hspan : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤) :
    ∃ a ∈ X, ∃ b ∈ X, a 1 ≠ b 1 ∧ a 2 ≠ b 2 := by
  classical
  by_contra! hn
  have hcoord : ∃ i : Fin 3, (i = 1 ∨ i = 2) ∧ ∀ a ∈ X, ∀ b ∈ X, a i = b i := by
    by_cases h1 : ∀ a ∈ X, ∀ b ∈ X, a 1 = b 1
    · exact ⟨1, Or.inl rfl, h1⟩
    · push Not at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      have hab2 : a 2 = b 2 := hn a ha b hb hab
      refine ⟨2, Or.inr rfl, ?_⟩
      have hbase : ∀ p ∈ X, p 2 = a 2 := by
        intro p hp
        by_contra hpa
        have hpa1 : p 1 = a 1 := by
          by_contra hpa1
          exact hpa (hn p hp a ha hpa1)
        have hpb1 : p 1 ≠ b 1 := by rw [hpa1]; exact hab
        exact hpa ((hn p hp b hb hpb1).trans hab2.symm)
      intro p hp q hq
      exact (hbase p hp).trans (hbase q hq).symm
  obtain ⟨i, hi, hz⟩ := hcoord
  have hle : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} ≤
      LinearMap.ker (LinearMap.proj i : Q3 →ₗ[ℚ] ℚ) := by
    apply Submodule.span_le.mpr
    rintro u ⟨a, ha, b, hb, rfl⟩
    change a i - b i = 0
    exact sub_eq_zero.mpr (hz a ha b hb)
  have he : (Pi.single i 1 : Q3) ∈ LinearMap.ker (LinearMap.proj i : Q3 →ₗ[ℚ] ℚ) :=
    hle (hspan.symm ▸ Submodule.mem_top)
  change (Pi.single i 1 : Q3) i = 0 at he
  simp at he

/-- An actual displacement outside both collision planes has only antipodal
partners at its length. -/
theorem collision_free_of_transverse (F : Q3 →ₗ[ℚ] Plane) (X : Finset Q3)
    (hcoll : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖F (a - b)‖ = ‖F (c - d)‖ → a - b ≠ c - d → a - b ≠ -(c - d) →
      (((a - b) 2 = 0 ∧ (c - d) 2 = 0) ∨ ((a - b) 1 = 0 ∧ (c - d) 1 = 0)))
    (a b : Q3) (ha : a ∈ X) (hb : b ∈ X) (h1 : a 1 ≠ b 1) (h2 : a 2 ≠ b 2) :
    ∀ x ∈ X, ∀ y ∈ X, ‖F (x - y)‖ = ‖F (a - b)‖ →
      x - y = a - b ∨ x - y = -(a - b) := by
  intro x hx y hy heq
  by_contra! hn
  rcases hcoll x hx y hy a ha b hb heq hn.1 hn.2 with h | h
  · exact h2 (sub_eq_zero.mp h.2)
  · exact h1 (sub_eq_zero.mp h.2)

/-- Collision containment in the union of the two coordinate planes implies the
two sparse-distance conclusion for every full-span rational rank-three lift. -/
theorem twoSparseDistances_of_mixed_collision_planes
    (F : Q3 →ₗ[ℚ] Plane) (hF : Function.Injective F) (X : Finset Q3)
    (hcard : 5 ≤ X.card)
    (hspan : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hcoll : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖F (a - b)‖ = ‖F (c - d)‖ → a - b ≠ c - d → a - b ≠ -(c - d) →
      (((a - b) 2 = 0 ∧ (c - d) 2 = 0) ∨ ((a - b) 1 = 0 ∧ (c - d) 1 = 0))) :
    TwoSparseDistances (X.image F) := by
  classical
  by_contra hnot
  have hcardeq : (X.image F).card = X.card := Finset.card_image_of_injective X hF
  have hDpos : 0 < Metric.diam (X.image F : Set Plane) :=
    diam_pos (X.image F) (by omega)
  have hDcount : multiplicity (X.image F) (Metric.diam (X.image F : Set Plane)) ≤ X.card := by
    rw [← hcardeq]
    apply multiplicity_le_card_of_dist_le (X.image F) hDpos
    intro x hx y hy
    exact Metric.dist_le_diam_of_mem (X.image F).finite_toSet.isBounded hx hy
  have htransdiam : ∀ a ∈ X, ∀ b ∈ X, a 1 ≠ b 1 → a 2 ≠ b 2 →
      ∀ x ∈ X, ∀ y ∈ X, ‖F (x - y)‖ ≤ ‖F (a - b)‖ := by
    intro a ha b hb h1 h2
    have hne : a ≠ b := fun heq => h1 (congrFun heq 1)
    have hfree := collision_free_of_transverse F X hcoll a b ha hb h1 h2
    have hcount := RationalRankThreeNegation.multiplicity_lt_card_of_collision_free
      F hF X a b ha hb hne hfree
    exact RationalRankThreeNegation.coordinate_sparse_is_diameter F hF X (by omega)
      hnot hDcount a b ha hb hne hcount.le
  obtain ⟨A, hA, B, hB, hAB1, hAB2⟩ := exists_transverse_pair X hspan
  have hfree := collision_free_of_transverse F X hcoll A B hA hB hAB1 hAB2
  have hdiam : ∀ x ∈ X, ∀ y ∈ X, dist (F x) (F y) ≤ dist (F A) (F B) := by
    intro x hx y hy
    simpa only [dist_eq_norm, ← map_sub] using htransdiam A hA B hB hAB1 hAB2 x hx y hy
  have hclass : ∀ x ∈ X, ∀ y ∈ X, dist (F x) (F y) = dist (F A) (F B) →
      x - y = A - B ∨ x - y = -(A - B) := by
    intro x hx y hy heq
    exact hfree x hx y hy (by simpa only [dist_eq_norm, ← map_sub] using heq)
  have hpair : ∀ x ∈ X, ∀ y ∈ X, x - y = A - B → x = A ∧ y = B := by
    intro x hx y hy heq
    have hphys : F x - F y = F A - F B := by rw [← map_sub, heq, map_sub]
    have hp := diameter_pair_eq_of_sub_eq (X.image F) (F A) (F B) (F x) (F y)
      (Finset.mem_image.mpr ⟨A, hA, rfl⟩) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩) (Finset.mem_image.mpr ⟨y, hy, rfl⟩) hphys ?_
    · exact ⟨hF hp.1, hF hp.2⟩
    · intro p hp q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      exact hdiam u hu v hv
  have hunique : ∀ x ∈ X, ∀ y ∈ X, x 1 ≠ y 1 → x 2 ≠ y 2 →
      (x = A ∧ y = B) ∨ (x = B ∧ y = A) := by
    intro x hx y hy h1 h2
    have hlen : ‖F (x - y)‖ = ‖F (A - B)‖ :=
      le_antisymm (htransdiam A hA B hB hAB1 hAB2 x hx y hy)
        (htransdiam x hx y hy h1 h2 A hA B hB)
    rcases hfree x hx y hy hlen with heq | heq
    · exact Or.inl (hpair x hx y hy heq)
    · have hrev : y - x = A - B := by rw [← neg_sub, heq, neg_neg]
      have hp := hpair y hy x hx hrev
      exact Or.inr ⟨hp.2, hp.1⟩
  exact hnot (RationalRankThreeMixedCounting.twoSparseDistances_of_mixed
    F hF X hcard A B hA hB hAB1 hAB2 hunique hclass hdiam)

/-- The mixed branch in the standard actual nonzero collision interface.
No collision-plane assertion about unrealized vectors is required. -/
theorem twoSparseDistances_of_realized_mixed_collision_planes
    (F : Q3 →ₗ[ℚ] Plane) (hF : Function.Injective F) (X : Finset Q3)
    (hcard : 5 ≤ X.card)
    (hspan : Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤)
    (hcoll : ∀ u v, RealizedCollision F X u v →
      ((u 2 = 0 ∧ v 2 = 0) ∨ (u 1 = 0 ∧ v 1 = 0))) :
    TwoSparseDistances (X.image F) := by
  apply twoSparseDistances_of_mixed_collision_planes F hF X hcard hspan
  intro a ha b hb c hc d hd he hn hp
  have hab : a ≠ b := by
    intro hab
    have hz : F (c - d) = 0 := norm_eq_zero.mp (by simpa [hab] using he.symm)
    have hcd : c - d = 0 := hF (hz.trans F.map_zero.symm)
    apply hn
    rw [hab, sub_self, hcd]
  have hcd : c ≠ d := by
    intro hcd
    have hz : F (a - b) = 0 := norm_eq_zero.mp (by simpa [hcd] using he)
    exact hab (sub_eq_zero.mp (hF (hz.trans F.map_zero.symm)))
  apply hcoll (a - b) (c - d)
  refine ⟨⟨a, ha, b, hb, hab, rfl⟩, ⟨c, hc, d, hd, hcd, rfl⟩, he, hn.symm, ?_⟩
  intro hv
  apply hp
  rw [hv, neg_neg]

/-- The five-point mixed fixture jointly realizes injectivity, full rational
span, and actual collision-plane containment, as well as the conclusion. -/
theorem mixed_branch_fixture : ∃ (F : Q3 →ₗ[ℚ] Plane) (X : Finset Q3),
    Function.Injective F ∧ 5 ≤ X.card ∧
    Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b} = ⊤ ∧
    (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖F (a - b)‖ = ‖F (c - d)‖ → a - b ≠ c - d → a - b ≠ -(c - d) →
      (((a - b) 2 = 0 ∧ (c - d) 2 = 0) ∨ ((a - b) 1 = 0 ∧ (c - d) 1 = 0))) ∧
    Module.finrank ℚ (realizedCollisionSpan F X) ≤ 2 ∧
    TwoSparseDistances (X.image F) := by
  classical
  let F : Q3 →ₗ[ℚ] Plane :=
    { toFun := fun u => WithLp.toLp 2 ![(u 0 : ℝ) + (u 2 : ℝ) * Real.sqrt 2, (u 1 : ℝ)]
      map_add' := by
        intro u v
        ext i
        fin_cases i
        · simp only [Fin.isValue, Pi.add_apply, Rat.cast_add, Fin.zero_eta,
            Matrix.cons_val_zero, PiLp.add_apply]
          ring
        · simp only [Fin.isValue, Pi.add_apply, Rat.cast_add, Fin.mk_one,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.add_apply]
      map_smul' := by
        intro a u
        ext i
        fin_cases i
        · simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
            Fin.zero_eta, Matrix.cons_val_zero, eq_ratCast, Rat.cast_eq_id, id_eq,
            PiLp.smul_apply, smul_add, Rat.smul_def, add_right_inj]
          ring
        · simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
            Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_ratCast,
            Rat.cast_eq_id, id_eq, PiLp.smul_apply, Rat.smul_def] }
  have hF : Function.Injective F := by
    intro u v he
    have he0 := congrArg (fun p : Plane => p 0) he
    have he1 := congrArg (fun p : Plane => p 1) he
    change (u 0 : ℝ) + (u 2 : ℝ) * Real.sqrt 2 =
      (v 0 : ℝ) + (v 2 : ℝ) * Real.sqrt 2 at he0
    change (u 1 : ℝ) = (v 1 : ℝ) at he1
    have h2 : u 2 = v 2 := by
      by_contra hn
      have hi := irrational_sqrt_two.ratCast_mul (sub_ne_zero.mpr hn)
      apply hi.ne_rat (v 0 - u 0)
      push_cast
      linarith
    have h0 : u 0 = v 0 := by
      rw [h2] at he0
      exact_mod_cast (by linarith : (u 0 : ℝ) = (v 0 : ℝ))
    ext i
    fin_cases i
    · exact h0
    · exact_mod_cast he1
    · exact h2
  let A : Q3 := ![0, 0, 0]
  let B : Q3 := ![0, 3, 1]
  let C : Q3 := ![-1, 0, 1]
  let D : Q3 := ![0, 0, 1]
  let E : Q3 := ![1, 0, 1]
  let X : Finset Q3 := {A, B, C, D, E}
  have hcard : 5 ≤ X.card := by decide
  let S := Submodule.span ℚ {u | ∃ a ∈ X, ∃ b ∈ X, u = a - b}
  have hdiff : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ S := by
    intro a ha b hb
    exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have h0 : (![1, 0, 0] : Q3) ∈ S := by
    have he := hdiff E (by simp [X]) D (by simp [X])
    convert he using 1 <;> ext i <;> fin_cases i <;> norm_num [A, B, D, E, Matrix.cons_val_two]
  have h2 : (![0, 0, 1] : Q3) ∈ S := by
    have he := hdiff D (by simp [X]) A (by simp [X])
    convert he using 1 <;> ext i <;> fin_cases i <;> norm_num [A, B, D, E, Matrix.cons_val_two]
  have h1 : (![0, 1, 0] : Q3) ∈ S := by
    have he := S.smul_mem (1 / 3 : ℚ) (hdiff B (by simp [X]) D (by simp [X]))
    convert he using 1 <;> ext i <;> fin_cases i <;> norm_num [A, B, D, E, Matrix.cons_val_two]
  have hspan : S = ⊤ := by
    apply top_unique
    intro u _
    have he : u = u 0 • (![1, 0, 0] : Q3) + u 1 • (![0, 1, 0] : Q3) +
        u 2 • (![0, 0, 1] : Q3) := by
      ext i
      fin_cases i <;> simp [Matrix.cons_val_two]
    rw [he]
    exact S.add_mem (S.add_mem (S.smul_mem (u 0) h0) (S.smul_mem (u 1) h1))
      (S.smul_mem (u 2) h2)
  let P : Q3 → ℚ := fun u => u 0 ^ 2 + 2 * u 2 ^ 2 + u 1 ^ 2
  let Q : Q3 → ℚ := fun u => 2 * u 0 * u 2
  have hnorm : ∀ u, ‖F u‖ ^ 2 = (P u : ℝ) + (Q u : ℝ) * Real.sqrt 2 := by
    intro u
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(u 0 : ℝ) + (u 2 : ℝ) * Real.sqrt 2‖ ^ 2 + ‖(u 1 : ℝ)‖ ^ 2 =
      (P u : ℝ) + (Q u : ℝ) * Real.sqrt 2
    simp only [Real.norm_eq_abs, sq_abs, P, Q]
    push_cast
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hinv : ∀ u v, ‖F u‖ = ‖F v‖ → P u = P v ∧ Q u = Q v := by
    intro u v he
    have hs : (P u : ℝ) + (Q u : ℝ) * Real.sqrt 2 =
        (P v : ℝ) + (Q v : ℝ) * Real.sqrt 2 := by rw [← hnorm, ← hnorm, he]
    have hq : Q u = Q v := by
      by_contra hn
      have hi := irrational_sqrt_two.ratCast_mul (sub_ne_zero.mpr hn)
      apply hi.ne_rat (P v - P u)
      push_cast
      linarith
    refine ⟨?_, hq⟩
    rw [hq] at hs
    exact_mod_cast (by linarith : (P u : ℝ) = (P v : ℝ))
  have hfinite : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      P (a - b) = P (c - d) → Q (a - b) = Q (c - d) →
      a - b ≠ c - d → a - b ≠ -(c - d) →
      (((a - b) 2 = 0 ∧ (c - d) 2 = 0) ∨ ((a - b) 1 = 0 ∧ (c - d) 1 = 0)) := by
    decide +kernel
  have hcoll : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ‖F (a - b)‖ = ‖F (c - d)‖ → a - b ≠ c - d → a - b ≠ -(c - d) →
      (((a - b) 2 = 0 ∧ (c - d) 2 = 0) ∨ ((a - b) 1 = 0 ∧ (c - d) 1 = 0)) := by
    intro a ha b hb c hc d hd he hn hp
    obtain ⟨hP, hQ⟩ := hinv (a - b) (c - d) he
    exact hfinite a ha b hb c hc d hd hP hQ hn hp
  let M : Matrix (Fin 3) (Fin 3) ℚ :=
    fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  have hmat : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      P (a - b) = P (c - d) → Q (a - b) = Q (c - d) →
      collisionMatrix (a - b) (c - d) =
        ((a - b) 0 * (a - b) 1 - (c - d) 0 * (c - d) 1) • M := by
    decide +kernel
  have hle : realizedCollisionSpan F X ≤ Submodule.span ℚ {M} := by
    apply Submodule.span_le.mpr
    rintro N ⟨u, v, hreal, rfl⟩
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, ⟨c, hc, d, hd, hcd, rfl⟩, he, hn, hp⟩ := hreal
    obtain ⟨hP, hQ⟩ := hinv (a - b) (c - d) he
    rw [hmat a ha b hb c hc d hd hP hQ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton M))
  have hrank : Module.finrank ℚ (realizedCollisionSpan F X) ≤ 2 := by
    calc
      Module.finrank ℚ (realizedCollisionSpan F X) ≤
          Module.finrank ℚ (Submodule.span ℚ {M}) := Submodule.finrank_mono hle
      _ ≤ 1 := by simpa using (finrank_span_le_card ({M} : Set (Matrix (Fin 3) (Fin 3) ℚ)))
      _ ≤ 2 := by norm_num
  exact ⟨F, X, hF, hcard, hspan, hcoll, hrank,
    twoSparseDistances_of_mixed_collision_planes F hF X hcard hspan hcoll⟩

end Erdos132.RationalRankThreeMixedBranch
