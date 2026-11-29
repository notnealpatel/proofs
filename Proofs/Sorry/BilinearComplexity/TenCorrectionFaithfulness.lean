import Mathlib

/-!
# Issue 40: ten-correction faithfulness (open)

This is a scaffold for issue 40, not a second rank-lower-bound target for issue 38.
The issue body and its sole timeline event (a label) give no proof or refutation.
The historical endpoints in commits 2b400a20547f, e40ea0080b11, and 976882dadd17
are respectively an unrestricted 17-term structural dichotomy, hyperplane
infrastructure, and fitting/image lemmas. None asserts this transfer. In particular,
a countermodel to a fitting-ideal implication or to boundary-only faithfulness
is not a counterexample to the theorem at the end of this file.

Convention: K consists of the five output-separated corrections, J of the five
input-separated corrections, and I of the seven middle terms. Q is the common
kernel of the J second factors, W is spanned by the K outputs, and C = W⊥.
All pairings below are tr(c * D), NOT the entrywise dot product.

`Separated17` retains the entire matrix identity, including its blind block.
`boundary`, `right_corrections`, `left_corrections`, and `mixed_corrections`
derive the boundary, five right equations, five left equations, and all 25
mixed equations. The coordinate chart is used only to display those equations;
it is NOT a hypothesis of the open endpoint. No compression is substituted for
literal multiplication in the endpoint. `TenCorrectionFaithfulness k` names
the open proposition; this file does not assert it and contains no admission.

The partition is encoded explicitly below. This does not assert that an
arbitrary length-17 decomposition admits this separation: that upstream
normalization is outside this file, just as it is a premise of issue 40.
-/

set_option autoImplicit false

namespace BilinearComplexity.CorrectionFaithfulness

open scoped Matrix
open Module

abbrev Mat (k : Type*) := Matrix (Fin 3) (Fin 3) k

variable {k : Type*} [Field k]

/-- Trace pairing with a fixed matrix on the left. -/
def tracePair (c : Mat k) : Mat k →ₗ[k] k where
  toFun D := Matrix.trace (c * D)
  map_add' A B := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' a A := by simp [Matrix.trace_smul]

/-- Trace annihilator; valid in characteristics 2 and 3 as well. -/
def perp (T : Submodule k (Mat k)) : Submodule k (Mat k) where
  carrier := {D | ∀ c ∈ T, tracePair c D = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB c hc
    simp [map_add, hA c hc, hB c hc]
  smul_mem' := by
    intro a A hA c hc
    simp [map_smul, hA c hc]

/-- The trace pairing identifies matrices with their full linear dual.
This proves nondegeneracy without dividing by the matrix size. -/
def traceDual : Mat k →ₗ[k] (Mat k →ₗ[k] k) where
  toFun := tracePair
  map_add' A B := by ext X; simp [tracePair, Matrix.add_mul, Matrix.trace_add]
  map_smul' a A := by ext X; simp [tracePair, Matrix.trace_smul]

lemma traceDual_injective : Function.Injective (traceDual (k := k)) := by
  intro A B h
  ext i j
  have hij := LinearMap.congr_fun h (Matrix.single j i 1)
  simpa [traceDual, tracePair, Matrix.trace_mul_single] using hij

lemma traceDual_surjective : Function.Surjective (traceDual (k := k)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
  exact traceDual_injective

/-- In particular W = (W⊥)⊥ over every field, so the endpoint's W really is
C⊥ and is not an arbitrarily chosen blind subspace. -/
theorem perp_perp (T : Submodule k (Mat k)) : perp (perp T) = T := by
  apply le_antisymm
  · intro X hX
    by_contra hnot
    obtain ⟨phi, hphi, hzero⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    obtain ⟨c, hc⟩ := traceDual_surjective phi
    have hcin : c ∈ perp T := by
      intro t ht
      change Matrix.trace (t * c) = 0
      rw [Matrix.trace_mul_comm]
      change traceDual c t = 0
      rw [hc]
      have hmem : phi t ∈ T.map phi := ⟨t, ht, rfl⟩
      simpa [hzero] using hmem
    have hcx := hX c hcin
    apply hphi
    change traceDual c X = 0 at hcx
    rwa [hc] at hcx
  · intro t ht c hc
    change Matrix.trace (c * t) = 0
    rw [Matrix.trace_mul_comm]
    exact hc t ht

/-- Basis extension supplies coordinate functionals on any independent
family. This is used for the charts, not for the unproved faithfulness. -/
lemma exists_coordinates {V : Type*} [AddCommGroup V] [Module k V]
    {n : ℕ} {v : Fin n → V} (hv : LinearIndependent k v) :
    ∃ f : Fin n → V →ₗ[k] k, ∀ i j, f i (v j) = if i = j then 1 else 0 := by
  classical
  let b := Basis.span hv
  have hext (i : Fin n) := LinearMap.exists_extend (b.coord i)
  choose f hf using hext
  refine ⟨f, fun i j => ?_⟩
  have h := LinearMap.congr_fun (hf i) (b j)
  simpa [b, Basis.span_apply, Finsupp.single_apply, eq_comm] using h

/-- The generic pencil over k[t], rather than the ranks at k-rational points.
A nonzero 2-by-2 polynomial minor is exactly the normal-rank-at-least-two
condition. In particular this definition does not lose small finite fields. -/
def NormalRankAtLeastTwo {L : Submodule k (Mat k)} (ell : Basis (Fin 2) k L) : Prop :=
  let P : Matrix (Fin 3) (Fin 3) (Polynomial k) := fun i j =>
    Polynomial.C ((ell 0).1 i j) + Polynomial.X * Polynomial.C ((ell 1).1 i j)
  ∃ r s : Fin 2 ↪ Fin 3, (P.submatrix r s).det ≠ 0

/-- One family of actual rank-one bilinear summands, without projectivizing,
merging, or discarding any displayed term. -/
structure Terms (S : Submodule k (Mat k)) (n : ℕ) where
  first : Fin n → S →ₗ[k] k
  second : Fin n → Mat k →ₗ[k] k
  output : Fin n → Mat k

/-- Evaluation as an actual matrix, not as a quotient class. -/
noncomputable def Terms.eval {S : Submodule k (Mat k)} {n : ℕ}
    (T : Terms S n) (A : S) (B : Mat k) : Mat k :=
  ∑ i, (T.first i A * T.second i B) • T.output i

/-- Full K5/I7/J5 data. The identities defining Q and W record the exact
separation, not merely containments. The dimensions of Q and C are the
four-dimensional boundary hypotheses in the issue. -/
structure Separated17 (S : Submodule k (Mat k)) where
  K : Terms S 5
  I : Terms S 7
  J : Terms S 5
  Q : Submodule k (Mat k)
  W : Submodule k (Mat k)
  q_exact : ∀ B, B ∈ Q ↔ ∀ j, J.second j B = 0
  w_exact : W = Submodule.span k (Set.range K.output)
  middle_separating : LinearIndependent k I.first
  input_separating : LinearIndependent k J.second
  output_separating : LinearIndependent k K.output
  q_dim : Module.finrank k Q = 4
  c_dim : Module.finrank k (perp W) = 4
  decomposition : ∀ (A : S) (B : Mat k),
    A.1 * B = K.eval A B + I.eval A B + J.eval A B

namespace Separated17

variable {S : Submodule k (Mat k)} (D : Separated17 S)

abbrev C : Submodule k (Mat k) := perp D.W

lemma k_mem (r : Fin 5) : D.K.output r ∈ D.W := by
  rw [D.w_exact]
  exact Submodule.subset_span ⟨r, rfl⟩

lemma j_vanish (q : D.Q) (j : Fin 5) : D.J.second j q.1 = 0 :=
  (D.q_exact q.1).mp q.2 j

lemma c_k_vanish (c : D.C) (r : Fin 5) : tracePair c.1 (D.K.output r) = 0 := by
  have h := c.2 (D.K.output r) (D.k_mem r)
  change Matrix.trace (D.K.output r * c.1) = 0 at h
  change Matrix.trace (c.1 * D.K.output r) = 0
  rw [Matrix.trace_mul_comm]
  exact h

lemma j_eval_on_Q (A : S) (q : D.Q) : D.J.eval A q.1 = 0 := by
  classical
  simp [Terms.eval, D.j_vanish q]

lemma trace_eval_K (A : S) (B : Mat k) (c : D.C) :
    tracePair c.1 (D.K.eval A B) = 0 := by
  classical
  simp [Terms.eval, map_sum, map_smul, D.c_k_vanish c]

/-- The actual matrix-valued right residual. This is stronger than its image
modulo W and keeps all five correction terms. -/
theorem right_residual (A : S) (q : D.Q) :
    A.1 * q.1 - D.I.eval A q.1 = D.K.eval A q.1 := by
  rw [D.decomposition, D.j_eval_on_Q]
  abel

/-- The seven-term boundary identity on S × Q × C. -/
theorem boundary (A : S) (q : D.Q) (c : D.C) :
    tracePair c.1 (A.1 * q.1) =
      ∑ i : Fin 7, (D.I.first i A * D.I.second i q.1) *
        tracePair c.1 (D.I.output i) := by
  classical
  rw [D.decomposition, map_add, map_add, D.trace_eval_K,
    D.j_eval_on_Q, map_zero, zero_add, add_zero]
  simp [Terms.eval, map_sum, map_smul]

/-- A coordinate chart displaying the ten equations. b lifts the five J
coordinates of M/Q; lambda extends the coordinate functionals on W in its K
basis. Existence is ordinary finite-dimensional basis extension, not the open
transfer. The endpoint below does not require choosing such a chart. -/
structure Chart where
  b : Fin 5 → Mat k
  lambda : Fin 5 → Mat k →ₗ[k] k
  input_dual : ∀ i j, D.J.second i (b j) = if i = j then 1 else 0
  output_dual : ∀ i j, lambda i (D.K.output j) = if i = j then 1 else 0

variable (chart : D.Chart)

/-- The separation hypotheses actually supply the chart; it is not an extra
existence assumption smuggling in the desired transfer. -/
theorem chart_nonempty : Nonempty D.Chart := by
  classical
  obtain ⟨mu, hmu⟩ := exists_coordinates D.input_separating
  obtain ⟨lambda, hlambda⟩ := exists_coordinates D.output_separating
  refine ⟨⟨fun j => (Module.evalEquiv k (Mat k)).symm (mu j), lambda, ?_, hlambda⟩⟩
  intro i j
  have h := congrArg (fun f : Module.Dual k (Module.Dual k (Mat k)) =>
    f (D.J.second i)) ((Module.evalEquiv k (Mat k)).apply_symm_apply (mu j))
  change D.J.second i ((Module.evalEquiv k (Mat k)).symm (mu j)) =
    mu j (D.J.second i) at h
  rw [h, hmu]
  simp only [eq_comm]

/-- Splitting the input uses the actual J functionals and actual matrices b,
not representatives of an induced action. -/
lemma Chart.input_remainder_mem (B : Mat k) :
    B - ∑ j, (D.J.second j B) • chart.b j ∈ D.Q := by
  classical
  apply (D.q_exact _).mpr
  intro i
  simp [map_sub, map_sum, map_smul, chart.input_dual]

lemma Chart.recover_W {X : Mat k} (hX : X ∈ D.W) :
    (∑ r, chart.lambda r X • D.K.output r) = X := by
  classical
  rw [D.w_exact] at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simp [chart.output_dual, eq_comm]
  | zero => simp
  | add x y _ _ hx hy =>
    simp [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, smul_eq_mul]
    simpa only [Finset.smul_sum, smul_smul] using congrArg (fun y : Mat k => a • y) hx

/-- The trace tests on C together with lambda separate actual matrices.
This is the landing/representative bridge needed for a faithful block split. -/
lemma Chart.detect_zero (X : Mat k)
    (hC : ∀ c : D.C, tracePair c.1 X = 0)
    (hW : ∀ r, chart.lambda r X = 0) : X = 0 := by
  have hX : X ∈ perp (perp D.W) := fun c hc => hC ⟨c, hc⟩
  rw [perp_perp] at hX
  have h := Chart.recover_W D chart hX
  simpa [hW] using h.symm

/-- The four blocks are an exact test for equality of matrix-valued linear
maps. In particular the boundary, five right equations, five left equations,
AND 25 mixed equations suffice to reconstruct the full decomposition.
No decomposition assumption is used in this generic reconstruction lemma. -/
theorem Chart.eq_iff_blocks (f g : Mat k →ₗ[k] Mat k) :
    f = g ↔
      (∀ (q : D.Q) (c : D.C), tracePair c.1 (f q.1) = tracePair c.1 (g q.1)) ∧
      (∀ (q : D.Q) r, chart.lambda r (f q.1) = chart.lambda r (g q.1)) ∧
      (∀ j (c : D.C), tracePair c.1 (f (chart.b j)) = tracePair c.1 (g (chart.b j))) ∧
      (∀ j r, chart.lambda r (f (chart.b j)) = chart.lambda r (g (chart.b j))) := by
  classical
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨hQC, hQW, hBC, hBW⟩
    have hq (q : D.Q) : f q.1 = g q.1 := by
      apply sub_eq_zero.mp
      apply chart.detect_zero
      · intro c
        simpa only [map_sub, sub_eq_zero] using hQC q c
      · intro r
        simpa only [map_sub, sub_eq_zero] using hQW q r
    have hb (j : Fin 5) : f (chart.b j) = g (chart.b j) := by
      apply sub_eq_zero.mp
      apply chart.detect_zero
      · intro c
        simpa only [map_sub, sub_eq_zero] using hBC j c
      · intro r
        simpa only [map_sub, sub_eq_zero] using hBW j r
    ext B i j
    let q : D.Q := ⟨B - ∑ j, (D.J.second j B) • chart.b j,
      Chart.input_remainder_mem D chart B⟩
    have hB : B = q.1 + ∑ j, (D.J.second j B) • chart.b j := by dsimp [q]; abel
    have heq : f B = g B := by
      rw [hB, map_add, map_add, hq]
      simp only [map_sum, map_smul, hb]
    exact congrFun (congrFun heq i) j

/-- Five right correction equations, indexed by the K output coordinates.
There are no hidden projections in the original residual identity above. -/
theorem right_corrections (A : S) (q : D.Q) (r : Fin 5) :
    chart.lambda r (A.1 * q.1) -
        ∑ i : Fin 7, (D.I.first i A * D.I.second i q.1) *
          chart.lambda r (D.I.output i) =
      D.K.first r A * D.K.second r q.1 := by
  classical
  have h := congrArg (chart.lambda r) (D.right_residual A q)
  simpa [Terms.eval, map_sub, map_sum, map_smul, chart.output_dual] using h

/-- Five left correction equations on S × C, indexed by the J input
coordinates. The same I family and outputs are used in both sets of five. -/
theorem left_corrections (A : S) (c : D.C) (j : Fin 5) :
    tracePair c.1 (A.1 * chart.b j) -
        ∑ i : Fin 7, (D.I.first i A * D.I.second i (chart.b j)) *
          tracePair c.1 (D.I.output i) =
      D.J.first j A * tracePair c.1 (D.J.output j) := by
  classical
  have h := congrArg (tracePair c.1) (D.decomposition A (chart.b j))
  simp [Terms.eval, map_add, map_sum, map_smul, D.c_k_vanish c,
    chart.input_dual] at h
  linear_combination h

/-- The 25 blind mixed equations. Omitting them would replace the full
problem by two compatible-looking slabs, which is not issue 40. -/
theorem mixed_corrections (A : S) (r j : Fin 5) :
    chart.lambda r (A.1 * chart.b j) -
        ∑ i : Fin 7, (D.I.first i A * D.I.second i (chart.b j)) *
          chart.lambda r (D.I.output i) =
      D.K.first r A * D.K.second r (chart.b j) +
        D.J.first j A * chart.lambda r (D.J.output j) := by
  classical
  have h := congrArg (chart.lambda r) (D.decomposition A (chart.b j))
  simp [Terms.eval, map_add, map_sum, map_smul, chart.output_dual,
    chart.input_dual] at h
  linear_combination h

end Separated17

/-- Literal right invariance, in the orientation Qx ⊆ Q and Wx ⊆ W. -/
def Stabilizes (Q W : Submodule k (Mat k)) (x : Mat k) : Prop :=
  (∀ q ∈ Q, q * x ∈ Q) ∧ (∀ w ∈ W, w * x ∈ W)

/-- The killed subspace in issue 40: the second condition tests ALL matrices,
not just W. It is not the kernel of a compressed action on M/W alone. -/
def killed (Q W : Submodule k (Mat k)) : Submodule k (Mat k) where
  carrier := {x | (∀ q ∈ Q, q * x = 0) ∧ (∀ B : Mat k, B * x ∈ W)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hxQ, hxW⟩ ⟨hyQ, hyW⟩
    exact ⟨fun q hq => by simp [Matrix.mul_add, hxQ q hq, hyQ q hq],
      fun B => by simpa [Matrix.mul_add] using W.add_mem (hxW B) (hyW B)⟩
  smul_mem' := by
    rintro a x ⟨hxQ, hxW⟩
    exact ⟨fun q hq => by simp [hxQ q hq],
      fun B => by simpa [Matrix.mul_smul] using W.smul_mem a (hxW B)⟩

lemma killed_stabilizes (Q W : Submodule k (Mat k)) {x : Mat k}
    (hx : x ∈ killed Q W) : Stabilizes Q W x :=
  ⟨fun q hq => by rw [hx.1 q hq]; exact Q.zero_mem,
    fun w _ => hx.2 w⟩

/-- Two matrices have the same effective action exactly when their difference
is killed: equality on Q as actual matrices AND equality of Bx modulo W for
EVERY B. This criterion does not assert either landing condition. -/
theorem effective_eq_iff (Q W : Submodule k (Mat k)) (x y : Mat k) :
    x - y ∈ killed Q W ↔
      (∀ q ∈ Q, q * x = q * y) ∧
        (∀ B : Mat k, W.mkQ (B * x) = W.mkQ (B * y)) := by
  change ((∀ q ∈ Q, q * (x - y) = 0) ∧ (∀ B, B * (x - y) ∈ W)) ↔ _
  simp only [Matrix.mul_sub, sub_eq_zero]
  constructor
  · rintro ⟨hQ, hW⟩
    refine ⟨hQ, fun B => ?_⟩
    have h : W.mkQ (B * x - B * y) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (hW B)
    simpa only [map_sub, sub_eq_zero] using h
  · rintro ⟨hQ, hW⟩
    refine ⟨hQ, fun B => ?_⟩
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (B * x - B * y) = 0
    simpa only [map_sub, sub_eq_zero] using hW B

/-- OPEN ISSUE 40, with no transfer or faithfulness premise.

Quantifier order: every field, every normal-rank-at-least-two two-plane (given
by an arbitrary basis), every full separated 17-term decomposition on its
trace annihilator, THEN a three-dimensional literal invariant subspace.
The conclusion is not an assumed intertwiner transfer or a quotient action.
`Disjoint` means precisely F ∩ killed(Q,W) = 0.

The missing proof must use compatibility of the correction families (including
the mixed block) to produce the three-plane. Boundary identities alone are not
known to imply this, and no boundary-only example refutes this statement.
-/
def TenCorrectionFaithfulness (k : Type*) [Field k] : Prop :=
  ∀ (L : Submodule k (Mat k)) (ell : Basis (Fin 2) k L),
    NormalRankAtLeastTwo ell → ∀ (D : Separated17 (perp L)),
    ∃ F : Submodule k (Mat k), Module.finrank k F = 3 ∧
      (∀ x ∈ F, ∀ q ∈ D.Q, q * x ∈ D.Q) ∧
      (∀ x ∈ F, ∀ w ∈ D.W, w * x ∈ D.W) ∧
      Disjoint F (killed D.Q D.W)

end BilinearComplexity.CorrectionFaithfulness
