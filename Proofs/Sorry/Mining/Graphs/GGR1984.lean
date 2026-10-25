import «Proofs».Sorry.Mining.Graphs.MonomialGraphs

/-!
# GGR 1984: point-ideal rank conjectures, affine-chart specialization

Primary: Geramita–Gregory–Roberts, *Monomial ideals and points in projective
space*, Rend. Sem. Mat. Torino 42(2) (1984), pp. 1–5.

The four admitted declarations at the end are affine-chart SPECIALIZATIONS of
two historical generic conjectures and two already-resolved threshold assertions.
They are partial artifacts, NOT full-source formalizations: all four original
source claims remain blocked in manifest.json, with no proved full-source equivalence.
No claim about
present-day openness is made. Generic declarations use arbitrary infinite fields,
of arbitrary characteristic; threshold declarations need only a field. Configurations lie in the dense chart
`X₀ ≠ 0`, represented by `(1,a)`. See Round3Lean.md for coverage limitations.
All algebraic objects below are actual homogeneous polynomials, kernels,
variable multiplications and quotients, not freely chosen rank models.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace GGR1984

variable (K : Type*) [Field K]

/-- Actual homogeneous degree-t forms in m variables. -/
abbrev Forms (m t : ℕ) := MvPolynomial.homogeneousSubmodule (Fin m) K t

-- Named instances keep nested submodule/quotient inference from unfolding
-- the homogeneous-submodule predicate while inferring its scalar ring.
instance formsAddCommGroup (m t : ℕ) : AddCommGroup (Forms K m t) := inferInstance
instance formsModule (m t : ℕ) : Module K (Forms K m t) := inferInstance

instance formsFinite (m t : ℕ) : FiniteDimensional K (Forms K m t) :=
  Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin m) K t)

/-- Convert a reused graph vertex into the ordinary polynomial exponent vector. -/
def vertexExponent {m t : ℕ} (v : MonomialGraphs.Vertex m t) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (v.val i).val)

theorem vertexExponent_degree {m t : ℕ} (v : MonomialGraphs.Vertex m t) :
    (vertexExponent v).degree = t := by
  rw [Finsupp.degree_eq_sum]
  exact v.property

/-- The degree and variable count agree with MonomialGraphs, rather than a
surrogate coefficient space having only the same dimension. -/
def vertexForm {m t : ℕ} (v : MonomialGraphs.Vertex m t) : Forms K m t :=
  ⟨MvPolynomial.monomial (vertexExponent v) 1,
    MvPolynomial.isHomogeneous_monomial 1 (vertexExponent_degree v)⟩

/-- Multiplication by the named variable, with its actual degree change. -/
def mulVar (m t : ℕ) (i : Fin m) : Forms K m t →ₗ[K] Forms K m (t+1) where
  toFun f := ⟨MvPolynomial.X i * f.val, by
    simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X K i).mul f.property⟩
  map_add' f g := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' c f := by apply Subtype.ext; exact mul_smul_comm _ _ _

@[simp] theorem mulVar_val {m t : ℕ} (i : Fin m) (f : Forms K m t) :
    (mulVar K m t i f).val = MvPolynomial.X i * f.val := rfl

theorem mulVar_comm {m t : ℕ} (i j : Fin m) (f : Forms K m t) :
    mulVar K m (t+1) i (mulVar K m t j f) =
      mulVar K m (t+1) j (mulVar K m t i f) := by
  apply Subtype.ext
  simp only [mulVar_val]
  ring

/-- Homogeneous relations, with genuine variable-multiplication closure.
Point relations and intersections with an ordinary ideal are constructed below. -/
structure GradedRelations (m : ℕ) where
  piece : (t : ℕ) → Submodule K (Forms K m t)
  mul_mem : ∀ (t : ℕ) (i : Fin m) (f : Forms K m t),
    f ∈ piece t → mulVar K m t i f ∈ piece (t+1)

variable {K}

/-- The degree-t part of an actual polynomial ideal. Homogeneity is imposed
in the Artinian satisfaction predicate, not silently assumed here. -/
def idealRelations {m : ℕ} (J : Ideal (MvPolynomial (Fin m) K)) : GradedRelations K m where
  piece t := (J.restrictScalars K).comap (Forms K m t).subtype
  mul_mem _t i _f hf := J.mul_mem_left (MvPolynomial.X i) hf

/-- Labeled affine configurations, mapping to projective points `(1,a)`. -/
abbrev Configuration (n s : ℕ) := Fin s → Fin n → K

def chartPoint {n s : ℕ} (a : Configuration (K := K) n s) (j : Fin s) : Fin (n+1) → K :=
  Fin.cases 1 (a j)

/-- Actual degree-t simultaneous evaluation. -/
def evaluation {n s : ℕ} (a : Configuration (K := K) n s) (t : ℕ) :
    Forms K (n+1) t →ₗ[K] (Fin s → K) :=
  LinearMap.pi fun j => (MvPolynomial.aeval (chartPoint a j)).toLinearMap.comp
    (Forms K (n+1) t).subtype

/-- Exactly the homogeneous forms vanishing on the chart configuration. -/
def pointRelations {n s : ℕ} (a : Configuration (K := K) n s) : GradedRelations K (n+1) where
  piece t := (evaluation a t).ker
  mul_mem t i f hf := by
    change evaluation a (t+1) (mulVar K (n+1) t i f) = 0
    ext j
    have h : MvPolynomial.aeval (chartPoint a j) f.val = 0 := congrFun hf j
    change MvPolynomial.aeval (chartPoint a j) (MvPolynomial.X i * f.val) = 0
    rw [map_mul, h, mul_zero]

@[simp] theorem evaluation_apply {n s t : ℕ} (a : Configuration (K := K) n s)
    (f : Forms K (n+1) t) (j : Fin s) :
    evaluation a t f j = MvPolynomial.aeval (chartPoint a j) f.val := rfl

/-- X₀ is regular on the graded point quotient in this affine chart. -/
theorem point_mul_x0_mem_iff {n s t : ℕ} (a : Configuration (K := K) n s)
    (f : Forms K (n+1) t) :
    mulVar K (n+1) t 0 f ∈ (pointRelations a).piece (t+1) ↔
      f ∈ (pointRelations a).piece t := by
  constructor
  · intro hf
    change evaluation a t f = 0
    ext j
    have h := congrFun hf j
    change MvPolynomial.aeval (chartPoint a j) (MvPolynomial.X 0 * f.val) = 0 at h
    simpa [map_mul, chartPoint] using h
  · exact (pointRelations a).mul_mem t 0 f

/-- Source generic s-position: distinctness and the Hilbert function in ALL degrees.
This does not assume either conjectural rank. -/
def GenericPosition {n s : ℕ} (a : Configuration (K := K) n s) : Prop :=
  Function.Injective a ∧ ∀ t : ℕ,
    Module.finrank K (Forms K (n+1) t ⧸ (pointRelations a).piece t) =
      min (Nat.choose (t+n) n) s

variable (K)

/-- The least cutoff, not merely an index satisfying the upper bound. -/
def Cutoff (n s d : ℕ) : Prop :=
  s ≤ Nat.choose (d+n) n ∧ ∀ t : ℕ, t < d → Nat.choose (t+n) n < s

theorem strict_cutoff_two_le {n s d : ℕ} (hs : n < s)
    (hstrict : s < Nat.choose (d+n) n) : 2 ≤ d := by
  by_contra h
  have hsmall : d = 0 ∨ d = 1 := by omega
  rcases hsmall with rfl | rfl
  · simp only [Nat.zero_add, Nat.choose_self] at hstrict
    omega
  · have heq : Nat.choose (1+n) n = n+1 := by
      rw [Nat.add_comm, Nat.choose_succ_self_right]
    rw [heq] at hstrict
    omega

variable {K}

/-- Multiplication on the actual ideal pieces. -/
def idealMul {m : ℕ} (I : GradedRelations K m) (t : ℕ) (i : Fin m) :
    I.piece t →ₗ[K] I.piece (t+1) where
  toFun f := ⟨mulVar K m t i f.val, I.mul_mem t i f.val f.property⟩
  map_add' f g := by apply Subtype.ext; exact (mulVar K m t i).map_add _ _
  map_smul' c f := by apply Subtype.ext; exact (mulVar K m t i).map_smul _ _

/-- R₁I_t, inside I_{t+1}, spanned by actual variable products. -/
def shadow {m : ℕ} (I : GradedRelations K m) (t : ℕ) : Submodule K (I.piece (t+1)) :=
  ⨆ i : Fin m, LinearMap.range (idealMul I t i)

/-- Degree-d ideal dimension plus the new-generator quotient dimension in d+1.
When all lower ideal pieces vanish this counts minimal generators in these two
degrees. For the source point Hilbert function they are all generator degrees
(GGR p2, GOII); this identification is not asserted for arbitrary relations. -/
def generatorCount {m : ℕ} (I : GradedRelations K m) (d : ℕ) : ℕ :=
  Module.finrank K (I.piece d) + Module.finrank K (↥(I.piece (d+1)) ⧸ shadow I d)

/-- Source IGC rank equation, for actual ideal multiplication. -/
def IdealMaxRank {m : ℕ} (I : GradedRelations K m) (d : ℕ) : Prop :=
  Module.finrank K (shadow I d) =
    min (m * Module.finrank K (I.piece d)) (Module.finrank K (I.piece (d+1)))

/-- Rank-nullity for the genuine generator quotient: no subtraction of
unrelated ambient dimensions is used. -/
theorem generatorCount_eq {m : ℕ} (I : GradedRelations K m) (d : ℕ) :
    generatorCount I d = Module.finrank K (I.piece d) +
      (Module.finrank K (I.piece (d+1)) - Module.finrank K (shadow I d)) := by
  have h := (shadow I d).finrank_quotient_add_finrank
  unfold generatorCount
  omega

/-- Source (1.1) really follows from the actual maximal-rank shadow. -/
theorem idealMaxRank_generator_formula {n : ℕ} (I : GradedRelations K (n+1))
    (d : ℕ) (h : IdealMaxRank I d) :
    generatorCount I d =
      max (Module.finrank K (I.piece (d+1)) - n * Module.finrank K (I.piece d))
        (Module.finrank K (I.piece d)) := by
  have hq := (shadow I d).finrank_quotient_add_finrank
  unfold IdealMaxRank at h
  rw [h, Nat.add_mul, Nat.one_mul] at hq
  unfold generatorCount
  omega

/-- Degree-t relations in A/X_x A. In degree zero there is no predecessor. -/
def reductionRelations {m : ℕ} (I : GradedRelations K m) (x : Fin m) :
    (t : ℕ) → Submodule K (Forms K m t)
  | 0 => I.piece 0
  | t+1 => I.piece (t+1) ⊔ LinearMap.range (mulVar K m t x)

theorem reduction_mul_mem {m : ℕ} (I : GradedRelations K m) (x i : Fin m)
    (t : ℕ) (f : Forms K m t) (hf : f ∈ reductionRelations I x t) :
    mulVar K m t i f ∈ reductionRelations I x (t+1) := by
  cases t with
  | zero => exact Submodule.mem_sup_left (I.mul_mem 0 i f hf)
  | succ t =>
    rcases Submodule.mem_sup.mp hf with ⟨g, hg, h, hh, rfl⟩
    rw [map_add]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (I.mul_mem (t+1) i g hg)
    · rcases hh with ⟨q, rfl⟩
      apply Submodule.mem_sup_right
      exact ⟨mulVar K m t i q, mulVar_comm K x i q⟩

/-- Actual Artinian reduction piece R_t/(I_t+X_x R_{t-1}). -/
abbrev Reduction {m : ℕ} (I : GradedRelations K m) (x : Fin m) (t : ℕ) :=
  Forms K m t ⧸ reductionRelations I x t

def reductionMul {m : ℕ} (I : GradedRelations K m) (x i : Fin m) (t : ℕ) :
    Reduction I x t →ₗ[K] Reduction I x (t+1) :=
  (reductionRelations I x t).mapQ (reductionRelations I x (t+1))
    (mulVar K m t i) (fun f hf => reduction_mul_mem I x i t f hf)

@[simp] theorem reductionMul_mk {m : ℕ} (I : GradedRelations K m) (x i : Fin m)
    (t : ℕ) (f : Forms K m t) :
    reductionMul I x i t ((reductionRelations I x t).mkQ f) =
      (reductionRelations I x (t+1)).mkQ (mulVar K m t i f) := rfl

/-- The actual degree-t socle: classes killed by ALL variable products. -/
def reductionSocle {m : ℕ} (I : GradedRelations K m) (x : Fin m) (t : ℕ) :
    Submodule K (Reduction I x t) :=
  ⨅ i : Fin m, (reductionMul I x i t).ker

theorem mem_reductionSocle_iff {m : ℕ} (I : GradedRelations K m) (x : Fin m)
    (t : ℕ) (b : Reduction I x t) :
    b ∈ reductionSocle I x t ↔ ∀ i : Fin m, reductionMul I x i t b = 0 := by
  simp [reductionSocle]

/-- For the point Hilbert function the socle is supported only in d-1,d.
The top piece is all socle. This counts those actual subquotient spaces. -/
def pointType {n s : ℕ} (a : Configuration (K := K) n s) (d : ℕ) : ℕ :=
  Module.finrank K (Reduction (pointRelations a) (0 : Fin (n+1)) d) +
  Module.finrank K (reductionSocle (pointRelations a) (0 : Fin (n+1)) (d-1))

/-- Maximal-rank formulation of CMT, with the real socle kernel. -/
def TypeMaxRank {n s : ℕ} (a : Configuration (K := K) n s) (d : ℕ) : Prop :=
  Module.finrank K (reductionSocle (pointRelations a) (0 : Fin (n+1)) (d-1)) =
    Module.finrank K (Reduction (pointRelations a) (0 : Fin (n+1)) (d-1)) -
      n * Module.finrank K (Reduction (pointRelations a) (0 : Fin (n+1)) d)

theorem typeMaxRank_type_formula {n s : ℕ} (a : Configuration (K := K) n s)
    (d : ℕ) (h : TypeMaxRank a d) :
    pointType a d =
      Module.finrank K (Reduction (pointRelations a) (0 : Fin (n+1)) d) +
      (Module.finrank K (Reduction (pointRelations a) (0 : Fin (n+1)) (d-1)) -
        n * Module.finrank K (Reduction (pointRelations a) (0 : Fin (n+1)) d)) := by
  unfold pointType
  rw [h]

/-- Quotient pieces of an arbitrary actual homogeneous ideal. -/
abbrev GradedQuotient {m : ℕ} (I : GradedRelations K m) (t : ℕ) :=
  Forms K m t ⧸ I.piece t

def quotientMul {m : ℕ} (I : GradedRelations K m) (i : Fin m) (t : ℕ) :
    GradedQuotient I t →ₗ[K] GradedQuotient I (t+1) :=
  (I.piece t).mapQ (I.piece (t+1)) (mulVar K m t i) (I.mul_mem t i)

def gradedSocle {m : ℕ} (I : GradedRelations K m) (t : ℕ) :
    Submodule K (GradedQuotient I t) :=
  ⨅ i : Fin m, (quotientMul I i t).ker

/-- The precise homogeneity condition, stated without a custom opaque object. -/
def HomogeneousIdeal {m : ℕ} (J : Ideal (MvPolynomial (Fin m) K)) : Prop :=
  ∀ (f : MvPolynomial (Fin m) K), f ∈ J → ∀ t : ℕ,
    MvPolynomial.homogeneousComponent t f ∈ J

/-- Equation (1.3). Its use below includes n≥1,d≥2, so predecessor indices
and the positive top value have their source meaning. -/
def ArtinianHilbertShape {n : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (s d : ℕ) : Prop :=
  HomogeneousIdeal J ∧ ∀ t : ℕ,
    Module.finrank K (GradedQuotient (idealRelations J) t) =
      if t < d then Nat.choose (t+n-1) (n-1)
      else if t = d then s - Nat.choose (d+n-1) n else 0

/-- Definition of 0D IGC satisfaction, p3 (1.4), NOT a universal assertion. -/
def SatisfiesIGC0D {n : ℕ} (J : Ideal (MvPolynomial (Fin n) K)) (s d : ℕ) : Prop :=
  1 ≤ n ∧ n < s ∧ 2 ≤ d ∧ Cutoff n s d ∧ s < Nat.choose (d+n) n ∧
  ArtinianHilbertShape J s d ∧
  generatorCount (idealRelations J) d =
    max (Nat.choose (d+n) (n-1) - (n-1) * Module.finrank K ((idealRelations J).piece d))
      (Module.finrank K ((idealRelations J).piece d))

/-- Actual socle count in its only possible degrees for (1.3). -/
def artinianType {n : ℕ} (J : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) : ℕ :=
  Module.finrank K (GradedQuotient (idealRelations J) d) +
    Module.finrank K (gradedSocle (idealRelations J) (d-1))

/-- Definition of 0D CMT satisfaction, pp4–5; again a PROPERTY only.
Nat subtraction here means max(0,q-nh), not subtraction before a later sum. -/
def SatisfiesCMT0D {n : ℕ} (J : Ideal (MvPolynomial (Fin n) K)) (s d : ℕ) : Prop :=
  1 ≤ n ∧ n < s ∧ 2 ≤ d ∧ Cutoff n s d ∧ s < Nat.choose (d+n) n ∧
  ArtinianHilbertShape J s d ∧
  let h := s - Nat.choose (d+n-1) n
  artinianType J d = h + (Nat.choose (d+n-2) (n-1) - n*h)

/-- A genuine nonempty principal-open certificate on the affine configuration
space A^(ns). The witness is K-valued, not rational over a smaller field.
GenericPosition is an independent source condition, not a target-rank synonym. -/
def GenericallyOnChart {n s : ℕ} (Q : Configuration (K := K) n s → Prop) : Prop :=
  ∃ P : MvPolynomial (Fin s × Fin n) K,
    ∃ witness : Configuration (K := K) n s,
      MvPolynomial.eval (fun ij => witness ij.1 ij.2) P ≠ 0 ∧
      ∀ a : Configuration (K := K) n s,
        MvPolynomial.eval (fun ij => a ij.1 ij.2) P ≠ 0 → GenericPosition a ∧ Q a

theorem generic_certificate_has_witness {n s : ℕ}
    (Q : Configuration (K := K) n s → Prop) (h : GenericallyOnChart Q) :
    ∃ a, GenericPosition a ∧ Q a := by
  rcases h with ⟨P, a, ha, hP⟩
  exact ⟨a, hP a ha⟩

/-- Equations (1.1),(1.2), together with their actual multiplication rank.
The binomial expression is in ℤ to avoid premature truncated subtraction. -/
def IGCTarget {n s : ℕ} (a : Configuration (K := K) n s) (d : ℕ) : Prop :=
  IdealMaxRank (pointRelations a) d ∧
  generatorCount (pointRelations a) d =
    max (Module.finrank K ((pointRelations a).piece (d+1)) -
      n * Module.finrank K ((pointRelations a).piece d))
      (Module.finrank K ((pointRelations a).piece d)) ∧
  (generatorCount (pointRelations a) d : ℤ) =
    max ((Nat.choose (d+n+1) n : ℤ) - (n : ℤ) * Nat.choose (d+n) n +
      ((n : ℤ)-1)*s) ((Nat.choose (d+n) n : ℤ)-s)

/-- CMT kernel rank and the equivalent nonnegative form of (1.5),(1.6).
Here h is the actual source top Hilbert value. -/
def CMTTarget {n s : ℕ} (a : Configuration (K := K) n s) (d : ℕ) : Prop :=
  TypeMaxRank a d ∧
  let h := s - Nat.choose (d+n-1) n
  pointType a d = h + (Nat.choose (d+n-2) (n-1) - n*h)

/-- Partial affine-chart specialization of the historical IGC, GGR pp2–3.
The original projective source claim remains blocked; no full-source equivalence
is proved. Infinite-field arbitrary-characteristic formulation. -/
theorem ideal_generation_conjecture [Infinite K] (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (hstrict : s < Nat.choose (d+n) n) :
    GenericallyOnChart (fun a : Configuration (K := K) n s => IGCTarget a d) := by
  sorry

/-- Partial affine-chart specialization of historical CMT, GGR pp4–5.
The original projective source claim remains blocked; no full-source equivalence
is proved. The strict case forces d≥2, recorded explicitly here. -/
theorem cohen_macaulay_type_conjecture [Infinite K] (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d) (hd2 : 2 ≤ d)
    (hstrict : s < Nat.choose (d+n) n) :
    GenericallyOnChart (fun a : Configuration (K := K) n s => CMTTarget a d) := by
  sorry

/-- Partial affine-chart specialization of GGR p2 historical threshold generators.
Universal only over given chart configurations, NOT all projective configurations;
the original source claim remains blocked, including missing finite-field cases. -/
theorem threshold_generator_count (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration (K := K) n s) (ha : GenericPosition a) :
    generatorCount (pointRelations a) d = Nat.choose (d+n) (n-1) := by
  sorry

/-- Partial affine-chart specialization of GGR p2 historical threshold type.
Universal only over given chart configurations; the full source claim is blocked,
including missing finite-field cases. Here I_d=0 is permitted. -/
theorem threshold_cohen_macaulay_type (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration (K := K) n s) (ha : GenericPosition a) :
    pointType a d = Nat.choose (d+n-1) (n-1) := by
  sorry

end GGR1984
