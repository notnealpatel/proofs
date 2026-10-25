import Sorry.Combinatorics.MonomialGraphs

/-!
# GGR 1984: point-ideal rank conjectures, affine-chart specialization

## Pinned primary and source claim map

A. Geramita, D. Gregory and L. Roberts, *Monomial ideals and points in projective
space*, Rendiconti del Seminario Matematico, Università e Politecnico di Torino
42(2) (1984), 1–10, especially §1, pp. 1–5. This is the ten-page announcement
expanding the May 1983 lecture, explicitly WITHOUT proofs; it is not the later
1986 paper of the same title (J. Pure Appl. Algebra 40, 33–62,
DOI 10.1016/0022-4049(86)90029-0). The canonical journal-hosted primary scan is
<https://seminariomatematico.polito.it/rendiconti/cartaceo/42-2/Volume%2042-2%20(1984)%20-%2001%20-%20Monomial%20ideals%20and%20points%20in%20projective%20space.pdf>.

* `GGR84-IGC-1D`, pp. 2–3, (1.1),(1.2): generically the ACTUAL multiplication
  shadow `R₁I_d` has dimension `min((n+1) dim I_d, dim I_{d+1})`.
  The source recalls Geramita–Orecchia, J. Algebra 78(1) (1982), 36–57.
  `ideal_generation_conjecture` is an admitted affine-chart specialization.
* `GGR84-CMT-1D`, pp. 4–5, (1.5),(1.6): the actual multiplication-induced
  `φ : B_{d-1} → Hom_K(B₁,B_d)` generically has maximal rank. This is Roberts's
  historical type conjecture, C.R. Math. Rep. Acad. Sci. Canada III(1) (1981),
  43–48. `cohen_macaulay_type_conjecture` is an admitted chart specialization.
* `GGR84-HIST-THRESHOLD-GENERATORS` and `GGR84-HIST-THRESHOLD-TYPE`, p. 2:
  when `s = choose(d+n,n)`, ALL distinct-point configurations in generic
  s-position have `ν(I) = choose(d+n,n-1)` and `r(R/I) = choose(d+n-1,n-1)`.
  The source reports these conjectured values ALREADY PROVED. The two threshold
  declarations here remain admitted and chart-restricted. The sibling module
  `GGR1984Projective` extends their statement domains to arbitrary-field
  projective configurations and concludes formulas for the actual original
  total-generator quotient and original-field Koszul homology. Those statements
  depend on explicit structural/finiteness admissions; they are not completed
  proofs. Full-domain threshold encodings therefore coexist with the remaining
  strict-generic coverage blockers; the four local declarations are chart-only.

“Historical conjecture” here does not assert present-day openness of IGC or CMT.
The later full-proof paper and a modern status survey were not read as primary
evidence for these targets. Generic s-position itself is only a Hilbert-function
condition, NOT an assertion that every relevant multiplication rank is generic.

## Objects, domains and arithmetic

`Configuration n s` is a labelled list of affine `n`-tuples, representing points
`(1,a_j)` in the chart `X₀ ≠ 0`. `Forms K m t` consists of actual homogeneous
polynomials in `m` variables; `pointRelations.piece t` is their simultaneous
vanishing kernel. `GenericPosition` requires injectivity and, for EVERY `t`,
`dim(R_t/I_t) = min(choose(t+n,n),s)`. The projective ring has `n+1` variables;
its Artinian reduction has `n`. Every finrank of a homogeneous piece, subspace
or quotient here inherits finite-dimensionality from `formsFinite`, rather
than using the default zero value for an infinite-dimensional space.

`Cutoff n s d` specifies the LEAST degree reaching `s`. The source uses `n ≥ 1`,
`s > n`. In the strict case `s < choose(d+n,n)`, one has `d ≥ 2`, `I_t = 0`
for `t < d`, and `I_d ≠ 0`. At equality `I_d = 0`, and `d = 1` is permitted.
`mulVar`, `idealMul` and `shadow` are genuine variable products and their sum of
ranges inside `I_{d+1}`, not freely chosen linear maps of the right dimensions.
`generatorCount I d` is only `dim I_d + dim(I_{d+1}/R₁I_d)`. It counts ALL minimal
generators only after proving lower-piece vanishing and generation in degrees
`d,d+1` (the latter is credited to GOII on p. 2). For arbitrary relations even
its degree-d term need not count new generators: for `(X)` in `K[X]` at `d=2`
it returns 1 although no minimal generator has degree 2 or 3.
`generatorCount_eq` proves quotient rank-nullity; `idealMaxRank_generator_formula`
derives (1.1) from actual maximal rank. The binomial expression (1.2) in
`IGCTarget` is in integers so subtraction is not prematurely truncated.

`Reduction I 0 t = R_t/(I_t + X₀R_{t-1})`, with no predecessor term at zero.
`point_mul_x0_mem_iff` proves regularity because `X₀` evaluates to 1.
`reductionSocle` is killed by ALL induced variable products. For the source
Hilbert function the only possible socle degrees are `d-1,d`, with all of `B_d`
in the socle; `pointType` counts these actual spaces. Concentration, the
regular-reduction Hilbert function, and identification with the last minimal
resolution rank are mathematical support obligations, not proved here merely
by defining `pointType`. If `h = s - choose(d+n-1,n)` and
`q = choose(d+n-2,n-1)`, CMT asks for `h + max(0,q-n*h)`. Its natural subtraction
in `CMTTarget` is exactly that rank defect, outside the addition of `h`.

## Genericity and unpaid full-source comparisons

`GenericallyOnChart` supplies a coordinate polynomial in `n*s` variables, an
actual K-valued nonvanishing witness, and the target on its entire principal
open locus, together with independent `GenericPosition`. It does NOT quantify
over every generic-s-position configuration. The two conjectures have separate
certificates. The generic declarations use arbitrary INFINITE fields, with no
characteristic-zero or algebraic-closedness restriction; the given-configuration
thresholds require only a field.

For infinite K, the distinct labelled projective configuration space is
irreducible, the all-points chart is dense open, and nonempty open rank loci can
be compared with principal opens having K-valued witnesses. These Zariski-open,
chart and generic-rank equivalences are NOT formalized here. Full-domain strict
IGC/CMT also need monomial/binomial dimension counts, generation only in `d,d+1`,
regular-reduction Hilbert/socle structure, and comparison with total generators
and source CM type. The projective sibling supplies explicit threshold-only
comparison statements, not generic full-domain versions of these bridges.

A rational chart cannot cover every configuration over finite fields: all three
points of `P¹(F₂)` satisfy the equality instance `n=1,s=3,d=2`, but a chart has
only two rational points. This is a real limitation of THIS module, not a
counterexample to the thresholds. The sibling uses K(T) and a common regular
hyperplane rather than assuming a K-rational chart or a finite-field rational
point on every nonempty geometric open.

## Artinian properties and other source blockers

`GGR84-IGC-0D`, p. 3 (1.4), and `GGR84-CMT-0D`, pp. 4–5, DEFINE satisfaction
by a given homogeneous ideal with Hilbert shape (1.3); `SatisfiesIGC0D` and
`SatisfiesCMT0D` are properties, not universal conjectures about every such ideal.
For example `J=(x²,xy,y³)` has quotient Hilbert function `(1,2,1)` but three
minimal generators and type two, instead of the expected two and one. Its
multiplication shadow has dimension three instead of maximal rank four.
Turning an Artinian example into points needs a radical lift and a regular
`X₀` (Definition 1.7, p. 5); over non-algebraically-closed fields a reduced finite
scheme need not consist of rational points. Theorem 1.8 asserts monomial
liftability over infinite fields, not liftability of every ideal.

`GGR84-QUAL-LIFTABILITY` (“We know of no ideal which is not liftable!”, p. 5)
is a knowledge report, not a universal conjecture. `GGR84-QUAL-UNCOMPUTED-INVARIANTS`
(§3, p. 8) reports inequalities for `ρ₃` and scattered higher-n values; it gives
no unknown-range formula and is not a present-day openness statement (BV later
quotes an exact `ρ₃` formula). In Theorem 2.7, excluded monomial-lifting ranges
are failures of that METHOD, not disproofs of IGC/CMT. Its two λ parameters
are complementary: top Hilbert value for type, `dim J_d` for generators.
The type range involving `α_n(d-n)` needs a negative-degree convention, not
silently truncated natural subtraction. Remark 2.5's apparent degree/index
for a monomial f indexing downward cliques is inconsistent in the scan: for
vertices of degree d it must have degree d+1 in n variables; no literal
misindexed formula is adopted here. Several §3 floor/ceiling glyphs in the
1984 scan were not reliably recovered; no guessed rounded formula is a target
here. These limitations do not affect the precise §1 rank assertions above.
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

/-- Admitted chart specialization of `GGR84-IGC-1D`, pp. 2–3, (1.1),(1.2).
Full projective nonempty-open/source-invariant equivalence remains unproved.
Infinite-field arbitrary-characteristic formulation; no current openness claim. -/
theorem ideal_generation_conjecture [Infinite K] (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (hstrict : s < Nat.choose (d+n) n) :
    GenericallyOnChart (fun a : Configuration (K := K) n s => IGCTarget a d) := by
  sorry

/-- Admitted chart specialization of `GGR84-CMT-1D`, pp. 4–5, (1.5),(1.6).
Full projective generic/source-type equivalence remains unproved. The strict case
forces d≥2, recorded explicitly here; no current openness claim. -/
theorem cohen_macaulay_type_conjecture [Infinite K] (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d) (hd2 : 2 ≤ d)
    (hstrict : s < Nat.choose (d+n) n) :
    GenericallyOnChart (fun a : Configuration (K := K) n s => CMTTarget a d) := by
  sorry

/-- Admitted chart specialization of `GGR84-HIST-THRESHOLD-GENERATORS`, p. 2.
Universal only over given chart configurations. The full arbitrary-field
projective encoding, including finite-field cases without a rational chart, is
`GGR1984.Projective.threshold_generator_count` in the sibling module. -/
theorem threshold_generator_count (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration (K := K) n s) (ha : GenericPosition a) :
    generatorCount (pointRelations a) d = Nat.choose (d+n) (n-1) := by
  sorry

/-- Admitted chart specialization of `GGR84-HIST-THRESHOLD-TYPE`, p. 2.
Here I_d=0 is permitted. The full arbitrary-field original-K homology encoding is
`GGR1984.Projective.threshold_cohen_macaulay_type` in the sibling module; it too
is admission-dependent, but no longer omits the finite-field projective cases. -/
theorem threshold_cohen_macaulay_type (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration (K := K) n s) (ha : GenericPosition a) :
    pointType a d = Nat.choose (d+n-1) (n-1) := by
  sorry

end GGR1984
