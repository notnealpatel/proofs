import Sorry.AlgebraicGeometry.GGR1984

/-!
# GGR 1984: universal projective equality thresholds

## Pinned primary and precise scope

A. Geramita, D. Gregory and L. Roberts, *Monomial ideals and points in projective
space*, Rendiconti del Seminario Matematico, Università e Politecnico di Torino
42(2) (1984), 1–10: the ten-page announcement explicitly without proofs,
not the later 1986 paper (DOI 10.1016/0022-4049(86)90029-0). The journal-hosted
1984 scan is linked in the module documentation of `GGR1984`.
Only the p. 2 equality-threshold assertions are extended here:
`GGR84-HIST-THRESHOLD-GENERATORS` and `GGR84-HIST-THRESHOLD-TYPE`. The source
reports both as ALREADY RESOLVED conjectured values, not open problems.
The strict generic IGC/CMT assertions in `GGR1984` remain separate historical
conjecture targets with unpaid full-projective genericity/invariant comparisons;
no modern openness claim or generic full-domain result follows from this module.

The final `threshold_generator_count` and `threshold_cohen_macaulay_type`
encode the full arbitrary-field projective quantifiers using actual original
source invariants. They are NOT admission-free proofs: named finiteness,
structural and invariant-comparison bridges have `sorry` bodies, and the final
assertions inherit them. In particular “no local sorry” in a derived theorem
is not a proof-independence claim.

`Configuration K n s` lists homogeneous vectors in K^(n+1). `IsConfiguration`
requires every vector nonzero and distinct indices nonproportional by a nonzero
K-scalar: these represent distinct K-rational projective points, not merely
distinct vectors. `GenericPosition` imposes the ORIGINAL homogeneous-evaluation
Hilbert function `dim_K(R_t/I_t) = min(choose(t+n,n),s)` in EVERY degree, with
no target-rank or normalized-chart premise. Nonzeroness and distinctness are
separate hypotheses. We assume `n ≥ 1`, `s > n`, least `Cutoff n s d`, and
`s = choose(d+n,n)`. Then `d ≥ 1` but `d = 1` is allowed; there is no infinite,
algebraically-closed or characteristic-zero field assumption. For `n = 1` the
two answers are both 1. Equality has `I_d = 0`, unlike the strict generic setup.

## Finite-field-safe chart construction

A common rational affine chart need not exist: all three points of `P¹(F₂)`
are a valid equality instance `n=1,s=3,d=2`, but a chart has only two rational
points. Instead extend to F = K(T), and choose the SINGLE common linear form
`L = x₀ + T x₁ + ... + T^n x_n`. For a nonzero vector v the coefficient
polynomial `Σ_i v_i T^i` is nonzero, proved coefficient by coefficient, so its
image `denominator v = L(v)` in K(T) is nonzero. This is not a search for a
K-valued parameter outside a finite union of hyperplanes.

`forwardCoordinates = (L,x₁,...,x_n)` and `inverseCoordinates` with subtraction
in the first coordinate are explicit inverses. Dividing v by L(v) and applying
the forward transformation yields `(1,normalizeVector v)`, whose remaining
coordinates are `v_{i+1}/L(v)`. Proportionality over K(T) descends to K using
a nonzero coordinate. Thus normalization is injective on admissible projective
points, is invariant under nonzero rescaling of representatives, and has regular
x₀ on its chart quotient. These elementary support proofs do not establish
all-degree scalar-extension or multiplication-rank preservation.

## Actual source objects, not just numerical proxies

`projectiveEvaluation v` sends `X_i` to `v_i z` in K[z]. Intersecting its kernels
gives `projectiveIdeal a`, the genuine homogeneous ideal I of the original
configuration. Using unrestricted evaluations at the chosen vectors in K would
instead give an affine vanishing ideal, not this projective ideal.

`totalIdealShadow` is `Σ_i X_i I = R₊I`, with multiplication on ALL ideal
elements: every positive-degree multiplier factors through some variable.
`TotalGeneratorSpace = I/R₊I`; `totalGeneratorNumber` takes its K-dimension.
This is the total minimal homogeneous generator invariant, not definitionally
the earlier two-degree `generatorCount = dim I_d + dim(I_{d+1}/R₁I_d)`.
The latter is only an internal numerical expression until the generation and
comparison bridges are paid.

`PointRing a = K[X₀,...,X_n]/I` stays over ORIGINAL K. In signed-complement
coordinates the final two Koszul maps are
`A → A^(n+1) → A^(i<j)`, with entries `x_i u` and `x_i b_j - x_j b_i`.
Their composite is proved zero and the first map is corestricted into the
second kernel. `SourceKoszulHomology` is this kernel modulo that image: it is
`H_n(x₀,...,x_n; A)`, NOT top `H_{n+1}`. The signs also work in characteristic
two and `n=1`. `sourceType` is its K-dimension; for the dimension-one
Cohen–Macaulay point ring the standard Koszul/minimal-resolution comparison
identifies this with the last total Betti rank/source CM type. That comparison
is mathematical content still owed, not supplied by notation.

Both total invariant definitions REQUIRE `Module.Finite` instances. Their
admitted finiteness theorems appear explicitly as `letI` in the source-facing
threshold statements, guarding against `finrank`'s default zero on an
infinite-dimensional space. Homogeneous pieces, shadows, reductions and socles
separately inherit finite-dimensionality from actual finite form spaces.

## Concrete next proof obligations

* `projectiveIdeal_piece`: for a homogeneous degree-t form f, show its image
  under `X_i ↦ a_{ji} z` is `f(a_j) z^t`, identifying the full homogeneous ideal
  with EVERY degreewise kernel. `totalGeneratorSpace_finite`: prove finiteness
  of I/R₊I (e.g. using Noetherian finite generation), not a binomial formula.
* `normalization_quotient_finrank`: extend finite evaluation kernels along
  K → K(T), pull back by the invertible coordinate change, and rescale degree-t
  evaluation rows by L(a_j)^(-t). All factors are already nonzero. This gives
  `normalization_genericPosition` by derivation, not as a new assumed GP fact.
* `normalization_generatorCount`: additionally carry variable-product range
  sums onto each other under a change of basis in degree one, preserving the
  actual ideal/shadow quotient dimensions, in EVERY degree.
* `threshold_projectiveIdeal_vanishes` and `threshold_projectiveIdeal_span`:
  show I vanishes through d and is generated by its homogeneous degree-(d+1)
  elements. `threshold_totalGeneratorNumber_eq_generatorCount` must identify
  the total quotient with the two-degree expression without assuming the answer.
* `threshold_reduction_shape`: from regularity and equality Hilbert ranks,
  identify the actual reduction with
  `F[y₁,...,y_n]/(y₁,...,y_n)^(d+1)`. Its stated consequences include ALL-degree
  Hilbert dimensions and socle concentration exactly in d, not merely the two
  degrees counted by `pointType`. The explicit ring isomorphism is still owed.
* `sourceKoszulHomology_finite` and
  `threshold_sourceType_eq_projectiveType`: prove finite original-K homology
  and compare it with the normalized Artinian quotient/socle over K(T), using
  flat scalar extension, coordinate invariance, regular reduction and the FULL
  socle/Koszul identification. `projectiveType = pointType (normalize a) d`
  remains an internal proxy until this bridge is proved.

The final answers are respectively `choose(d+n,n-1)` and
`choose(d+n-1,n-1)`. Full-domain statement coverage, the above elementary
support proofs, and completed proofs of these historical assertions are three
separate claims; only the first two are represented here without pretending
the admitted bridges have been discharged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace GGR1984.Projective

variable {K : Type*} [Field K]

/-- Homogeneous representatives; admissibility is a separate condition. -/
abbrev Configuration (K : Type*) (n s : ℕ) := Fin s → Fin (n+1) → K

/-- Nonzero scalar equivalence, not equality of affine representatives. -/
def Proportional {n : ℕ} (v w : Fin (n+1) → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ v = c • w

/-- Exactly nonzero homogeneous vectors representing distinct K-rational points. -/
def IsConfiguration {n s : ℕ} (a : Configuration K n s) : Prop :=
  (∀ j, a j ≠ 0) ∧ ∀ j k, j ≠ k → ¬ Proportional (a j) (a k)

/-- Actual evaluation restricted to homogeneous forms, NOT an unrestricted
polynomial evaluation ideal (the latter is not the projective point ideal). -/
def evaluation {n s : ℕ} (a : Configuration K n s) (t : ℕ) :
    Forms K (n+1) t →ₗ[K] (Fin s → K) :=
  LinearMap.pi fun j => (MvPolynomial.aeval (a j)).toLinearMap.comp
    (Forms K (n+1) t).subtype

@[simp] theorem evaluation_apply {n s t : ℕ} (a : Configuration K n s)
    (f : Forms K (n+1) t) (j : Fin s) :
    evaluation a t f j = MvPolynomial.aeval (a j) f.val := rfl

/-- The actual degreewise homogeneous vanishing ideal, closed under variables. -/
def pointRelations {n s : ℕ} (a : Configuration K n s) : GradedRelations K (n+1) where
  piece t := (evaluation a t).ker
  mul_mem t i f hf := by
    change evaluation a (t+1) (mulVar K (n+1) t i f) = 0
    ext j
    have h : MvPolynomial.aeval (a j) f.val = 0 := congrFun hf j
    change MvPolynomial.aeval (a j) (MvPolynomial.X i * f.val) = 0
    rw [map_mul, h, mul_zero]

@[simp] theorem mem_pointRelations_iff {n s t : ℕ} (a : Configuration K n s)
    (f : Forms K (n+1) t) :
    f ∈ (pointRelations a).piece t ↔
      ∀ j, MvPolynomial.aeval (a j) f.val = 0 := by
  change evaluation a t f = 0 ↔ _
  constructor
  · intro h j
    exact congrFun h j
  · intro h
    funext j
    exact h j

/-- Source generic s-position, on the ORIGINAL homogeneous kernels over K.
Distinctness/nonzeroness stay separate in IsConfiguration. No target rank is assumed. -/
def GenericPosition {n s : ℕ} (a : Configuration K n s) : Prop :=
  ∀ t : ℕ, Module.finrank K (Forms K (n+1) t ⧸ (pointRelations a).piece t) =
    min (Nat.choose (t+n) n) s

/-- The polynomial with the vector as its coefficient list. -/
def coefficientPolynomial {n : ℕ} (v : Fin (n+1) → K) : Polynomial K :=
  ∑ i : Fin (n+1), Polynomial.C (v i) * Polynomial.X ^ i.val

@[simp] theorem coefficientPolynomial_coeff {n : ℕ} (v : Fin (n+1) → K)
    (i : Fin (n+1)) : (coefficientPolynomial v).coeff i.val = v i := by
  classical
  simp only [coefficientPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    ← Fin.ext_iff]
  simp

theorem coefficientPolynomial_injective {n : ℕ} :
    Function.Injective (coefficientPolynomial (K := K) (n := n)) := by
  intro v w h
  funext i
  simpa using congrArg (fun p : Polynomial K => p.coeff i.val) h

theorem coefficientPolynomial_ne_zero {n : ℕ} (v : Fin (n+1) → K) (hv : v ≠ 0) :
    coefficientPolynomial v ≠ 0 := by
  intro h
  apply hv
  apply coefficientPolynomial_injective
  simpa [coefficientPolynomial] using h

/-- L(v) in F=K(T), with coefficient of the homogeneous coordinate x₀ equal to 1.
The exponent i is the rational-function parameter degree, not a form degree. -/
def denominator {n : ℕ} (v : Fin (n+1) → K) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) (coefficientPolynomial v)

theorem denominator_ne_zero {n : ℕ} (v : Fin (n+1) → K) (hv : v ≠ 0) :
    denominator v ≠ 0 :=
  RatFunc.algebraMap_ne_zero (coefficientPolynomial_ne_zero v hv)

/-- The explicit normalized chart coordinates over K(T). -/
def normalizeVector {n : ℕ} (v : Fin (n+1) → K) : Fin n → RatFunc K :=
  fun i => algebraMap K (RatFunc K) (v i.succ) / denominator v

def normalize {n s : ℕ} (a : Configuration K n s) :
    GGR1984.Configuration (K := RatFunc K) n s :=
  fun j => normalizeVector (a j)

/-- Coefficients of the regular hyperplane x₀ + T x₁ + ... + T^n x_n. -/
def hyperplaneCoefficient (i : ℕ) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ i)

/-- The invertible forward coordinate substitution on homogeneous vectors. -/
def forwardCoordinates {n : ℕ} (x : Fin (n+1) → RatFunc K) : Fin (n+1) → RatFunc K :=
  Fin.cases (x 0 + ∑ i : Fin n, hyperplaneCoefficient (i.val+1) * x i.succ)
    (fun i => x i.succ)

/-- Its explicit inverse; hence there is no finite-field chart-availability assumption. -/
def inverseCoordinates {n : ℕ} (x : Fin (n+1) → RatFunc K) : Fin (n+1) → RatFunc K :=
  Fin.cases (x 0 - ∑ i : Fin n, hyperplaneCoefficient (i.val+1) * x i.succ)
    (fun i => x i.succ)

@[simp] theorem inverse_forward {n : ℕ} (x : Fin (n+1) → RatFunc K) :
    inverseCoordinates (forwardCoordinates x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [inverseCoordinates, forwardCoordinates]
  · simp [inverseCoordinates, forwardCoordinates]

@[simp] theorem forward_inverse {n : ℕ} (x : Fin (n+1) → RatFunc K) :
    forwardCoordinates (inverseCoordinates x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [inverseCoordinates, forwardCoordinates]
  · simp [inverseCoordinates, forwardCoordinates]

theorem forwardCoordinates_injective {n : ℕ} :
    Function.Injective (forwardCoordinates (K := K) (n := n)) := by
  intro x y h
  have := congrArg inverseCoordinates h
  simpa using this

@[simp] theorem polynomialMap_C (c : K) :
    algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) =
      algebraMap K (RatFunc K) c := rfl

/-- Expansion of the chosen hyperplane on an original representative. -/
theorem denominator_expansion {n : ℕ} (v : Fin (n+1) → K) :
    denominator v = algebraMap K (RatFunc K) (v 0) +
      ∑ i : Fin n, hyperplaneCoefficient (i.val+1) *
        algebraMap K (RatFunc K) (v i.succ) := by
  unfold denominator coefficientPolynomial
  rw [Fin.sum_univ_succ]
  simp only [map_add, map_sum, map_mul, polynomialMap_C, Fin.val_zero,
    pow_zero, mul_one, Fin.val_succ, hyperplaneCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  exact mul_comm _ _

/-- Original homogeneous coordinates, scaled over K(T) by the nonzero L(v). -/
def normalizedHomogeneous {n : ℕ} (v : Fin (n+1) → K) : Fin (n+1) → RatFunc K :=
  fun i => algebraMap K (RatFunc K) (v i) / denominator v

/-- The transformed/scaled vector is exactly (1, normalizeVector v). -/
theorem forward_normalizedHomogeneous {n : ℕ} (v : Fin (n+1) → K) (hv : v ≠ 0) :
    forwardCoordinates (normalizedHomogeneous v) =
      Fin.cases 1 (normalizeVector v) := by
  funext i
  refine Fin.cases ?_ (fun j => rfl) i
  change algebraMap K (RatFunc K) (v 0) / denominator v +
    ∑ j : Fin n, hyperplaneCoefficient (j.val+1) *
      (algebraMap K (RatFunc K) (v j.succ) / denominator v) = 1
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← add_div, ← denominator_expansion,
    div_self (denominator_ne_zero v hv)]

/-- Descent of proportionality from a field extension, using a nonzero coordinate. -/
theorem proportional_of_map_smul {n : ℕ} (v w : Fin (n+1) → K) (hw : w ≠ 0)
    (c : RatFunc K) (hc : c ≠ 0)
    (h : (fun i => algebraMap K (RatFunc K) (v i)) =
      c • (fun i => algebraMap K (RatFunc K) (w i))) : Proportional v w := by
  have hi : ∃ i, w i ≠ 0 := by
    by_contra! hzero
    apply hw
    funext i
    exact hzero i
  obtain ⟨i, hi⟩ := hi
  have hmap : Function.Injective (algebraMap K (RatFunc K)) :=
    (algebraMap K (RatFunc K)).injective
  have hiF : algebraMap K (RatFunc K) (w i) ≠ 0 := by
    exact fun hz => hi (hmap (hz.trans (map_zero _).symm))
  have hci : algebraMap K (RatFunc K) (v i / w i) = c := by
    rw [map_div₀]
    have h' := congrFun h i
    change algebraMap K (RatFunc K) (v i) = c * algebraMap K (RatFunc K) (w i) at h'
    rw [h', mul_div_cancel_right₀ _ hiF]
  refine ⟨v i / w i, ?_, ?_⟩
  · intro hz
    have : c = 0 := by rw [← hci, hz, map_zero]
    exact hc this
  · funext j
    apply hmap
    have h' := congrFun h j
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul, hci] using h'

/-- Equality of the normalized chart coordinates forces original projective equality. -/
theorem proportional_of_normalizeVector_eq {n : ℕ} (v w : Fin (n+1) → K)
    (hv : v ≠ 0) (hw : w ≠ 0) (h : normalizeVector v = normalizeVector w) :
    Proportional v w := by
  have he : normalizedHomogeneous v = normalizedHomogeneous w := by
    apply forwardCoordinates_injective
    rw [forward_normalizedHomogeneous v hv, forward_normalizedHomogeneous w hw, h]
  apply proportional_of_map_smul v w hw (denominator v / denominator w)
    (div_ne_zero (denominator_ne_zero v hv) (denominator_ne_zero w hw))
  funext i
  have h' := congrFun he i
  change algebraMap K (RatFunc K) (v i) / denominator v =
    algebraMap K (RatFunc K) (w i) / denominator w at h'
  change algebraMap K (RatFunc K) (v i) =
    (denominator v / denominator w) * algebraMap K (RatFunc K) (w i)
  apply (div_eq_div_iff (denominator_ne_zero v hv) (denominator_ne_zero w hw)).mp at h'
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (denominator_ne_zero w hw)).mpr
  simpa only [mul_comm] using h'

/-- Covers every distinct projective configuration, including finite-field ones. -/
theorem normalize_injective {n s : ℕ} (a : Configuration K n s) (ha : IsConfiguration a) :
    Function.Injective (normalize a) := by
  intro j k h
  by_contra hjk
  exact ha.2 j k hjk (proportional_of_normalizeVector_eq (a j) (a k)
    (ha.1 j) (ha.1 k) h)

theorem coefficientPolynomial_smul {n : ℕ} (v : Fin (n+1) → K) (c : K) :
    coefficientPolynomial (c • v) = Polynomial.C c * coefficientPolynomial v := by
  simp [coefficientPolynomial, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul,
    Finset.mul_sum, mul_assoc]

theorem denominator_smul {n : ℕ} (v : Fin (n+1) → K) (c : K) :
    denominator (c • v) = algebraMap K (RatFunc K) c * denominator v := by
  simp only [denominator, coefficientPolynomial_smul, map_mul, polynomialMap_C]

/-- Normalization is independent of the chosen nonzero homogeneous scalar. -/
theorem normalizeVector_smul {n : ℕ} (v : Fin (n+1) → K) (c : K) (hc : c ≠ 0) :
    normalizeVector (c • v) = normalizeVector v := by
  funext i
  simp only [normalizeVector, denominator_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_div_mul_left _ _ (by simpa using hc)

/-- Projectively equivalent representatives have the very same normalized vector. -/
theorem normalizeVector_eq_of_proportional {n : ℕ} (v w : Fin (n+1) → K)
    (h : Proportional v w) : normalizeVector v = normalizeVector w := by
  obtain ⟨c, hc, rfl⟩ := h
  exact normalizeVector_smul w c hc

/-- Pointwise projective equivalence does not change the normalized chart at all. -/
theorem normalize_eq_of_proportional {n s : ℕ} (a b : Configuration K n s)
    (h : ∀ j, Proportional (a j) (b j)) : normalize a = normalize b := by
  funext j
  exact normalizeVector_eq_of_proportional (a j) (b j) (h j)

/-- The normalized chart has a genuinely regular x₀ in every degree. -/
theorem normalize_regular {n s t : ℕ} (a : Configuration K n s)
    (f : Forms (RatFunc K) (n+1) t) :
    mulVar (RatFunc K) (n+1) t 0 f ∈
      (GGR1984.pointRelations (normalize a)).piece (t+1) ↔
    f ∈ (GGR1984.pointRelations (normalize a)).piece t :=
  GGR1984.point_mul_x0_mem_iff (normalize a) f

/-- All quotient/kernel ranks below are finite-dimensional; these are inherited
from the actual finite homogeneous form spaces, not totalized infinite finranks. -/
instance pointPieceFinite {n s : ℕ} (a : Configuration K n s) (t : ℕ) :
    FiniteDimensional K ((pointRelations a).piece t) := inferInstance

instance pointQuotientFinite {n s : ℕ} (a : Configuration K n s) (t : ℕ) :
    FiniteDimensional K (Forms K (n+1) t ⧸ (pointRelations a).piece t) := inferInstance

/-- ADMITTED scalar-extension/coordinate-pullback bridge, in EVERY degree.
The proof must extend the finite evaluation kernel along K→K(T), pull back by
(x₀,...,x_n)↦(L,x₁,...,x_n), and rescale the evaluation rows by L(v_j)^(-t).
All three operations must concern the actual homogeneous kernels defined above. -/
theorem normalization_quotient_finrank {n s : ℕ} (a : Configuration K n s)
    (ha : IsConfiguration a) (t : ℕ) :
    Module.finrank (RatFunc K) (Forms (RatFunc K) (n+1) t ⧸
      (GGR1984.pointRelations (normalize a)).piece t) =
    Module.finrank K (Forms K (n+1) t ⧸ (pointRelations a).piece t) := by
  sorry

/-- Derived from the all-degree bridge, NOT an extra hypothesis on normalization.
This theorem inherits sorryAx from normalization_quotient_finrank. -/
theorem normalization_genericPosition {n s : ℕ} (a : Configuration K n s)
    (ha : IsConfiguration a) (hgp : GenericPosition a) :
    GGR1984.GenericPosition (normalize a) := by
  exact ⟨normalize_injective a ha, fun t => (normalization_quotient_finrank a ha t).trans (hgp t)⟩

/-- ADMITTED preservation of the actual ideal-piece/shadow quotient dimensions,
for EVERY degree d, not only the threshold. This additionally needs compatibility
with multiplication: scalar extension and the inverse coordinate pullback must
carry the sum of variable-product ranges onto the corresponding shadow. -/
theorem normalization_generatorCount {n s : ℕ} (a : Configuration K n s)
    (ha : IsConfiguration a) (d : ℕ) :
    generatorCount (pointRelations a) d =
      generatorCount (GGR1984.pointRelations (normalize a)) d := by
  sorry

/-- Actual Artinian quotient/socle invariant over K(T). Its identification with
source CM type over K still needs flat-extension, coordinate-invariance and
regular-hyperplane/type theorems; this definition does NOT contain that answer. -/
def projectiveType {n s : ℕ} (a : Configuration K n s) (d : ℕ) : ℕ :=
  GGR1984.pointType (normalize a) d

/-- Independence of the representative choice is proved; independence of scalar
extension and identification with the conventional CM type are separate bridges. -/
theorem projectiveType_eq_of_proportional {n s : ℕ} (a b : Configuration K n s)
    (h : ∀ j, Proportional (a j) (b j)) (d : ℕ) :
    projectiveType a d = projectiveType b d := by
  unfold projectiveType
  rw [normalize_eq_of_proportional a b h]

/-- ADMITTED structural regular-reduction threshold bridge. In a regular chart,
the equality Hilbert function gives a truncated polynomial quotient: all degrees
through d are free in n variables, all higher pieces vanish, the socle is exactly
the entire top degree. We state the resulting actual quotient dimensions and
actual socle submodule equalities, not either requested generator/type answer.
The algebra is over an arbitrary field, so this applies over K(T) as well.
The explicit algebra isomorphism to K[y₁,...,y_n]/(y₁,...,y_n)^(d+1) remains unpaid. -/
theorem threshold_reduction_shape (n s d : ℕ) (hn : 1 ≤ n) (hs : n < s)
    (hd : Cutoff n s d) (heq : s = Nat.choose (d+n) n)
    (a : GGR1984.Configuration (K := K) n s) (ha : GGR1984.GenericPosition a) :
    (∀ t : ℕ, Module.finrank K (Reduction (GGR1984.pointRelations a) (0 : Fin (n+1)) t) =
      if t ≤ d then Nat.choose (t+n-1) (n-1) else 0) ∧
    (∀ t : ℕ, t ≠ d →
      reductionSocle (GGR1984.pointRelations a) (0 : Fin (n+1)) t = ⊥) ∧
    reductionSocle (GGR1984.pointRelations a) (0 : Fin (n+1)) d = ⊤ := by
  sorry

/-- Equality permits d=1; only d=0 is excluded by the source parameters. -/
theorem threshold_cutoff_pos {n s d : ℕ} (hn : 1 ≤ n) (hs : n < s)
    (heq : s = Nat.choose (d+n) n) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  rw [hd] at heq
  simp only [Nat.zero_add, Nat.choose_self] at heq
  omega

/-- Full arbitrary-field projective quantifiers for the historical generator
threshold, GGR 1984 p. 2. Conclusion is on the ORIGINAL homogeneous point ideal.
Derived through admitted normalization bridges and the inherited admitted chart
threshold; this is statement encoding, NOT a completed proof. The separate
admitted `threshold_totalGeneratorNumber_eq_generatorCount` identifies this
internal two-degree count with total minimal ν(I) at equality. -/
theorem threshold_generatorCount (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (ha : IsConfiguration a) (hgp : GenericPosition a) :
    generatorCount (pointRelations a) d = Nat.choose (d+n) (n-1) := by
  rw [normalization_generatorCount a ha d]
  exact GGR1984.threshold_generator_count n s d hn hs hd heq (normalize a)
    (normalization_genericPosition a ha hgp)

/-- Full arbitrary-field projective quantifiers for the historical CM-type
threshold, GGR 1984 p2, using the actual normalized Artinian quotient/socle.
Derived through admitted all-degree preservation and regular-reduction structure;
NOT a completed proof or a proved identification with the source resolution rank.
No Infinite, algebraic-closedness, characteristic, d≥2 or normalized-GP premise. -/
theorem threshold_projectiveType (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (ha : IsConfiguration a) (hgp : GenericPosition a) :
    projectiveType a d = Nat.choose (d+n-1) (n-1) := by
  have hd1 : 1 ≤ d := threshold_cutoff_pos hn hs heq
  have hpred : d-1 ≠ d := by omega
  obtain ⟨hdim, hsoc, _htop⟩ := threshold_reduction_shape n s d hn hs hd heq
    (normalize a) (normalization_genericPosition a ha hgp)
  unfold projectiveType GGR1984.pointType
  rw [hdim d, if_pos (le_refl d), hsoc (d-1) hpred]
  simp

/-! ## Exact source invariants

The remaining definitions use the original homogeneous ideal in the full
polynomial ring and the original coordinate ring over `K`.  They do not use the
normalised chart in their definitions. -/

abbrev PolynomialRing (K : Type*) [Field K] (n : ℕ) :=
  MvPolynomial (Fin (n+1)) K

/-- The projective evaluation `Xᵢ ↦ aᵢ z`; its kernel is the homogeneous prime
ideal of the represented point (for a nonzero representative). -/
def projectiveEvaluation {n : ℕ} (v : Fin (n+1) → K) :
    PolynomialRing K n →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (v i) * Polynomial.X)

/-- The genuine homogeneous ideal of the finite projective configuration: the
intersection of the kernels of the projective evaluation homomorphisms. -/
def projectiveIdeal {n s : ℕ} (a : Configuration K n s) :
    Ideal (PolynomialRing K n) :=
  ⨅ j : Fin s, RingHom.ker (projectiveEvaluation (a j))

/-- Original homogeneous coordinate ring `K[X₀,…,Xₙ]/I(a)`. -/
abbrev PointRing {n s : ℕ} (a : Configuration K n s) :=
  PolynomialRing K n ⧸ projectiveIdeal a

/-- Multiplication by a genuine variable on all elements of the full ideal. -/
def totalIdealMul {n s : ℕ} (a : Configuration K n s) (i : Fin (n+1)) :
    projectiveIdeal a →ₗ[K] projectiveIdeal a where
  toFun f := ⟨MvPolynomial.X i * f.val, (projectiveIdeal a).mul_mem_left _ f.property⟩
  map_add' f g := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' c f := by apply Subtype.ext; exact mul_smul_comm _ _ _

/-- `R₊ I`, formed using multiplication on ALL ideal elements. -/
def totalIdealShadow {n s : ℕ} (a : Configuration K n s) :
    Submodule K (projectiveIdeal a) :=
  ⨆ i : Fin (n+1), LinearMap.range (totalIdealMul a i)

/-- The actual total minimal-generator space `I/R₊I`. -/
abbrev TotalGeneratorSpace {n s : ℕ} (a : Configuration K n s) :=
  projectiveIdeal a ⧸ totalIdealShadow a

/-- ADMITTED finiteness of the actual total generator quotient for a finite
nonempty projective configuration.  Naming this obligation prevents use of a
totalized infinite finrank. -/
theorem totalGeneratorSpace_finite {n s : ℕ} (a : Configuration K n s)
    (ha : IsConfiguration a) : Module.Finite K (TotalGeneratorSpace a) := by
  sorry

/-- Actual total number of minimal homogeneous ideal generators.  The instance
argument is mandatory: this definition cannot silently totalize finrank. -/
def totalGeneratorNumber {n s : ℕ} (a : Configuration K n s)
    [Module.Finite K (TotalGeneratorSpace a)] : ℕ :=
  Module.finrank K (TotalGeneratorSpace a)

/-- ADMITTED correspondence between the genuine ideal and every degreewise
homogeneous evaluation kernel. -/
theorem projectiveIdeal_piece {n s t : ℕ} (a : Configuration K n s)
    (f : Forms K (n+1) t) :
    f.val ∈ projectiveIdeal a ↔ f ∈ (pointRelations a).piece t := by
  sorry

/-- ADMITTED threshold vanishing in every homogeneous degree at or below `d`.
This is a statement about the actual ideal, not merely a dimension. -/
theorem threshold_projectiveIdeal_vanishes {n s d : ℕ}
    (hd : Cutoff n s d) (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (hgp : GenericPosition a) :
    ∀ (t : ℕ), t ≤ d → ∀ f : PolynomialRing K n,
      MvPolynomial.IsHomogeneous f t → f ∈ projectiveIdeal a → f = 0 := by
  sorry

/-- ADMITTED generation of the actual ideal by its genuine homogeneous
`d+1` elements.  No binomial answer occurs in this structural bridge. -/
theorem threshold_projectiveIdeal_span {n s d : ℕ}
    (hd : Cutoff n s d) (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (hgp : GenericPosition a) :
    Ideal.span {f : PolynomialRing K n |
      f ∈ projectiveIdeal a ∧ MvPolynomial.IsHomogeneous f (d+1)} =
      projectiveIdeal a := by
  sorry

/-- ADMITTED identification of the actual total quotient `I/R₊I` with the old
two-degree numerical encoding at the equality threshold.  Its hypotheses and
conclusion contain no desired binomial value. -/
theorem threshold_totalGeneratorNumber_eq_generatorCount {n s d : ℕ}
    (hd : Cutoff n s d) (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (ha : IsConfiguration a) (hgp : GenericPosition a) :
    letI := totalGeneratorSpace_finite a ha
    totalGeneratorNumber a = generatorCount (pointRelations a) d := by
  sorry

/-- Image of an original variable in the original coordinate ring. -/
def pointVariable {n s : ℕ} (a : Configuration K n s) (i : Fin (n+1)) : PointRing a :=
  Ideal.Quotient.mk (projectiveIdeal a) (MvPolynomial.X i)

/-- Last Koszul differential `K_{n+1} → K_n`, in signed-complement coordinates. -/
def topBoundary {n s : ℕ} (a : Configuration K n s) :
    PointRing a →ₗ[K] (Fin (n+1) → PointRing a) where
  toFun u i := pointVariable a i * u
  map_add' u v := by funext i; exact mul_add _ _ _
  map_smul' c u := by funext i; exact mul_smul_comm _ _ _

abbrev KoszulPairs (n : ℕ) := {p : Fin (n+1) × Fin (n+1) // p.1 < p.2}

/-- Next Koszul differential `K_n → K_{n-1}`.  Subtraction retains the correct
signed differential in characteristic two as well. -/
def nextBoundary {n s : ℕ} (a : Configuration K n s) :
    (Fin (n+1) → PointRing a) →ₗ[K] (KoszulPairs n → PointRing a) where
  toFun b p := pointVariable a p.val.1 * b p.val.2 -
    pointVariable a p.val.2 * b p.val.1
  map_add' b c := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c b := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [mul_smul_comm, mul_smul_comm, smul_sub]

/-- Consecutive genuine Koszul differentials compose to zero, by commutativity. -/
theorem nextBoundary_topBoundary {n s : ℕ} (a : Configuration K n s)
    (u : PointRing a) : nextBoundary a (topBoundary a u) = 0 := by
  funext p
  change pointVariable a p.val.1 * (pointVariable a p.val.2 * u) -
    pointVariable a p.val.2 * (pointVariable a p.val.1 * u) = 0
  ring

/-- Corestriction of the top differential into the genuine next kernel. -/
def topBoundaryToKernel {n s : ℕ} (a : Configuration K n s) :
    PointRing a →ₗ[K] (nextBoundary a).ker :=
  LinearMap.codRestrict (nextBoundary a).ker (topBoundary a)
    (fun u => nextBoundary_topBoundary a u)

/-- Actual original-`K` middle Koszul homology `H_n(x₀,…,xₙ; A)`. -/
abbrev SourceKoszulHomology {n s : ℕ} (a : Configuration K n s) :=
  (nextBoundary a).ker ⧸ LinearMap.range (topBoundaryToKernel a)

/-- ADMITTED finite-dimensionality of the actual source Koszul homology under
the genuine projective hypotheses. -/
theorem sourceKoszulHomology_finite {n s : ℕ} (hn : 1 ≤ n) (hs : n < s)
    (a : Configuration K n s) (ha : IsConfiguration a) :
    Module.Finite K (SourceKoszulHomology a) := by
  sorry

/-- The actual original-field type invariant: the dimension of
`H_n(x₀,…,xₙ; R/I)`.  Under the stated nonempty distinct-point/CM hypotheses,
the standard Koszul interpretation identifies this with the last total Betti
number.  Its finiteness is explicit. -/
def sourceType {n s : ℕ} (a : Configuration K n s)
    [Module.Finite K (SourceKoszulHomology a)] : ℕ :=
  Module.finrank K (SourceKoszulHomology a)

/-- ADMITTED comparison of the actual original-field Koszul type with the
normalised Artinian numerical type.  The proof owes flat scalar extension,
coordinate invariance, regular reduction, and the full socle/Koszul comparison;
no binomial answer is assumed here. -/
theorem threshold_sourceType_eq_projectiveType {n s d : ℕ}
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (ha : IsConfiguration a) (hgp : GenericPosition a) :
    letI := sourceKoszulHomology_finite hn hs a ha
    sourceType a = projectiveType a d := by
  sorry

/-- `GGR84-HIST-THRESHOLD-GENERATORS`, GGR 1984 p. 2: historical equality
threshold for the ACTUAL total minimal generator quotient `I/R₊I` of the original
homogeneous projective ideal. Depends on admitted finiteness and structural
comparisons; the source reports the result already resolved. -/
theorem threshold_generator_count (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (ha : IsConfiguration a) (hgp : GenericPosition a) :
    letI := totalGeneratorSpace_finite a ha
    totalGeneratorNumber a = Nat.choose (d+n) (n-1) := by
  letI := totalGeneratorSpace_finite a ha
  rw [threshold_totalGeneratorNumber_eq_generatorCount hd heq a ha hgp]
  exact threshold_generatorCount n s d hn hs hd heq a ha hgp

/-- `GGR84-HIST-THRESHOLD-TYPE`, GGR 1984 p. 2: historical equality threshold
for ACTUAL original-field Koszul homology `H_n(x₀,…,xₙ; R/I)`, the source last
Betti rank/CM type after the standard comparison. That comparison and finiteness
remain admitted; this is not a completed Lean proof or a currently open claim. -/
theorem threshold_cohen_macaulay_type (n s d : ℕ)
    (hn : 1 ≤ n) (hs : n < s) (hd : Cutoff n s d)
    (heq : s = Nat.choose (d+n) n)
    (a : Configuration K n s) (ha : IsConfiguration a) (hgp : GenericPosition a) :
    letI := sourceKoszulHomology_finite hn hs a ha
    sourceType a = Nat.choose (d+n-1) (n-1) := by
  letI := sourceKoszulHomology_finite hn hs a ha
  rw [threshold_sourceType_eq_projectiveType hn hs hd heq a ha hgp]
  exact threshold_projectiveType n s d hn hs hd heq a ha hgp

end GGR1984.Projective
