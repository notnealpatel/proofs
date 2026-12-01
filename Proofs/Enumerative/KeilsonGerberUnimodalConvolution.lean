/-
Unimodal convolution and two-generator monomial divisor counts.

Sources: Keilson–Gerber, J. Amer. Statist. Assoc. 66 (1971), discrete strong
unimodality; Boij, Migliore, Miró-Roig, Nagel and Zanello, On the shape of a
pure O-sequence, Mem. Amer. Math. Soc. 218 (2012), arXiv:1003.3825,
Ch. 7 (type-2 formula) and §9.1 (the general type-2 unimodality question).

A nonnegative log-concave sequence a with no internal zeros and finite support
preserves unimodality under convolution with nonnegative unimodal b.
UnimodalR requires an eventually nonincreasing tail; finite support of a is
essential for this formulation, as the convolution of two constant-one
sequences is n+1. The proof uses TP₂ variation diminishing.

For equal-degree exponent vectors a,b, type2Count counts degree-j monomials
dividing x^a or x^b. Inclusion–exclusion gives the source's type-2 formula.
Factoring out coordinates where a=b reduces the count to a convolution,
which is unimodal when a and b differ in at most two coordinates.
This restriction is essential to the theorem here; arbitrary type-2 pure
O-sequences are not treated.
-/
module

public import Mathlib
public import Analysis.LogConcaveConvolutionPreserved

@[expose] public section

set_option autoImplicit false

namespace Candidates.KeilsonGerberUnimodalConvolution

open Finset Polynomial
open Candidates.LogConcaveConvolutionPreserved

/-- A real sequence is unimodal: it is nondecreasing up to some index `m` and
nonincreasing from `m` on (including its infinite tail). -/
def UnimodalR (h : ℕ → ℝ) : Prop :=
  ∃ m : ℕ, (∀ i < m, h i ≤ h (i + 1)) ∧ ∀ i, m ≤ i → h (i + 1) ≤ h i

/-- The difference sequence `d 0 = b 0`, `d (k + 1) = b (k + 1) - b k`
(differences of `b` extended by `b (-1) = 0`). -/
def diffSeq (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | k + 1 => b (k + 1) - b k

/-- The convolution as a sum indexed by the second factor:
`conv a b n = ∑_{k ≤ n} a (n - k) * b k`. -/
theorem conv_eq_sum_range_rev (a b : ℕ → ℝ) (n : ℕ) :
    conv a b n = ∑ k ∈ range (n + 1), a (n - k) * b k := by
  rw [conv, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a j * b i) n

/-- Successive differences of a convolution: `(a * b) (n + 1) - (a * b) n = (a * Δb) (n + 1)`. -/
theorem conv_succ_sub (a b : ℕ → ℝ) (n : ℕ) :
    conv a b (n + 1) - conv a b n = conv a (diffSeq b) (n + 1) := by
  rw [conv_eq_sum_range_rev, conv_eq_sum_range_rev, conv_eq_sum_range_rev,
    Finset.sum_range_succ' (fun k => a (n + 1 - k) * b k),
    Finset.sum_range_succ' (fun k => a (n + 1 - k) * diffSeq b k)]
  simp only [diffSeq, mul_sub, Finset.sum_sub_distrib, Nat.add_sub_add_right]
  ring

/-- Zero-extension of the reversed column: `conv a d n` written over `range L` for `n < L`. -/
theorem conv_eq_sum_range_ite (a d : ℕ → ℝ) (n L : ℕ) (hnL : n < L) :
    conv a d n = ∑ k ∈ range L, (if k ≤ n then a (n - k) else 0) * d k := by
  rw [conv_eq_sum_range_rev,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (show n + 1 ≤ L by omega))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [ite_eq_left (by omega)]
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [ite_eq_right (by omega), zero_mul]

/-- **Variation-diminishing step (total positivity of order 2).** Let `a` be
nonnegative, log-concave and without internal zeros, and let `d` change sign at
most once, from `+` to `-`, after index `m`.  Then for `m ≤ n ≤ n'`,
`a (n - m) * (a * d) n' ≤ a (n' - m) * (a * d) n`. -/
theorem mul_conv_le_mul_conv {a d : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hlc : LogConcave a)
    (hz : NoInternalZeros a) (m : ℕ) (hdp : ∀ k, k ≤ m → 0 ≤ d k)
    (hdn : ∀ k, m < k → d k ≤ 0) {n n' : ℕ} (hmn : m ≤ n) (hnn : n ≤ n') :
    a (n - m) * conv a d n' ≤ a (n' - m) * conv a d n := by
  rw [conv_eq_sum_range_rev, conv_eq_sum_range_ite a d n (n' + 1) (by omega),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  split_ifs with hkn
  · rcases le_or_gt k m with hkm | hkm
    · have hpf := pf2 ha0 hlc hz (n - m) (n - k) (n' - m) (n' - k) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have hd := hdp k hkm
      calc a (n - m) * (a (n' - k) * d k) = (a (n - m) * a (n' - k)) * d k := by ring
        _ ≤ (a (n - k) * a (n' - m)) * d k := mul_le_mul_of_nonneg_right hpf hd
        _ = a (n' - m) * (a (n - k) * d k) := by ring
    · have hpf := pf2 ha0 hlc hz (n - k) (n - m) (n' - k) (n' - m) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have hd := hdn k hkm
      calc a (n - m) * (a (n' - k) * d k) = (a (n - m) * a (n' - k)) * d k := by ring
        _ ≤ (a (n - k) * a (n' - m)) * d k := mul_le_mul_of_nonpos_right hpf hd
        _ = a (n' - m) * (a (n - k) * d k) := by ring
  · have hd := hdn k (by omega)
    rw [zero_mul, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (ha0 _)
      (mul_nonpos_of_nonneg_of_nonpos (ha0 _) hd)

/-- A single sign change from `+` to `-` survives convolution with a nonnegative
log-concave sequence without internal zeros: if `(a * d) n < 0` then
`(a * d) n' ≤ 0` for every `n' ≥ n`. -/
theorem conv_nonpos_of_conv_neg {a d : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hlc : LogConcave a)
    (hz : NoInternalZeros a) (m : ℕ) (hdp : ∀ k, k ≤ m → 0 ≤ d k)
    (hdn : ∀ k, m < k → d k ≤ 0) {n n' : ℕ} (hneg : conv a d n < 0) (hnn : n ≤ n') :
    conv a d n' ≤ 0 := by
  -- `(a * d) n ≥ 0` whenever every `a (n - k)` with `k ≥ m` vanishes
  have hlow : ¬ ∀ i, i ≤ n - m → a i = 0 := by
    intro hzero
    refine absurd hneg (not_lt.mpr ?_)
    rw [conv_eq_sum_range_rev]
    refine Finset.sum_nonneg fun k hk => ?_
    rcases le_or_gt m k with hkm | hkm
    · rw [hzero (n - k) (by omega), zero_mul]
    · exact mul_nonneg (ha0 _) (hdp k hkm.le)
  have hmn : m ≤ n := by
    by_contra hnm
    refine absurd hneg (not_lt.mpr ?_)
    rw [conv_eq_sum_range_rev]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact mul_nonneg (ha0 _) (hdp k (by omega))
  by_cases hpos : a (n - m) = 0
  · -- No internal zeros: `a` vanishes from `n - m` on
    have hhigh : ∀ j, n - m ≤ j → a j = 0 := by
      intro j hj
      by_contra hj0
      refine hlow fun i hi => ?_
      by_contra hi0
      exact hz i (n - m) j hi hj hi0 hj0 hpos
    rw [conv_eq_sum_range_rev]
    refine Finset.sum_nonpos fun k hk => ?_
    rcases le_or_gt k m with hkm | hkm
    · rw [hhigh (n' - k) (by omega), zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (ha0 _) (hdn k hkm)
  · have hapos : 0 < a (n - m) := lt_of_le_of_ne (ha0 _) (Ne.symm hpos)
    have hkey := mul_conv_le_mul_conv ha0 hlc hz m hdp hdn hmn hnn
    have hrhs : a (n' - m) * conv a d n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (ha0 _) hneg.le
    by_contra hcon
    have : 0 < a (n - m) * conv a d n' := mul_pos hapos (lt_of_not_ge hcon)
    linarith

/-- **Keilson–Gerber (1971), discrete strong unimodality.** If `a` is nonnegative,
log-concave, without internal zeros and finitely supported, and `b` is nonnegative
and unimodal, then the convolution `a * b` is unimodal.

The finite-support hypothesis on `a` is needed for the `ℕ`-indexed notion
`UnimodalR` (which demands an eventually nonincreasing tail): see
`not_unimodalR_conv_const`. -/
theorem unimodalR_conv {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hlc : LogConcave a)
    (hz : NoInternalZeros a) (hfin : ∃ N, ∀ n, N ≤ n → a n = 0) (hb0 : ∀ n, 0 ≤ b n)
    (hb : UnimodalR b) : UnimodalR (conv a b) := by
  obtain ⟨m, hup, hdown⟩ := hb
  obtain ⟨N, hN⟩ := hfin
  have hdp : ∀ k, k ≤ m → 0 ≤ diffSeq b k := by
    intro k hk
    cases k with
    | zero => exact hb0 0
    | succ j => exact sub_nonneg.mpr (hup j (by omega))
  have hdn : ∀ k, m < k → diffSeq b k ≤ 0 := by
    intro k hk
    cases k with
    | zero => omega
    | succ j => exact sub_nonpos.mpr (hdown j (by omega))
  have hfar : ∀ n, m + N ≤ n → conv a (diffSeq b) n ≤ 0 := by
    intro n hn
    rw [conv_eq_sum_range_rev]
    refine Finset.sum_nonpos fun k hk => ?_
    rcases le_or_gt k m with hkm | hkm
    · rw [hN (n - k) (by omega), zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (ha0 _) (hdn k hkm)
  have hex : ∃ i, conv a (diffSeq b) (i + 1) < 0 ∨ m + N ≤ i := ⟨m + N, Or.inr le_rfl⟩
  classical
  refine ⟨Nat.find hex, fun i hi => ?_, fun i hi => ?_⟩
  · have hnot := Nat.find_min hex hi
    rw [not_or, not_lt] at hnot
    have hstep := conv_succ_sub a b i
    linarith [hnot.1]
  · have hstep := conv_succ_sub a b i
    suffices hS : conv a (diffSeq b) (i + 1) ≤ 0 by linarith
    rcases Nat.find_spec hex with hneg | hfar'
    · exact conv_nonpos_of_conv_neg ha0 hlc hz m hdp hdn hneg (by omega)
    · exact hfar (i + 1) (by omega)

/-- The finite-support hypothesis in `unimodalR_conv` cannot be dropped: the constant
sequences `1, 1, 1, …` are log-concave, without internal zeros and unimodal, but
their convolution `n ↦ n + 1` is strictly increasing, hence not `UnimodalR`. -/
theorem not_unimodalR_conv_const :
    LogConcave (fun _ => (1 : ℝ)) ∧ NoInternalZeros (fun _ => (1 : ℝ)) ∧
      UnimodalR (fun _ => (1 : ℝ)) ∧ ¬ UnimodalR (conv (fun _ => (1 : ℝ)) (fun _ => 1)) := by
  have hconv : ∀ n, conv (fun _ => (1 : ℝ)) (fun _ => 1) n = n + 1 := by
    intro n
    rw [conv_eq_sum_range_rev]
    simp
  refine ⟨fun i => by norm_num, fun i j k _ _ _ _ => one_ne_zero,
    ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ => le_rfl⟩, ?_⟩
  rintro ⟨M, -, hdown⟩
  have h := hdown M le_rfl
  rw [hconv, hconv] at h
  push_cast at h
  linarith

/-! ## Type-2 pure O-sequences -/

section TypeTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `boxRank v j = H_v(j)`: the number of exponent vectors `u ∈ ℕ^ι` with `u ≤ v`
coordinatewise and `|u| = j`, i.e. the number of degree-`j` divisors of the monomial
`x^v`.  These are the entries of the type-1 pure O-sequence generated by `x^v`. -/
def boxRank (v : ι → ℕ) (j : ℕ) : ℕ :=
  ((Fintype.piFinset fun i => range (v i + 1)).filter fun u => ∑ i, u i = j).card

/-- `type2Count a b j`: the number of `u ∈ ℕ^ι` with `|u| = j` and `u ≤ a` or `u ≤ b`,
i.e. the number of degree-`j` monomials dividing `x^a` or `x^b`.  For `|a| = |b|` this
is the type-2 pure O-sequence generated by `x^a, x^b` (Boij–Migliore–Miró-Roig–Nagel–
Zanello, Prop. `prop:hilb-type-2`).  The ambient box `u ≤ max a b` only makes the
search finite; it is implied by the filter condition. -/
def type2Count (a b : ι → ℕ) (j : ℕ) : ℕ :=
  ((Fintype.piFinset fun i => range (max (a i) (b i) + 1)).filter
    fun u => ((∀ i, u i ≤ a i) ∨ ∀ i, u i ≤ b i) ∧ ∑ i, u i = j).card

/-- The rank-generating function of the box `u ≤ v` is `∏ᵢ (1 + q + ⋯ + q^{vᵢ})`. -/
theorem boxRank_eq_coeff (v : ι → ℕ) (j : ℕ) :
    (boxRank v j : ℝ) = (∏ i, geomPoly (v i)).coeff j := by
  simp only [geomPoly]
  rw [Finset.prod_univ_sum]
  simp only [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, boxRank]
  congr 2
  ext u
  rw [Finset.mem_filter, Finset.mem_filter, eq_comm]

/-- Inclusion–exclusion: `h(j) + H_{min(a,b)}(j) = H_a(j) + H_b(j)`. -/
theorem type2Count_add_boxRank_min (a b : ι → ℕ) (j : ℕ) :
    type2Count a b j + boxRank (fun i => min (a i) (b i)) j = boxRank a j + boxRank b j := by
  set A := (Fintype.piFinset fun i => range (a i + 1)).filter fun u => ∑ i, u i = j with hA
  set B := (Fintype.piFinset fun i => range (b i + 1)).filter fun u => ∑ i, u i = j with hB
  have hunion : (Fintype.piFinset fun i => range (max (a i) (b i) + 1)).filter
      (fun u => ((∀ i, u i ≤ a i) ∨ ∀ i, u i ≤ b i) ∧ ∑ i, u i = j) = A ∪ B := by
    ext u
    simp only [A, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_union]
    constructor
    · rintro ⟨-, ha | hb, hs⟩
      · exact Or.inl ⟨fun i => by have := ha i; omega, hs⟩
      · exact Or.inr ⟨fun i => by have := hb i; omega, hs⟩
    · rintro (⟨ha, hs⟩ | ⟨hb, hs⟩)
      · exact ⟨fun i => by have := ha i; omega, Or.inl fun i => by have := ha i; omega, hs⟩
      · exact ⟨fun i => by have := hb i; omega, Or.inr fun i => by have := hb i; omega, hs⟩
  have hinter : (Fintype.piFinset fun i => range (min (a i) (b i) + 1)).filter
      (fun u => ∑ i, u i = j) = A ∩ B := by
    ext u
    simp only [A, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_inter]
    constructor
    · rintro ⟨hc, hs⟩
      exact ⟨⟨fun i => by have := hc i; omega, hs⟩, fun i => by have := hc i; omega, hs⟩
    · rintro ⟨⟨ha, hs⟩, hb, -⟩
      exact ⟨fun i => by have := ha i; have := hb i; omega, hs⟩
  rw [type2Count, boxRank, boxRank, boxRank, hunion, hinter, ← hA, ← hB,
    Finset.card_union_add_card_inter]

/-- The generating polynomial of the type-2 count:
`∏ᵢ [aᵢ + 1]_q + ∏ᵢ [bᵢ + 1]_q - ∏ᵢ [min(aᵢ, bᵢ) + 1]_q`. -/
noncomputable def type2Poly (a b : ι → ℕ) : ℝ[X] :=
  ∏ i, geomPoly (a i) + ∏ i, geomPoly (b i) - ∏ i, geomPoly (min (a i) (b i))

/-- `type2Count a b` is the coefficient sequence of `type2Poly a b`. -/
theorem type2Count_eq_coeff (a b : ι → ℕ) (j : ℕ) :
    (type2Count a b j : ℝ) = (type2Poly a b).coeff j := by
  have h := congrArg (fun t : ℕ => (t : ℝ)) (type2Count_add_boxRank_min a b j)
  simp only [Nat.cast_add, boxRank_eq_coeff] at h
  rw [type2Poly, Polynomial.coeff_sub, Polynomial.coeff_add]
  linarith

/-- A product `∏_{i ∈ s} [f i + 1]_q` has nonnegative, log-concave coefficients
without internal zeros. -/
theorem prod_geomPoly_finset_props {κ : Type*} [DecidableEq κ] (s : Finset κ) (f : κ → ℕ) :
    (∀ n, 0 ≤ (∏ i ∈ s, geomPoly (f i)).coeff n) ∧
      LogConcave (∏ i ∈ s, geomPoly (f i)).coeff ∧
      NoInternalZeros (∏ i ∈ s, geomPoly (f i)).coeff := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← geomPoly_zero]
    exact ⟨geomPoly_coeff_nonneg 0, logConcave_geomPoly 0, noInternalZeros_geomPoly 0⟩
  | insert i s his ih =>
    obtain ⟨h0, hlc, hz⟩ := ih
    rw [Finset.prod_insert his, coeff_mul_eq_conv]
    exact ⟨conv_nonneg (geomPoly_coeff_nonneg _) h0,
      logConcave_conv (geomPoly_coeff_nonneg _) h0 (logConcave_geomPoly _) hlc
        (noInternalZeros_geomPoly _) hz,
      noInternalZeros_conv (geomPoly_coeff_nonneg _) h0 (noInternalZeros_geomPoly _) hz⟩

/-- Coefficients of `[p + 1]_q [q + 1]_q`: the number of lattice points `(s, t)` with
`s ≤ p`, `t ≤ q`, `s + t = n`, namely `min q n + 1 - (n - p)` (truncated). -/
theorem coeff_geomPoly_mul (p q n : ℕ) :
    (geomPoly p * geomPoly q).coeff n = ((min q n + 1 - (n - p) : ℕ) : ℝ) := by
  rw [coeff_mul_eq_conv, conv_eq_sum_range_rev]
  have hterm : ∀ k ∈ range (n + 1), (geomPoly p).coeff (n - k) * (geomPoly q).coeff k =
      if n - k ≤ p ∧ k ≤ q then (1 : ℝ) else 0 := by
    intro k _
    rw [coeff_geomPoly, coeff_geomPoly]
    by_cases h1 : n - k ≤ p <;> by_cases h2 : k ≤ q <;> simp [h1, h2]
  have hset : (range (n + 1)).filter (fun k => n - k ≤ p ∧ k ≤ q) = Icc (n - p) (min q n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, hset, Nat.card_Icc]

/-- **Two differing coordinates, core case.** For `x' < x` and `x + y = x' + y'`
(so `y < y'`), the polynomial `[x+1][y+1] + [x'+1][y'+1] - [x'+1][y+1]` (the rank
generating function of the union of the rectangles `[0,x]×[0,y]` and `[0,x']×[0,y']`)
has nonnegative unimodal coefficients, with a mode at `min x y'`. -/
theorem twoRect_props_of_lt {x y x' y' : ℕ} (hx : x' < x) (hs : x + y = x' + y') :
    (∀ n, 0 ≤ (geomPoly x * geomPoly y + geomPoly x' * geomPoly y' -
        geomPoly x' * geomPoly y).coeff n) ∧
      UnimodalR (geomPoly x * geomPoly y + geomPoly x' * geomPoly y' -
        geomPoly x' * geomPoly y).coeff := by
  let F : ℕ → ℕ := fun n =>
    (min y n + 1 - (n - x)) + (min y' n + 1 - (n - x')) - (min y n + 1 - (n - x'))
  have hcoeff : ∀ n, (geomPoly x * geomPoly y + geomPoly x' * geomPoly y' -
      geomPoly x' * geomPoly y).coeff n = (F n : ℝ) := by
    intro n
    have hle : min y n + 1 - (n - x') ≤
        (min y n + 1 - (n - x)) + (min y' n + 1 - (n - x')) := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, coeff_geomPoly_mul, coeff_geomPoly_mul,
      coeff_geomPoly_mul, ← Nat.cast_add, ← Nat.cast_sub hle]
  refine ⟨fun n => by rw [hcoeff]; exact Nat.cast_nonneg _,
    ⟨min x y', fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [hcoeff, hcoeff, Nat.cast_le]
    simp only [F]
    omega
  · rw [hcoeff, hcoeff, Nat.cast_le]
    simp only [F]
    omega

/-- **Two differing coordinates.** If `x ≠ x'` and `x + y = x' + y'`, the
two-variable type-2 polynomial `[x+1][y+1] + [x'+1][y'+1] - [min+1][min+1]` has
nonnegative unimodal coefficients. -/
theorem twoRect_props {x y x' y' : ℕ} (hx : x ≠ x') (hs : x + y = x' + y') :
    (∀ n, 0 ≤ (geomPoly x * geomPoly y + geomPoly x' * geomPoly y' -
        geomPoly (min x x') * geomPoly (min y y')).coeff n) ∧
      UnimodalR (geomPoly x * geomPoly y + geomPoly x' * geomPoly y' -
        geomPoly (min x x') * geomPoly (min y y')).coeff := by
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · rw [min_eq_left hlt.le, min_eq_right (show y' ≤ y by omega), add_comm]
    exact twoRect_props_of_lt hlt hs.symm
  · rw [min_eq_right hlt.le, min_eq_left (show y ≤ y' by omega)]
    exact twoRect_props_of_lt hlt hs

omit [DecidableEq ι] in
/-- **Reduction to all-differing coordinates (polynomial form).** With
`K = {i : aᵢ = bᵢ}`, the type-2 polynomial factors as
`(∏_{i ∈ K} [aᵢ + 1]_q) * h'`, where `h'` is the type-2 polynomial of the
coordinates outside `K`. -/
theorem type2Poly_eq_mul (a b : ι → ℕ) :
    type2Poly a b = (∏ i ∈ univ.filter (fun i => a i = b i), geomPoly (a i)) *
      (∏ i ∈ univ.filter (fun i => ¬ a i = b i), geomPoly (a i) +
        ∏ i ∈ univ.filter (fun i => ¬ a i = b i), geomPoly (b i) -
        ∏ i ∈ univ.filter (fun i => ¬ a i = b i), geomPoly (min (a i) (b i))) := by
  have hb : ∏ i ∈ univ.filter (fun i => a i = b i), geomPoly (b i) =
      ∏ i ∈ univ.filter (fun i => a i = b i), geomPoly (a i) :=
    Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hc : ∏ i ∈ univ.filter (fun i => a i = b i), geomPoly (min (a i) (b i)) =
      ∏ i ∈ univ.filter (fun i => a i = b i), geomPoly (a i) :=
    Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, min_self]
  rw [type2Poly, ← Finset.prod_filter_mul_prod_filter_not univ (fun i => a i = b i),
    ← Finset.prod_filter_mul_prod_filter_not univ (fun i => a i = b i) (fun i => geomPoly (b i)),
    ← Finset.prod_filter_mul_prod_filter_not univ (fun i => a i = b i)
      (fun i => geomPoly (min (a i) (b i))), hb, hc]
  ring

/-- **Reduction to all-differing coordinates (target part (2)).** With
`K = {i : aᵢ = bᵢ}`, the type-2 count of `(a, b)` is the convolution of the type-1
pure O-sequence `∏_{i ∈ K} [aᵢ + 1]_q` with the type-2 count of the restrictions of
`a` and `b` to the coordinates where they differ. -/
theorem type2Count_eq_conv_restrict (a b : ι → ℕ) (j : ℕ) :
    (type2Count a b j : ℝ) =
      conv (∏ i ∈ univ.filter (fun i => a i = b i), geomPoly (a i)).coeff
        (fun n => (type2Count (fun i : {i // a i ≠ b i} => a i) (fun i => b i) n : ℝ)) j := by
  rw [type2Count_eq_coeff, type2Poly_eq_mul, coeff_mul_eq_conv]
  congr 1
  funext n
  have hmem : ∀ i, i ∈ univ.filter (fun i => ¬ a i = b i) ↔ a i ≠ b i := fun i => by
    simp
  rw [type2Count_eq_coeff, type2Poly, Finset.prod_subtype _ hmem (fun i => geomPoly (a i)),
    Finset.prod_subtype _ hmem (fun i => geomPoly (b i)),
    Finset.prod_subtype _ hmem (fun i => geomPoly (min (a i) (b i)))]

omit [DecidableEq ι] in
/-- The restrictions of `a` and `b` to the coordinates where they differ still have
equal degrees. -/
theorem sum_restrict_eq {a b : ι → ℕ} (hdeg : ∑ i, a i = ∑ i, b i) :
    ∑ i : {i // a i ≠ b i}, a i = ∑ i : {i // a i ≠ b i}, b i := by
  have hmem : ∀ i, i ∈ univ.filter (fun i => ¬ a i = b i) ↔ a i ≠ b i := fun i => by
    simp
  rw [← Finset.sum_subtype _ hmem a, ← Finset.sum_subtype _ hmem b]
  have hK : ∑ i ∈ univ.filter (fun i => a i = b i), a i =
      ∑ i ∈ univ.filter (fun i => a i = b i), b i :=
    Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
  have ha := Finset.sum_filter_add_sum_filter_not univ (fun i => a i = b i) a
  have hb := Finset.sum_filter_add_sum_filter_not univ (fun i => a i = b i) b
  omega

/-- **Type-2 pure O-sequences with at most two differing coordinates are unimodal.**
For exponent vectors `a, b ∈ ℕ^ι` (any finite number of variables) of equal degree
that differ in at most two coordinates, the type-2 count
`j ↦ #{u : |u| = j, u ≤ a ∨ u ≤ b}` is unimodal.  A special case of the open question
"Are all pure O-sequences of type 2 unimodal?" (Boij–Migliore–Miró-Roig–Nagel–Zanello,
arXiv:1003.3825, §9.1). -/
theorem type2Count_unimodalR_of_card_ne_le_two (a b : ι → ℕ)
    (hdeg : ∑ i, a i = ∑ i, b i) (hdiff : (univ.filter fun i => a i ≠ b i).card ≤ 2) :
    UnimodalR (fun j => (type2Count a b j : ℝ)) := by
  have hsumD : ∑ i ∈ univ.filter (fun i => ¬ a i = b i), a i =
      ∑ i ∈ univ.filter (fun i => ¬ a i = b i), b i := by
    have hKs : ∑ i ∈ univ.filter (fun i => a i = b i), a i =
        ∑ i ∈ univ.filter (fun i => a i = b i), b i :=
      Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
    have ha := Finset.sum_filter_add_sum_filter_not univ (fun i => a i = b i) a
    have hb := Finset.sum_filter_add_sum_filter_not univ (fun i => a i = b i) b
    omega
  set K := univ.filter (fun i => a i = b i) with hK
  set D := univ.filter (fun i => ¬ a i = b i) with hD
  set P := ∏ i ∈ K, geomPoly (a i) with hP
  set Q := ∏ i ∈ D, geomPoly (a i) + ∏ i ∈ D, geomPoly (b i) -
    ∏ i ∈ D, geomPoly (min (a i) (b i)) with hQ
  have hfun : (fun j => (type2Count a b j : ℝ)) = conv P.coeff Q.coeff := by
    funext j
    rw [type2Count_eq_coeff, type2Poly_eq_mul, coeff_mul_eq_conv]
  have hmemD : ∀ i, i ∈ D ↔ a i ≠ b i := fun i => by simp [hD]
  have hQprops : (∀ n, 0 ≤ Q.coeff n) ∧ UnimodalR Q.coeff := by
    have hcard : D.card ≤ 2 := by
      simpa only [hD, ne_eq] using hdiff
    obtain h0 | h1 | h2 : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
    · rw [Finset.card_eq_zero] at h0
      have hQ1 : Q = 1 := by
        rw [hQ, h0, Finset.prod_empty, Finset.prod_empty, Finset.prod_empty]
        ring
      rw [hQ1]
      refine ⟨fun n => ?_, ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ => ?_⟩⟩
      · rw [Polynomial.coeff_one]
        split_ifs <;> norm_num
      · rw [Polynomial.coeff_one, Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero i)]
        split_ifs <;> norm_num
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hne := (hmemD i).mp (by rw [hi]; exact Finset.mem_singleton_self i)
      rw [hi, Finset.sum_singleton, Finset.sum_singleton] at hsumD
      exact absurd hsumD hne
    · obtain ⟨i, k, hik, hDik⟩ := Finset.card_eq_two.mp h2
      have hne := (hmemD i).mp (by rw [hDik]; exact Finset.mem_insert_self i {k})
      rw [hDik, Finset.sum_pair hik, Finset.sum_pair hik] at hsumD
      have hQ2 : Q = geomPoly (a i) * geomPoly (a k) + geomPoly (b i) * geomPoly (b k) -
          geomPoly (min (a i) (b i)) * geomPoly (min (a k) (b k)) := by
        rw [hQ, hDik, Finset.prod_pair hik, Finset.prod_pair hik, Finset.prod_pair hik]
      rw [hQ2]
      exact twoRect_props hne hsumD
  obtain ⟨hP0, hPlc, hPz⟩ := prod_geomPoly_finset_props K a
  have hPfin : ∃ N, ∀ n, N ≤ n → P.coeff n = 0 :=
    ⟨P.natDegree + 1, fun n hn => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
  rw [hfun]
  exact unimodalR_conv hP0 hPlc hPz hPfin hQprops.1 hQprops.2

end TypeTwo

/-! ## Examples -/

/-- `x², y²` in two variables: the type-2 pure O-sequence `(1, 2, 2)`. -/
example : (List.range 4).map (type2Count ![2, 0] ![0, 2]) = [1, 2, 2, 0] := by decide

/-- `x⁵y, xy⁵`: the type-2 pure O-sequence `(1, 2, 3, 4, 4, 4, 2)`. -/
example : (List.range 8).map (type2Count ![5, 1] ![1, 5]) = [1, 2, 3, 4, 4, 4, 2, 0] := by
  decide

/-- `x²y, yz²` in three variables: `(1,2,2,1) + (1,2,2,1) - (1,1) = (1, 3, 4, 2)`. -/
example : (List.range 5).map (type2Count ![2, 1, 0] ![0, 1, 2]) = [1, 3, 4, 2, 0] := by
  decide

/-- `boxRank`: the type-1 pure O-sequence of `x y²` is `(1, 2, 2, 1)`. -/
example : (List.range 5).map (boxRank ![1, 2]) = [1, 2, 2, 1, 0] := by decide

/-- `diffSeq` on `(1, 3, 2, 0, …)` is `(1, 2, -1, -2, 0, …)`. -/
example : (List.range 5).map (diffSeq (fun n => ([1, 3, 2] : List ℝ).getD n 0)) =
    [1, 2, -1, -2, 0] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, diffSeq]
  norm_num

/-- `UnimodalR` holds for `(1, 3, 2, 0, …)` and fails for `(1, 0, 1, 0, …)`. -/
example : UnimodalR (fun n => ([1, 3, 2] : List ℝ).getD n 0) ∧
    ¬ UnimodalR (fun n => ([1, 0, 1] : List ℝ).getD n 0) := by
  refine ⟨⟨1, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := by omega
    norm_num
  · rcases i with _ | _ | _ | i
    · omega
    · norm_num
    · norm_num
    · simp
  · rintro ⟨m, hup, hdown⟩
    rcases m with _ | _ | m
    · have h := hdown 1 (by omega); norm_num at h
    · have h := hdown 1 (by omega); norm_num at h
    · have h := hup 0 (by omega); norm_num at h

/-- Joint satisfiability of the hypotheses of `unimodalR_conv`, with `a` the
coefficients of `1 + q` and `b` those of `1 + q + q²`. -/
example : UnimodalR (conv (geomPoly 1).coeff (geomPoly 2).coeff) :=
  unimodalR_conv (geomPoly_coeff_nonneg 1) (logConcave_geomPoly 1)
    (noInternalZeros_geomPoly 1)
    ⟨2, fun n hn => by rw [coeff_geomPoly, ite_eq_right (by omega)]⟩ (geomPoly_coeff_nonneg 2)
    ⟨2, fun i hi => by rw [coeff_geomPoly, coeff_geomPoly, ite_eq_left (by omega),
        ite_eq_left (by omega)],
      fun i hi => by rw [coeff_geomPoly, ite_eq_right (by omega)]; exact geomPoly_coeff_nonneg 2 i⟩

/-- Example for the main theorem: `x²y` and `yz²` have equal degree and differ in
exactly two coordinates, so `(1, 3, 4, 2)` is unimodal. -/
example : UnimodalR (fun j => (type2Count (![2, 1, 0] : Fin 3 → ℕ) ![0, 1, 2] j : ℝ)) :=
  type2Count_unimodalR_of_card_ne_le_two _ _ (by decide) (by decide)

end Candidates.KeilsonGerberUnimodalConvolution
