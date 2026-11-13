/-
Recovered analytic research for the canonical A400000 term, not production.
Source: /tmp/A400000LogBound_vDFOBym.lean, historical SHA256
abd4a446ea70ecd78c9d76a0b67ea1a5bcd73f1f27434c7a0f1080cf395fcd93.
The historical source used production revision
168b048d2bc6ccecb72d76ee8be19e6d5795f708; imports are rechecked against the
current production sources when this module is built.

The endpoint is unconditional for the actual canonical `term`, including N=0:
  sum_{i<N} term i <= 100*N*(Nat.log 3 N + 2).
No trajectory data, generated instances, custom axioms, or native execution.
It does NOT prove a linear bound, MaximumSublinear, or EventualThreeEpsilon
(the original limsup mean <= 3 target, not limit equality).

Proof chain: all-intermediate geometry -> ordered high-fan gap ->
least-trial rejection -> exponential close-pair separation -> geometric layers.
Every trial uses weak visibility, including ties; the finite prefix bridge is
proved below. `Nat.log 3 N` is the floor logarithm, with its standard N=0 value;
all divisions and subtractions in exponents are natural operations and their
bounds are checked in the proofs. Geometric differences are integers.
-/
import Combinatorics.A400000RankWindowCost

set_option autoImplicit false

namespace A400NewGeom

/-- Visibility from `(n,h)` to `(i,f i)`, with all horizontal arithmetic in `ℤ`. -/
def V (f : ℕ → ℤ) (n : ℕ) (h : ℤ) (i : ℕ) : Prop :=
  i < n ∧ ∀ k : ℕ, i < k → k < n →
    ((n : ℤ) - (i : ℤ)) * f k ≤
      ((n : ℤ) - (k : ℤ)) * f i + ((k : ℤ) - (i : ℤ)) * h

/-
The two input rows, in the variable order `(f t, f p, f q, h)`, are

* visibility from `t` to `q`, tested at `p`:
    `(q-p, -(q-t), p-t, 0) · (f t, f p, f q, h) ≥ 0`;
* visibility from `p` to `(n,h)`, tested at `q`:
    `(0, n-q, -(n-p), q-p) · (f t, f p, f q, h) ≥ 0`.

The first row involves endpoint value `f q`; the second involves endpoint `h`.
They are not negatives.  As a sign/index cross-check, at `(t,p,q,n)=(0,1,2,3)`
the rows become respectively

    `f t - 2*f p + f q ≥ 0`,
    `f p - 2*f q + h ≥ 0`,

which are exactly the literal visibility inequalities after moving their left
sides to the right.
-/
theorem propagate {f : ℕ → ℤ} {t p q n : ℕ} {h : ℤ}
    (htp : t < p) (hpq : p < q) (hqn : q < n)
    (ht : V f q (f q) t) (hp : V f n h p)
    (hdesc : f q < f p) (_hqh : h < f q) :
    V f n h t ∧ f p < f t := by
  have hpt : (0 : ℤ) < (p : ℤ) - (t : ℤ) := by omega
  have hqp : (0 : ℤ) < (q : ℤ) - (p : ℤ) := by omega
  have hnq : (0 : ℤ) < (n : ℤ) - (q : ℤ) := by omega
  have hqt : (0 : ℤ) < (q : ℤ) - (t : ℤ) := by omega
  have hnp : (0 : ℤ) < (n : ℤ) - (p : ℤ) := by omega
  have hnt : (0 : ℤ) < (n : ℤ) - (t : ℤ) := by omega

  have hU : 0 ≤
      ((q : ℤ) - (p : ℤ)) * f t - ((q : ℤ) - (t : ℤ)) * f p +
        ((p : ℤ) - (t : ℤ)) * f q := by
    have := ht.2 p htp hpq
    linarith
  have hV : 0 ≤
      ((n : ℤ) - (q : ℤ)) * f p - ((n : ℤ) - (p : ℤ)) * f q +
        ((q : ℤ) - (p : ℤ)) * h := by
    have := hp.2 q hpq hqn
    linarith

  have hfpft : f p < f t := by
    by_contra hnot
    have htfp : f t ≤ f p := le_of_not_gt hnot
    have hm₁ : 0 ≤ ((q : ℤ) - (p : ℤ)) * (f p - f t) :=
      mul_nonneg hqp.le (sub_nonneg.mpr htfp)
    have hm₂ : 0 < ((p : ℤ) - (t : ℤ)) * (f p - f q) :=
      mul_pos hpt (sub_pos.mpr hdesc)
    nlinarith

  have hW : 0 ≤
      ((n : ℤ) - (q : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f q +
        ((q : ℤ) - (t : ℤ)) * h := by
    have hsU : 0 ≤ ((n : ℤ) - (q : ℤ)) *
        (((q : ℤ) - (p : ℤ)) * f t - ((q : ℤ) - (t : ℤ)) * f p +
          ((p : ℤ) - (t : ℤ)) * f q) := mul_nonneg hnq.le hU
    have hsV : 0 ≤ ((q : ℤ) - (t : ℤ)) *
        (((n : ℤ) - (q : ℤ)) * f p - ((n : ℤ) - (p : ℤ)) * f q +
          ((q : ℤ) - (p : ℤ)) * h) := mul_nonneg hqt.le hV
    by_contra hnot
    have hneg :
        ((n : ℤ) - (q : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f q +
          ((q : ℤ) - (t : ℤ)) * h < 0 := lt_of_not_ge hnot
    have hm : ((q : ℤ) - (p : ℤ)) *
        (((n : ℤ) - (q : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f q +
          ((q : ℤ) - (t : ℤ)) * h) < 0 := mul_neg_of_pos_of_neg hqp hneg
    nlinarith

  have hX : 0 ≤
      ((n : ℤ) - (p : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f p +
        ((p : ℤ) - (t : ℤ)) * h := by
    have hsU : 0 ≤ ((n : ℤ) - (p : ℤ)) *
        (((q : ℤ) - (p : ℤ)) * f t - ((q : ℤ) - (t : ℤ)) * f p +
          ((p : ℤ) - (t : ℤ)) * f q) := mul_nonneg hnp.le hU
    have hsV : 0 ≤ ((p : ℤ) - (t : ℤ)) *
        (((n : ℤ) - (q : ℤ)) * f p - ((n : ℤ) - (p : ℤ)) * f q +
          ((q : ℤ) - (p : ℤ)) * h) := mul_nonneg hpt.le hV
    by_contra hnot
    have hneg :
        ((n : ℤ) - (p : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f p +
          ((p : ℤ) - (t : ℤ)) * h < 0 := lt_of_not_ge hnot
    have hm : ((q : ℤ) - (p : ℤ)) *
        (((n : ℤ) - (p : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f p +
          ((p : ℤ) - (t : ℤ)) * h) < 0 := mul_neg_of_pos_of_neg hqp hneg
    nlinarith

  refine ⟨⟨by omega, ?_⟩, hfpft⟩
  intro k htk hkn
  by_cases hkq : k < q
  · have htkq := ht.2 k htk hkq
    have hkt : (0 : ℤ) ≤ (k : ℤ) - (t : ℤ) := by omega
    have hsT : 0 ≤ ((n : ℤ) - (t : ℤ)) *
        (((q : ℤ) - (k : ℤ)) * f t + ((k : ℤ) - (t : ℤ)) * f q -
          ((q : ℤ) - (t : ℤ)) * f k) := by
      apply mul_nonneg hnt.le
      linarith
    have hsW : 0 ≤ ((k : ℤ) - (t : ℤ)) *
        (((n : ℤ) - (q : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f q +
          ((q : ℤ) - (t : ℤ)) * h) := mul_nonneg hkt hW
    nlinarith
  · have hqk : q ≤ k := le_of_not_gt hkq
    have hpk : p < k := by omega
    have hpkn := hp.2 k hpk hkn
    have hnk : (0 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by omega
    have hsP : 0 ≤ ((n : ℤ) - (t : ℤ)) *
        (((n : ℤ) - (k : ℤ)) * f p + ((k : ℤ) - (p : ℤ)) * h -
          ((n : ℤ) - (p : ℤ)) * f k) := by
      apply mul_nonneg hnt.le
      linarith
    have hsX : 0 ≤ ((n : ℤ) - (k : ℤ)) *
        (((n : ℤ) - (p : ℤ)) * f t - ((n : ℤ) - (t : ℤ)) * f p +
          ((p : ℤ) - (t : ℤ)) * h) := mul_nonneg hnk hX
    nlinarith

end A400NewGeom


namespace A400New
open Candidates.A400000GreedyVisibility
open A400NewGeom
noncomputable def high (n h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => V (fun k => (term k : ℤ)) n h i ∧ h < term i)
@[simp] theorem mem_high (n h i : ℕ) : i ∈ high n h ↔
    V (fun k => (term k : ℤ)) n h i ∧ h < term i := by
  classical
  simp only [high, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1,h⟩⟩
theorem bridge (n h i : ℕ) : Visible (prefixTerms n) h i ↔ V (fun k => (term k : ℤ)) n h i := by
  have hg (k : ℕ) (hk : k < n) : (prefixTerms n).getD k 0 = term k := by
    simp [prefixTerms_eq, hk]
  constructor
  · rintro ⟨hi,hv⟩
    have hin : i < n := by simpa using hi
    refine ⟨hin, fun k hik hkn => ?_⟩
    simpa only [prefixTerms_length, hg k hkn, hg i hin] using hv k hik (by simpa using hkn)
  · rintro ⟨hi,hv⟩
    refine ⟨by simpa using hi, fun k hik hkn => ?_⟩
    have hkn' : k < n := by simpa using hkn
    simpa only [prefixTerms_length, hg k hkn', hg i hi] using hv k hik hkn'
theorem high_desc {n h p q : ℕ} (hp : p ∈ high n h) (hq : q ∈ high n h) (hpq : p < q) : term q < term p := by
  obtain ⟨hpv,hph⟩ := (mem_high _ _ _).mp hp
  obtain ⟨hqv,hqh⟩ := (mem_high _ _ _).mp hq
  have row := hpv.2 q hpq hqv.1
  have hqn := hqv.1
  have hc : (0:ℤ) < (n:ℤ)-q := by omega
  have hd : (0:ℤ) < (q:ℤ)-p := by omega
  have hneg := mul_pos hd (show (0:ℤ) < (term q:ℤ)-h by omega)
  have hx : (n:ℤ)-q + ((q:ℤ)-p) = (n:ℤ)-p := by ring
  have HH : (n:ℤ)-q > 0 := hc
  by_contra hn
  have he : (term p:ℤ) ≤ term q := by omega
  have hm := mul_le_mul_of_nonneg_left he hc.le
  nlinarith

theorem left_card_rank (s : Finset ℕ) (r : Fin s.card) :
    (s.filter (fun t => t < s.orderEmbOfFin rfl r)).card = r.val := by
  classical
  let f := s.orderEmbOfFin rfl
  have heq : s.filter (fun t => t < f r) = (Finset.Iio r).image f := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨ht, htr⟩
      let v := (s.orderIsoOfFin rfl).symm ⟨t,ht⟩
      have hfv : f v = t := by
        exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨t,ht⟩)
      exact ⟨v, (f.lt_iff_lt).mp (by simpa [hfv] using htr), hfv⟩
    · rintro ⟨v,hvr,rfl⟩
      exact ⟨s.orderEmbOfFin_mem rfl v, f.strictMono hvr⟩
  change (s.filter (fun t => t < f r)).card = _
  rw [heq, Finset.card_image_of_injective _ f.injective]
  simp
theorem fan_gap
    {n h : ℕ} (r : Fin (high n h).card) {q : ℕ}
    (hq : q ∈ high n h) (hpq : (high n h).orderEmbOfFin rfl r < q) :
    term q ≤ r.val + (q - (high n h).orderEmbOfFin rfl r) := by
  classical
  let p := (high n h).orderEmbOfFin rfl r
  have hp : p ∈ high n h := (high n h).orderEmbOfFin_mem rfl r
  obtain ⟨hpv,hph⟩ := (mem_high _ _ _).mp hp
  obtain ⟨hqv,hqh⟩ := (mem_high _ _ _).mp hq
  have hd := high_desc hp hq hpq
  have hsub : leftVisibleIndices (prefixTerms q) p (term q) ⊆
      (high n h).filter (fun t => t < p) := by
    intro t ht
    obtain ⟨htv,htp⟩ := (mem_leftVisibleIndices _ _ _ _).mp ht
    have htv' := (bridge q (term q) t).mp htv
    obtain ⟨hnv,hht⟩ := propagate htp hpq hqv.1 htv' hpv
      (by exact_mod_cast hd) (by exact_mod_cast hqh)
    exact Finset.mem_filter.mpr ⟨(mem_high _ _ _).mpr ⟨hnv,by omega⟩,htp⟩
  have hc := Finset.card_le_card hsub
  have hr := left_card_rank (high n h) r
  change ((high n h).filter (fun t => t < p)).card = r.val at hr
  have hcount := count_le_left_card_add (prefixTerms q) p (term q)
  have hself := count_nextHeight (prefixTerms q)
  change count (prefixTerms q) (term q) = term q at hself
  rw [prefixTerms_length, hself] at hcount
  omega
theorem trial_height {B i n h p : ℕ} (hin : i < n) (hpi : p < i)
    (hi : B ≤ term i) (hh : h + 2 * (n-i) ≤ B)
    (hv : V (fun k => (term k : ℤ)) n h p) :
    h + 2 * (n-p) ≤ term p := by
  have row := hv.2 i hpi hin
  have hd : (0:ℤ) < (n:ℤ)-i := by omega
  have hnp : (0:ℤ) ≤ (n:ℤ)-p := by omega
  have hiZ : (B:ℤ) ≤ term i := by exact_mod_cast hi
  have hhZ : (h:ℤ) + 2*((n:ℤ)-i) ≤ B := by
    rw [← Nat.cast_sub hin.le]
    exact_mod_cast hh
  have hmul := mul_le_mul_of_nonneg_left hiZ hnp
  have hmul' := mul_le_mul_of_nonneg_left hhZ hnp
  have he : (h:ℤ)+2*((n:ℤ)-p) ≤ term p := by nlinarith
  rw [← Nat.cast_sub (by omega : p ≤ n)] at he
  exact_mod_cast he

theorem rank_before (s : Finset ℕ) (i m : ℕ)
    (hc : m ≤ (s.filter (· < i)).card) (r : Fin s.card) (hr : r.val < m) :
    s.orderEmbOfFin rfl r < i := by
  classical
  by_contra hn
  have hsub : s.filter (· < i) ⊆ s.filter (· < s.orderEmbOfFin rfl r) := by
    intro x hx
    obtain ⟨hx,hxi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,by omega⟩
  have hcc := Finset.card_le_card hsub
  rw [left_card_rank s r] at hcc
  omega
theorem pair_bound
    (B i n : ℕ) (hB : 4 ≤ B) (hin : i < n) (hi : B ≤ term i)
    (hn : B ≤ term n) (hshort : 4*(n-i) ≤ B) :
    3^(B/2-(n-i)) ≤ n := by
  classical
  let h := B/2
  let d := n-i
  let k := h-d
  let s := high n h
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hh : h + 2*(n-i) ≤ B := by dsimp [h]; omega
  have hdh : d ≤ h := by dsimp [d,h]; omega
  have htrial : h < term n := by dsimp [h]; omega
  have hlo := lt_count_of_lt_nextHeight (prefixTerms n) (h := h) htrial
  have hcount := count_le_left_card_add (prefixTerms n) i h
  rw [prefixTerms_length] at hcount
  have hsub : leftVisibleIndices (prefixTerms n) i h ⊆ s.filter (· < i) := by
    intro p hp
    obtain ⟨hpv,hpi⟩ := (mem_leftVisibleIndices _ _ _ _).mp hp
    have hv := (bridge n h p).mp hpv
    have ht := trial_height hin hpi hi hh hv
    have hpn := hv.1
    exact Finset.mem_filter.mpr ⟨(mem_high _ _ _).mpr ⟨hv,by omega⟩,hpi⟩
  have hcard := Finset.card_le_card hsub
  have hkcard : k+1 ≤ (s.filter (· < i)).card := by dsimp [k,d] at *; omega
  have hks : k < s.card := by
    have hh := Finset.card_le_card (s.filter_subset (· < i))
    omega
  let f := s.orderEmbOfFin rfl
  have hfmem (r : Fin s.card) : f r ∈ high n h := s.orderEmbOfFin_mem rfl r
  have hfleft (r : Fin s.card) (hr : r.val ≤ k) : f r < i :=
    rank_before s i (k+1) hkcard r (by omega)
  have hfdist (r : Fin s.card) : 1 ≤ n-f r := by
    have hv := ((mem_high _ _ _).mp (hfmem r)).1.1
    omega
  have hstep (r : ℕ) (hr : r < k) :
      3*(n-f ⟨r+1,by omega⟩) ≤ n-f ⟨r,by omega⟩ := by
    have hlt : f ⟨r,by omega⟩ < f ⟨r+1,by omega⟩ := f.strictMono (by simp)
    have hgap := fan_gap (⟨r,by omega⟩ : Fin s.card)
      (hfmem ⟨r+1,by omega⟩) hlt
    have hheight := trial_height hin (hfleft ⟨r+1,by omega⟩ (by simp; omega)) hi hh
      ((mem_high _ _ _).mp (hfmem ⟨r+1,by omega⟩)).1
    have hnq := ((mem_high _ _ _).mp (hfmem ⟨r+1,by omega⟩)).1.1
    have hnp := ((mem_high _ _ _).mp (hfmem ⟨r,by omega⟩)).1.1
    change term (f ⟨r+1,by omega⟩) ≤ r + (f ⟨r+1,by omega⟩ - f ⟨r,by omega⟩) at hgap
    dsimp [k] at hr
    omega
  have hpow : ∀ r (hr : r ≤ k), 3^r * (n-f ⟨r,by omega⟩) ≤ n := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp only [pow_zero, one_mul]
      omega
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hs := hstep r (by omega)
      have hm := Nat.mul_le_mul_left (3^r) hs
      rw [pow_succ]
      nlinarith
  have hlast := hpow k le_rfl
  have hdist := hfdist ⟨k,hks⟩
  have hm := Nat.mul_le_mul_left (3^k) hdist
  simpa only [Nat.mul_one] using hm.trans hlast
end A400New

namespace LayerCountingTrial
open scoped BigOperators

private theorem mul_card_le_of_separated (s : Finset ℕ) (N B : ℕ)
    (hN : ∀ i ∈ s, i < N)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → B < 4 * (j - i)) :
    B * s.card ≤ B + 4 * N := by
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hmem (r : Fin s.card) : e r ∈ s := s.orderEmbOfFin_mem rfl r
  have hrank : ∀ r (hr : r < s.card), B * r ≤ 4 * e ⟨r, hr⟩ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      have hr' : r < s.card := by omega
      have hij : e ⟨r, hr'⟩ < e ⟨r + 1, hr⟩ := e.strictMono (by simp)
      have hs := hsep _ (hmem ⟨r, hr'⟩) _ (hmem ⟨r + 1, hr⟩) hij
      have hi := ih hr'
      have hdiff : e ⟨r, hr'⟩ + (e ⟨r + 1, hr⟩ - e ⟨r, hr'⟩) =
          e ⟨r + 1, hr⟩ := Nat.add_sub_of_le hij.le
      exact (calc
        B * (r + 1) = B * r + B := by rw [Nat.mul_add]; simp
        _ ≤ 4 * e ⟨r, hr'⟩ + B := Nat.add_le_add_right hi B
        _ < 4 * e ⟨r, hr'⟩ + 4 * (e ⟨r + 1, hr⟩ - e ⟨r, hr'⟩) :=
          Nat.add_lt_add_left hs _
        _ = 4 * e ⟨r + 1, hr⟩ := by omega).le
  by_cases hs : s.card = 0
  · simp [hs]
  have hl : s.card - 1 < s.card := by omega
  have hlast := hrank (s.card - 1) hl
  have hlastN := hN _ (hmem ⟨s.card - 1, hl⟩)
  have hcore : B * (s.card - 1) ≤ 4 * N := by omega
  calc
    B * s.card = B * (s.card - 1) + B := by
      conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
      rw [Nat.mul_add]
      simp
    _ ≤ 4 * N + B := Nat.add_le_add_right hcore B
    _ = B + 4 * N := Nat.add_comm _ _

private theorem threshold_mul_card_bound (f : ℕ → ℕ)
    (hpair : ∀ B i j, 4 ≤ B → i < j → B ≤ f i → B ≤ f j →
      4 * (j - i) ≤ B → 3 ^ (B / 2 - (j - i)) ≤ j)
    (N L B : ℕ) (hL : L = Nat.log 3 N)
    (hB : 4 * (L + 1) + 1 ≤ B) :
    B * ((Finset.range N).filter (fun i => B ≤ f i)).card ≤ B + 4 * N := by
  classical
  apply mul_card_le_of_separated _ N B
  · intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · intro i hi j hj hij
    obtain ⟨hiN, hiB⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjN, hjB⟩ := Finset.mem_filter.mp hj
    by_contra hnot
    have hshort : 4 * (j - i) ≤ B := by omega
    have hfour : 4 ≤ B := by omega
    have hp := hpair B i j hfour hij hiB hjB hshort
    have hexp : L + 1 ≤ B / 2 - (j - i) := by omega
    have hpow : 3 ^ (L + 1) ≤ 3 ^ (B / 2 - (j - i)) := by
      exact Nat.pow_le_pow_right (by omega) hexp
    have hlog : N < 3 ^ (L + 1) := by
      subst L
      simpa only [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by omega : 1 < 3) N
    have hNj : N < j := hlog.trans_le (hpow.trans hp)
    have hjlt : j < N := Finset.mem_range.mp hjN
    exact (Nat.not_lt_of_ge hNj.le) hjlt

private theorem twice_geometric_sum_eq (b K : ℕ) :
    b + 2 * (∑ k ∈ Finset.range K, b * 3 ^ k) = b * 3 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    rw [show b * 3 ^ (K + 1) = 3 * (b * 3 ^ K) by ring]
    omega

private theorem weighted_geometric_cover (b K x : ℕ)
    (hx : x < b * 3 ^ K) :
    x ≤ b + ∑ k ∈ Finset.range K,
      if b * 3 ^ k ≤ x then 2 * (b * 3 ^ k) else 0 := by
  induction K with
  | zero => simpa using (show x ≤ b by simpa using hx.le)
  | succ K ih =>
    rw [Finset.sum_range_succ]
    by_cases hlow : x < b * 3 ^ K
    · have hih := ih hlow
      split <;> omega
    · have hthreshold : b * 3 ^ K ≤ x := by omega
      have hall (k : ℕ) (hk : k ∈ Finset.range K) : b * 3 ^ k ≤ x := by
        have hkK : k ≤ K := (Finset.mem_range.mp hk).le
        have hpow : 3 ^ k ≤ 3 ^ K := Nat.pow_le_pow_right (by omega) hkK
        exact (Nat.mul_le_mul_left b hpow).trans hthreshold
      have hsum : (∑ k ∈ Finset.range K,
          if b * 3 ^ k ≤ x then 2 * (b * 3 ^ k) else 0) =
          ∑ k ∈ Finset.range K, 2 * (b * 3 ^ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [hall k hk]
      rw [hsum]
      simp only [hthreshold, ↓reduceIte]
      have hgeom := twice_geometric_sum_eq b K
      have hnext : b * 3 ^ (K + 1) = 3 * (b * 3 ^ K) := by ring
      rw [hnext] at hx
      have hsum2 : (∑ k ∈ Finset.range K, 2 * (b * 3 ^ k)) =
          2 * (∑ k ∈ Finset.range K, b * 3 ^ k) := by
        rw [Finset.mul_sum]
      rw [hsum2]
      omega

private theorem twice_geometric_sum_le (b K : ℕ) :
    2 * (∑ k ∈ Finset.range K, b * 3 ^ k) ≤ b * 3 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    rw [show b * 3 ^ (K + 1) = 3 * (b * 3 ^ K) by ring]
    omega

/-- A generic layer-counting consequence of the close-pair contract. -/
theorem sum_le_of_pair_contract (f : ℕ → ℕ) (hf : ∀ i, f i ≤ i)
    (hpair : ∀ B i j, 4 ≤ B → i < j → B ≤ f i → B ≤ f j →
      4 * (j - i) ≤ B → 3 ^ (B / 2 - (j - i)) ≤ j)
    (N : ℕ) :
    (∑ i ∈ Finset.range N, f i) ≤ 100 * N * (Nat.log 3 N + 2) := by
  classical
  by_cases hN : N = 0
  · subst N
    simp
  let L := Nat.log 3 N
  let b := 4 * (L + 1) + 1
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hlog : N < 3 ^ (L + 1) := by
    dsimp [L]
    simpa only [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by omega : 1 < 3) N
  have hcover (i : ℕ) (hi : i ∈ Finset.range N) :
      f i ≤ b + ∑ k ∈ Finset.range (L + 1),
        if b * 3 ^ k ≤ f i then 2 * (b * 3 ^ k) else 0 := by
    apply weighted_geometric_cover b (L + 1) (f i)
    have hfi : f i < N := (hf i).trans_lt (Finset.mem_range.mp hi)
    have hmul : 3 ^ (L + 1) ≤ b * 3 ^ (L + 1) := by
      exact Nat.le_mul_of_pos_left _ hb
    omega
  have hlayer :
      (∑ i ∈ Finset.range N, f i) ≤
        N * b + ∑ k ∈ Finset.range (L + 1), 2 * (b * 3 ^ k + 4 * N) := by
    calc
      (∑ i ∈ Finset.range N, f i) ≤
          ∑ i ∈ Finset.range N, (b + ∑ k ∈ Finset.range (L + 1),
            if b * 3 ^ k ≤ f i then 2 * (b * 3 ^ k) else 0) := by
              exact Finset.sum_le_sum (fun i hi => hcover i hi)
      _ = N * b + ∑ k ∈ Finset.range (L + 1),
          ∑ i ∈ Finset.range N,
            if b * 3 ^ k ≤ f i then 2 * (b * 3 ^ k) else 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_comm]
              simp
      _ ≤ N * b + ∑ k ∈ Finset.range (L + 1), 2 * (b * 3 ^ k + 4 * N) := by
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro k hk
        let B := b * 3 ^ k
        have hB : 4 * (L + 1) + 1 ≤ B := by
          dsimp [B, b]
          have hp : 1 ≤ 3 ^ k := by
            have hp0 : 0 < 3 ^ k := by positivity
            omega
          nlinarith
        have hc := threshold_mul_card_bound f hpair N L B rfl hB
        have heq : (∑ i ∈ Finset.range N,
              if b * 3 ^ k ≤ f i then 2 * (b * 3 ^ k) else 0) =
            2 * B * ((Finset.range N).filter (fun i => B ≤ f i)).card := by
          dsimp [B]
          rw [← Finset.sum_filter]
          simp [Nat.mul_comm, Nat.mul_assoc]
        rw [heq]
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hc
  have hgeom := twice_geometric_sum_le b (L + 1)
  have hpowlog : 3 ^ L ≤ N := by
    dsimp [L]
    exact Nat.pow_log_le_self 3 hN
  have hpow : b * 3 ^ (L + 1) ≤ 3 * b * N := by
    rw [show 3 ^ (L + 1) = 3 * 3 ^ L by ring]
    nlinarith
  have hsimplify :
      N * b + ∑ k ∈ Finset.range (L + 1), 2 * (b * 3 ^ k + 4 * N) ≤
        N * b + 3 * b * N + 8 * N * (L + 1) := by
    have hsplit : (∑ k ∈ Finset.range (L + 1), 2 * (b * 3 ^ k + 4 * N)) =
        (∑ k ∈ Finset.range (L + 1), 2 * (b * 3 ^ k)) +
          ∑ _k ∈ Finset.range (L + 1), 8 * N := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hsplit]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgeom' : (∑ k ∈ Finset.range (L + 1), 2 * (b * 3 ^ k)) ≤ 3 * b * N := by
      rw [← Finset.mul_sum]
      exact hgeom.trans hpow
    nlinarith
  calc
    (∑ i ∈ Finset.range N, f i) ≤ N * b + 3 * b * N + 8 * N * (L + 1) :=
      hlayer.trans hsimplify
    _ ≤ 100 * N * (Nat.log 3 N + 2) := by
      dsimp [b, L]
      nlinarith

end LayerCountingTrial

namespace A400New
open Candidates.A400000GreedyVisibility

/-- Unconditional logarithmic mean-height bound for the actual canonical
least-trial sequence. `Nat.log 3 N` is the natural-number logarithm to base three.
This includes the empty prefix and uses no computational sequence data. -/
theorem term_partialSum_log_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, term i) ≤ 100 * N * (Nat.log 3 N + 2) := by
  exact LayerCountingTrial.sum_le_of_pair_contract term term_le_index pair_bound N

end A400New

#print axioms A400NewGeom.propagate
#print axioms A400New.fan_gap
#print axioms A400New.pair_bound
#print axioms A400New.term_partialSum_log_bound
