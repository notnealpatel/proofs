module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000ClearanceGeometry

/-- Signed clearance; the coefficients at `(i,t,j)` are
`(j-t, -(j-i), t-i)`. All horizontal arithmetic is in integers. -/
def clearance (y : ℤ → ℤ) (i t j : ℤ) : ℤ :=
  (j - t) * y i - (j - i) * y t + (t - i) * y j

/-- Every weakly visible pair of interior points has clearance in both orientations. -/
def Full (a : ℤ) (y : ℤ → ℤ) : Prop :=
  ∀ i j, 0 < i → i < j → j < a →
    (∀ t, i < t → t < j → 0 ≤ clearance y i t j) →
    ∀ t, i < t → t < j → max (t - i) (j - t) ≤ clearance y i t j

/-- Attachment from a root at zero, without changing the child ordinates. -/
def Attached (a H : ℤ) (y : ℤ → ℤ) : Prop :=
  ∀ d, 0 < d → d < a →
    (∀ t, 0 < t → t < d → 0 ≤ (d-t)*H-d*y t+t*y d) →
    ∀ t, 0 < t → t < d → max t (d-t) ≤ (d-t)*H-d*y t+t*y d

/-- Three equal children separated by two equal peaks. Values outside the
open interval are immaterial. -/
def ternary (a H : ℤ) (y : ℤ → ℤ) (d : ℤ) : ℤ :=
  if d < a then y d else if d = a then H else
  if d < 2*a then y (d-a) else if d = 2*a then H else y (d-2*a)

/-- The geometric profile has one-based positions, with excluded boundaries
zero and `3^k`. -/
def profile (h : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0 => fun _ => 0
  | k+1 => ternary ((3 : ℤ)^k) (h (k+1)) (profile h k)

/-- The literal recursive word. -/
def word (h : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | k+1 => word h k ++ [h (k+1)] ++ word h k ++ [h (k+1)] ++ word h k

@[simp] theorem word_length (h : ℕ → ℤ) (k : ℕ) :
    (word h k).length + 1 = 3^k := by
  induction k with
  | zero => simp [word]
  | succ k ih => simp only [word, List.length_append, List.length_singleton, pow_succ]; omega

private theorem getD_ternary (l : List ℤ) (H : ℤ) (y : ℤ → ℤ)
    (hy : ∀ n, n < l.length → l.getD n 0 = y ((n : ℤ)+1))
    (n : ℕ) (hn : n < 3 * (l.length+1)-1) :
    (l ++ [H] ++ l ++ [H] ++ l).getD n 0 =
      ternary ((l.length : ℤ)+1) H y ((n : ℤ)+1) := by
  have heq : l ++ [H] ++ l ++ [H] ++ l = l ++ H :: (l ++ H :: l) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [heq]
  by_cases h₁ : n < l.length
  · rw [List.getD_append _ _ _ _ h₁, hy n h₁]
    simp [ternary, show (n : ℤ)+1 < (l.length : ℤ)+1 by omega]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    by_cases h₂ : n = l.length
    · subst n
      simp [ternary]
    · obtain ⟨m, hm⟩ : ∃ m, n-l.length = m+1 := ⟨n-l.length-1, by omega⟩
      rw [hm, List.getD_cons_succ]
      by_cases h₃ : m < l.length
      · rw [List.getD_append _ _ _ _ h₃, hy m h₃]
        have hc : (n : ℤ)+1-((l.length : ℤ)+1) = (m : ℤ)+1 := by omega
        simp [ternary, show ¬(n : ℤ)+1 < (l.length : ℤ)+1 by omega,
          show (n : ℤ)+1 ≠ (l.length : ℤ)+1 by omega,
          show (n : ℤ)+1 < 2*((l.length : ℤ)+1) by omega, hc]
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        by_cases h₄ : m = l.length
        · have hc : (n : ℤ)+1 = 2*((l.length : ℤ)+1) := by omega
          simp [h₄, ternary, hc, show ¬2*((l.length : ℤ)+1) < (l.length : ℤ)+1 by omega,
            show 2*((l.length : ℤ)+1) ≠ (l.length : ℤ)+1 by omega]
        · obtain ⟨q, hq⟩ : ∃ q, m-l.length = q+1 := ⟨m-l.length-1, by omega⟩
          rw [hq, List.getD_cons_succ, hy q (by omega)]
          have hc : (n : ℤ)+1-2*((l.length : ℤ)+1) = (q : ℤ)+1 := by omega
          simp [ternary, show ¬(n : ℤ)+1 < (l.length : ℤ)+1 by omega,
            show (n : ℤ)+1 ≠ (l.length : ℤ)+1 by omega,
            show ¬(n : ℤ)+1 < 2*((l.length : ℤ)+1) by omega,
            show (n : ℤ)+1 ≠ 2*((l.length : ℤ)+1) by omega, hc]

/-- The one-based profile is exactly the lookup in the literal recursive word. -/
theorem word_getD (h : ℕ → ℤ) (k n : ℕ) (hn : n < (word h k).length) :
    (word h k).getD n 0 = profile h k ((n : ℤ)+1) := by
  induction k generalizing n with
  | zero => simp [word] at hn
  | succ k ih =>
    have hlen := word_length h k
    have hz : ((word h k).length : ℤ)+1 = (3 : ℤ)^k := by exact_mod_cast hlen
    have hb : n < 3*((word h k).length+1)-1 := by
      simp only [word, List.length_append, List.length_singleton] at hn
      omega
    simpa only [word, profile, hz] using getD_ternary (word h k) (h (k+1))
      (profile h k) (fun n hn => ih n hn) n hb

/-- Positive gaps are required only between levels that actually occur. -/
def PositiveGaps (h : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ k → 1 ≤ h r - h (r-1)

/-- Adjacent positive gaps decrease with the level. -/
def DecreasingGaps (h : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r < k → h (r+1) - h r ≤ h r - h (r-1)

private theorem levels_le (h : ℕ → ℤ) (k : ℕ) (hg : PositiveGaps h k)
    (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ k) : h r ≤ h s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases he : r = s+1
    · subst r; exact le_rfl
    · have hi := ih (by omega) (by omega)
      have hg' := hg (s+1) (by omega) hs
      simp only [Nat.add_sub_cancel] at hg'
      omega

/-- Every interior ordinate is at most the top height. -/
theorem profile_upper (h : ℕ → ℤ) (k : ℕ) (hg : PositiveGaps h k)
    (d : ℤ) (hd : 0 < d) (hda : d < (3 : ℤ)^k) :
    profile h k d ≤ h k := by
  induction k generalizing d with
  | zero => norm_num at hda; omega
  | succ k ih =>
    have ha : 0 < (3 : ℤ)^k := by positivity
    rw [pow_succ] at hda
    by_cases hk : k = 0
    · subst k
      simp only [profile, pow_zero, ternary]
      split_ifs <;> omega
    · have hs : h k ≤ h (k+1) := levels_le h (k+1) hg k (k+1)
        (by omega) (by omega) (by omega)
      have hgk : PositiveGaps h k := fun r hr hrk => hg r hr (by omega)
      simp only [profile, ternary]
      split_ifs with h₁ h₂ h₃ h₄
      · exact (ih hgk d hd h₁).trans hs
      · exact le_rfl
      · exact (ih hgk (d-(3:ℤ)^k) (by omega) (by omega)).trans hs
      · exact le_rfl
      · exact (ih hgk (d-2*(3:ℤ)^k) (by omega) (by omega)).trans hs

private theorem root_clearance_lower (H B Y d t : ℤ)
    (hH : B+1 ≤ H) (hY : Y ≤ B-1) (ht : 0 < t) (htd : t < d) :
    max t (d-t) ≤ (d-t)*H-d*Y+t*B := by
  have h₁ := mul_nonneg (show 0 ≤ d-t by omega) (show 0 ≤ H-B-1 by omega)
  have h₂ := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ B-Y-1 by omega)
  apply max_le <;> nlinarith

/-- A first-principles attachment gluing lemma. Its obstruction hypothesis is
proved from the level gaps below, rather than assumed in the final theorem. -/
private theorem ternary_attached (a H B : ℤ) (y : ℤ → ℤ)
    (ha : 0 < a) (hH : B+1 ≤ H)
    (hy : ∀ z, 0 < z → z < a → y z ≤ B-1)
    (hfirst : Attached a H y)
    (hblock : ∀ z, 0 < z → z < a → z*(H-B)-a*(B-y z) < 0) :
    Attached (3*a) H (ternary a B y) := by
  intro d hd hda hv t ht htd
  by_cases h₁ : d < a
  · have hf := hfirst d hd h₁
    have he : ∀ z, 0 < z → z < d → ternary a B y z = y z := by
      intro z hz hzd; simp [ternary, show z < a by omega]
    have hde : ternary a B y d = y d := by simp [ternary, h₁]
    simpa only [he t ht htd, hde] using hf
      (fun z hz hzd => by simpa only [he z hz hzd, hde] using hv z hz hzd) t ht htd
  · by_cases h₂ : d = a
    · subst d
      have hde : ternary a B y a = B := by simp [ternary]
      have hte : ternary a B y t = y t := by simp [ternary, htd]
      rw [hde, hte]
      exact root_clearance_lower H B (y t) a t hH (hy t ht htd) ht htd
    · by_cases h₃ : d < 2*a
      · have hz : 0 < d-a := by omega
        have hza : d-a < a := by omega
        have hb := hblock (d-a) hz hza
        have hv' := hv a ha (by omega)
        have hpe : ternary a B y a = B := by simp [ternary]
        have hde : ternary a B y d = y (d-a) := by simp [ternary, h₁, h₂, h₃]
        rw [hpe, hde] at hv'
        nlinarith
      · by_cases h₄ : d = 2*a
        · subst d
          have hde : ternary a B y (2*a) = B := by
            simp [ternary, show ¬2*a < a by omega, show 2*a ≠ a by omega]
          rw [hde]
          by_cases hta : t = a
          · subst t
            have hte : ternary a B y a = B := by simp [ternary]
            rw [hte]
            have hm := mul_nonneg (le_of_lt ha) (show 0 ≤ H-B-1 by omega)
            simp only [show 2*a-a = a by ring, max_self]
            nlinarith
          · have hut : ternary a B y t ≤ B-1 := by
              by_cases ht₁ : t < a
              · simpa [ternary, ht₁] using hy t ht ht₁
              · have ht₂ : a < t := by omega
                simpa [ternary, ht₁, hta, htd] using hy (t-a) (by omega) (by omega)
            exact root_clearance_lower H B (ternary a B y t) (2*a) t hH hut ht htd
        · have hz : 0 < d-2*a := by omega
          have hza : d-2*a < a := by omega
          have hb := hblock (d-2*a) hz hza
          have hu := hy (d-2*a) hz hza
          have hv' := hv (2*a) (by omega) (by omega)
          have hpe : ternary a B y (2*a) = B := by
            simp [ternary, show ¬2*a < a by omega, show 2*a ≠ a by omega]
          have hde : ternary a B y d = y (d-2*a) := by simp [ternary, h₁, h₂, h₃, h₄]
          rw [hpe, hde] at hv'
          have hm := mul_nonneg (le_of_lt ha) (show 0 ≤ B-y (d-2*a) by omega)
          nlinarith

private theorem attachment_block (a H B Y p z g : ℤ)
    (ha : 0 < a) (hp : a ≤ p) (_ : 0 < z) (hza : z < a)
    (hδ : 0 ≤ H-B) (hg : 1 ≤ g) (htail : 2*(H-B) < 3*g)
    (hdrop : g ≤ B-Y) (hnear : 3*z ≤ 2*a ∨ 2*g ≤ B-Y) :
    z*(H-B)-p*(B-Y) < 0 := by
  have hd : 0 ≤ B-Y := by omega
  have hm₁ := mul_le_mul_of_nonneg_right hp hd
  have hm₂ := mul_le_mul_of_nonneg_left hdrop (le_of_lt ha)
  rcases hnear with hn | hn
  · have hm₃ := mul_le_mul_of_nonneg_right hn hδ
    have hm₄ := mul_lt_mul_of_pos_left htail ha
    nlinarith
  · have hm₃ := mul_le_mul_of_nonneg_right (le_of_lt hza) hδ
    have hm₄ := mul_le_mul_of_nonneg_left hn (le_of_lt ha)
    have hm₅ := mul_pos ha (show 0 < g by omega)
    have hm₆ := mul_lt_mul_of_pos_left htail ha
    nlinarith

private theorem profile_drop (h : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hg : PositiveGaps h (k+1)) (hm : DecreasingGaps h (k+1))
    (z : ℤ) (hz : 0 < z) (hza : z < (3 : ℤ)^k) :
    h (k+1)-h k ≤ h (k+1)-profile h k z ∧
      (3*z ≤ 2*(3:ℤ)^k ∨
        2*(h (k+1)-h k) ≤ h (k+1)-profile h k z) := by
  have hgk : PositiveGaps h k := fun r hr hrk => hg r hr (by omega)
  have hu := profile_upper h k hgk z hz hza
  refine ⟨by omega, ?_⟩
  by_cases hn : 3*z ≤ 2*(3:ℤ)^k
  · exact Or.inl hn
  · right
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    have hb : 0 < (3 : ℤ)^m := by positivity
    have hzlow : 2*(3:ℤ)^m < z := by rw [pow_succ] at hn; omega
    have hzhigh : z-2*(3:ℤ)^m < (3:ℤ)^m := by rw [pow_succ] at hza; omega
    have he : profile h (m+1) z = profile h m (z-2*(3:ℤ)^m) := by
      simp [profile, ternary, show ¬z < (3:ℤ)^m by omega,
        show z ≠ (3:ℤ)^m by omega, show ¬z < 2*(3:ℤ)^m by omega,
        show z ≠ 2*(3:ℤ)^m by omega]
    by_cases hm0 : m = 0
    · subst m; norm_num at hzhigh hzlow; omega
    · have hum := profile_upper h m
        (fun r hr hrm => hg r hr (by omega)) (z-2*(3:ℤ)^m) (by omega) hzhigh
      have hmono := hm (m+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hmono
      rw [he]
      omega

/-- An arbitrary integral root satisfying the strict tail inequalities has full
attachment clearance. The `+1` hypothesis is essential at the equal peaks. -/
theorem profile_attached (h : ℕ → ℤ) (R : ℕ) (H : ℤ)
    (hg : PositiveGaps h R) (hm : DecreasingGaps h R)
    (hH : h R+1 ≤ H)
    (htail : ∀ r, 2 ≤ r → r ≤ R → 2*(H-h r) < 3*(h r-h (r-1))) :
    Attached ((3:ℤ)^R) H (profile h R) := by
  induction R with
  | zero => intro d hd hda; norm_num at hda; omega
  | succ k ih =>
    have ha : 0 < (3:ℤ)^k := by positivity
    have hgk : PositiveGaps h k := fun r hr hrk => hg r hr (by omega)
    have hmk : DecreasingGaps h k := fun r hr hrk => hm r hr (by omega)
    have hy : ∀ z, 0 < z → z < (3:ℤ)^k → profile h k z ≤ h (k+1)-1 := by
      intro z hz hza
      by_cases hk : k = 0
      · subst k; norm_num at hza; omega
      · have hu := profile_upper h k hgk z hz hza
        have hs := hg (k+1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        omega
    have hf : Attached ((3:ℤ)^k) H (profile h k) := by
      by_cases hk : k = 0
      · subst k; intro d hd hda; norm_num at hda; omega
      · apply ih hgk hmk
        · have hs := levels_le h (k+1) hg k (k+1) (by omega) (by omega) (by omega)
          omega
        · exact fun r hr hrk => htail r hr (by omega)
    have hb : ∀ z, 0 < z → z < (3:ℤ)^k →
        z*(H-h (k+1))-(3:ℤ)^k*(h (k+1)-profile h k z) < 0 := by
      intro z hz hza
      by_cases hk : k = 0
      · subst k; norm_num at hza; omega
      · have hs := hg (k+1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        have ht := htail (k+1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at ht
        obtain ⟨hd, hn⟩ := profile_drop h k (by omega) hg hm z hz hza
        exact attachment_block ((3:ℤ)^k) H (h (k+1)) (profile h k z)
          ((3:ℤ)^k) z (h (k+1)-h k) ha le_rfl hz hza (by omega) hs ht hd hn
    simpa only [profile, pow_succ, mul_comm (3:ℤ)] using
      ternary_attached ((3:ℤ)^k) H (h (k+1)) (profile h k) ha hH hy hf hb

-- Coefficients at the ordered variables (y i, y t, y j) are
-- (j-t, -(j-i), t-i), with right-hand side zero for visibility.
-- The attached row at (H, y t, y d) is (d-t, -d, t).
lemma clearance_translate (f y : ℤ → ℤ) (s i t j : ℤ)
    (hi : f (s+i) = y i) (ht : f (s+t) = y t) (hj : f (s+j) = y j) :
    clearance f (s+i) (s+t) (s+j) = clearance y i t j := by
  simp only [clearance, hi, ht, hj]
  ring

lemma clearance_reflect (f y : ℤ → ℤ) (s i t j : ℤ)
    (hi : f (s-i) = y i) (ht : f (s-t) = y t) (hj : f (s-j) = y j) :
    clearance f (s-j) (s-t) (s-i) = clearance y i t j := by
  simp only [clearance, hi, ht, hj]
  ring

lemma clearance_attached_right (f y : ℤ → ℤ) (H s t d : ℤ)
    (hs : f s = H) (ht : f (s+t) = y t) (hd : f (s+d) = y d) :
    clearance f s (s+t) (s+d) = (d-t)*H-d*y t+t*y d := by
  simp only [clearance, hs, ht, hd]
  ring

lemma clearance_attached_left (f y : ℤ → ℤ) (H s t d : ℤ)
    (hs : f s = H) (ht : f (s-t) = y t) (hd : f (s-d) = y d) :
    clearance f (s-d) (s-t) s = (d-t)*H-d*y t+t*y d := by
  simp only [clearance, hs, ht, hd]
  ring

lemma full_translate (a s : ℤ) (f y : ℤ → ℤ) (hy : Full a y)
    (heq : ∀ d, 0 < d → d < a → f (s+d) = y d)
    (i j : ℤ) (hi : s < i) (hij : i < j) (hj : j < s+a)
    (hv : ∀ t, i < t → t < j → 0 ≤ clearance f i t j) :
    ∀ t, i < t → t < j → max (t-i) (j-t) ≤ clearance f i t j := by
  have row (t : ℤ) (hit : i < t) (htj : t < j) :
      clearance f i t j = clearance y (i-s) (t-s) (j-s) := by
    convert clearance_translate f y s (i-s) (t-s) (j-s)
      (heq _ (by omega) (by omega)) (heq _ (by omega) (by omega))
      (heq _ (by omega) (by omega)) using 1
    congr 1 <;> ring
  have hh := hy (i-s) (j-s) (by omega) (by omega) (by omega)
    (fun t ht htj => by
      have h := hv (s+t) (by omega) (by omega)
      rw [row (s+t) (by omega) (by omega)] at h
      convert h using 1
      congr 1
      ring)
  intro t hit htj
  rw [row t hit htj]
  convert hh (t-s) (by omega) (by omega) using 1 <;> (congr 1 <;> omega)

lemma attached_right (a H s : ℤ) (f y : ℤ → ℤ) (hy : Attached a H y)
    (hs : f s = H) (heq : ∀ d, 0 < d → d < a → f (s+d) = y d)
    (j : ℤ) (hj : s < j) (hja : j < s+a)
    (hv : ∀ t, s < t → t < j → 0 ≤ clearance f s t j) :
    ∀ t, s < t → t < j → max (t-s) (j-t) ≤ clearance f s t j := by
  have row (t : ℤ) (ht : s < t) (htj : t < j) :
      clearance f s t j = (j-s-(t-s))*H-(j-s)*y (t-s)+(t-s)*y (j-s) := by
    convert clearance_attached_right f y H s (t-s) (j-s) hs
      (heq _ (by omega) (by omega)) (heq _ (by omega) (by omega)) using 1
    congr 1 <;> ring
  have hh := hy (j-s) (by omega) (by omega) (fun t ht htj => by
    have h := hv (s+t) (by omega) (by omega)
    rw [row (s+t) (by omega) (by omega)] at h
    convert h using 1
    congr 1 <;> ring)
  intro t ht htj
  rw [row t ht htj]
  convert hh (t-s) (by omega) (by omega) using 1
  congr 1
  omega

lemma attached_left (a H s : ℤ) (f y : ℤ → ℤ) (hy : Attached a H y)
    (hs : f s = H) (heq : ∀ d, 0 < d → d < a → f (s-d) = y d)
    (i : ℤ) (hi : s-a < i) (his : i < s)
    (hv : ∀ t, i < t → t < s → 0 ≤ clearance f i t s) :
    ∀ t, i < t → t < s → max (t-i) (s-t) ≤ clearance f i t s := by
  have row (t : ℤ) (ht : i < t) (hts : t < s) :
      clearance f i t s = (s-i-(s-t))*H-(s-i)*y (s-t)+(s-t)*y (s-i) := by
    convert clearance_attached_left f y H s (s-t) (s-i) hs
      (heq _ (by omega) (by omega)) (heq _ (by omega) (by omega)) using 1
    congr 1 <;> ring
  have hh := hy (s-i) (by omega) (by omega) (fun t ht hti => by
    have h := hv (s-t) (by omega) (by omega)
    rw [row (s-t) (by omega) (by omega)] at h
    convert h using 1
    congr 1 <;> ring)
  intro t ht hts
  rw [row t ht hts]
  have h := hh (s-t) (by omega) (by omega)
  convert h using 1
  · rw [max_comm]
    congr 1
    ring

/-- A clear interval crossing a peak has peak-height endpoints. This uses
    only upper bounds, not the child clearance hypotheses. -/
lemma crossing_peak (f : ℤ → ℤ) (H i p j : ℤ)
    (hip : i < p) (hpj : p < j) (hi : f i ≤ H) (hj : f j ≤ H)
    (hp : f p = H) (hv : 0 ≤ clearance f i p j) : f i = H ∧ f j = H := by
  unfold clearance at hv
  rw [hp] at hv
  have hleft := mul_nonneg (show 0 ≤ j-p by omega) (sub_nonneg.mpr hi)
  have hright := mul_nonneg (show 0 ≤ p-i by omega) (sub_nonneg.mpr hj)
  constructor <;> nlinarith

lemma ternary_child (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (s : ℤ) (hs : s = 0 ∨ s = a ∨ s = 2*a)
    (d : ℤ) (hd : 0 < d) (hda : d < a) :
    ternary a H y (s+d) = y d := by
  rcases hs with hs | hs | hs <;> subst s
  · simp [ternary, hda]
  · simp [ternary, show ¬ a+d < a by omega, show a+d ≠ a by omega,
      show a+d < 2*a by omega]
  · simp [ternary, show ¬ 2*a+d < a by omega, show 2*a+d ≠ a by omega,
      show ¬ 2*a+d < 2*a by omega, show 2*a+d ≠ 2*a by omega]

lemma ternary_peak (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (p : ℤ) (hp : p = a ∨ p = 2*a) : ternary a H y p = H := by
  rcases hp with rfl | rfl
  · simp [ternary]
  · simp [ternary, show ¬ 2*a < a by omega, show 2*a ≠ a by omega]

lemma ternary_low (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (hupper : ∀ d, 0 < d → d < a → y d ≤ H-1)
    (d : ℤ) (hd : 0 < d) (hd3 : d < 3*a) (hn1 : d ≠ a) (hn2 : d ≠ 2*a) :
    ternary a H y d ≤ H-1 := by
  by_cases h1 : d < a
  · simpa only [ternary, ite_eq_left h1] using hupper d hd h1
  by_cases h2 : d < 2*a
  · simpa only [ternary, ite_eq_right h1, ite_eq_right hn1, ite_eq_left h2] using
      hupper (d-a) (by omega) (by omega)
  · simpa only [ternary, ite_eq_right h1, ite_eq_right hn1, ite_eq_right h2, ite_eq_right hn2] using
      hupper (d-2*a) (by omega) (by omega)

lemma ternary_le_peak (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (hupper : ∀ d, 0 < d → d < a → y d ≤ H-1)
    (d : ℤ) (hd : 0 < d) (hd3 : d < 3*a) : ternary a H y d ≤ H := by
  by_cases h1 : d = a
  · rw [ternary_peak a H y ha d (Or.inl h1)]
  by_cases h2 : d = 2*a
  · rw [ternary_peak a H y ha d (Or.inr h2)]
  have := ternary_low a H y ha hupper d hd hd3 h1 h2
  omega

lemma ternary_top_only (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (hupper : ∀ d, 0 < d → d < a → y d ≤ H-1)
    (d : ℤ) (hd : 0 < d) (hd3 : d < 3*a)
    (heq : ternary a H y d = H) : d = a ∨ d = 2*a := by
  by_contra hn
  have := ternary_low a H y ha hupper d hd hd3 (by tauto) (by tauto)
  omega

lemma ternary_left_child (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (hpal : ∀ d, 0 < d → d < a → y (a-d) = y d)
    (s : ℤ) (hs : s = a ∨ s = 2*a ∨ s = 3*a)
    (d : ℤ) (hd : 0 < d) (hda : d < a) :
    ternary a H y (s-d) = y d := by
  have hs' : s-a = 0 ∨ s-a = a ∨ s-a = 2*a := by omega
  have h := ternary_child a H y ha (s-a) hs' (a-d) (by omega) (by omega)
  have he : s-a+(a-d) = s-d := by ring
  rw [he, hpal d hd hda] at h
  exact h

lemma ternary_palindrome (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (hpal : ∀ d, 0 < d → d < a → y (a-d) = y d) :
    ∀ d, 0 < d → d < 3*a → ternary a H y (3*a-d) = ternary a H y d := by
  intro d hd hd3
  by_cases h1 : d = a
  · subst d
    have he : 3*a-a = 2*a := by ring
    rw [he, ternary_peak a H y ha (2*a) (Or.inr rfl),
      ternary_peak a H y ha a (Or.inl rfl)]
  by_cases h2 : d = 2*a
  · subst d
    have he : 3*a-2*a = a := by ring
    rw [he, ternary_peak a H y ha a (Or.inl rfl),
      ternary_peak a H y ha (2*a) (Or.inr rfl)]
  obtain ⟨s, hs, hr, hra⟩ : ∃ s : ℤ, (s = 0 ∨ s = a ∨ s = 2*a) ∧
      0 < d-s ∧ d-s < a := by
    by_cases h : d < a
    · exact ⟨0, Or.inl rfl, by omega, by omega⟩
    by_cases h' : d < 2*a
    · exact ⟨a, Or.inr (Or.inl rfl), by omega, by omega⟩
    · exact ⟨2*a, Or.inr (Or.inr rfl), by omega, by omega⟩
  have hright := ternary_child a H y ha s hs (d-s) hr hra
  have hleft := ternary_left_child a H y ha hpal (3*a-s)
    (by rcases hs with h | h | h <;> omega) (d-s) hr hra
  have he1 : s+(d-s) = d := by ring
  have he2 : 3*a-s-(d-s) = 3*a-d := by ring
  rw [he1] at hright
  rw [he2] at hleft
  exact hleft.trans hright.symm

lemma equal_peaks_clearance (f : ℤ → ℤ) (H i j : ℤ)
    (hi : f i = H) (hj : f j = H)
    (hlow : ∀ t, i < t → t < j → f t ≤ H-1) :
    ∀ t, i < t → t < j → max (t-i) (j-t) ≤ clearance f i t j := by
  intro t hit htj
  have ht := hlow t hit htj
  have hm := mul_nonneg (show 0 ≤ j-i by omega) (show 0 ≤ H-1-f t by omega)
  unfold clearance
  rw [hi, hj]
  apply max_le <;> nlinarith

/-- Three identical palindromic children glued at two peaks. Visibility
    excludes crossing either peak; the two-peak interval is handled directly. -/
theorem ternary_full (a H : ℤ) (y : ℤ → ℤ) (ha : 0 < a)
    (hfull : Full a y)
    (hpal : ∀ d, 0 < d → d < a → y (a-d) = y d)
    (hupper : ∀ d, 0 < d → d < a → y d ≤ H-1)
    (hattach : Attached a H y) : Full (3*a) (ternary a H y) := by
  let f := ternary a H y
  change Full (3*a) f
  intro i j hi hij hj hv
  have hb (d : ℤ) (hd : 0 < d) (hd3 : d < 3*a) : f d ≤ H :=
    ternary_le_peak a H y ha hupper d hd hd3
  have hp (p : ℤ) (h : p = a ∨ p = 2*a) : f p = H :=
    ternary_peak a H y ha p h
  have hc (s : ℤ) (hs : s = 0 ∨ s = a ∨ s = 2*a) :
      ∀ d, 0 < d → d < a → f (s+d) = y d :=
    ternary_child a H y ha s hs
  have hl (s : ℤ) (hs : s = a ∨ s = 2*a ∨ s = 3*a) :
      ∀ d, 0 < d → d < a → f (s-d) = y d :=
    ternary_left_child a H y ha hpal s hs
  have hno (p : ℤ) (h : p = a ∨ p = 2*a) : ¬ (i < p ∧ p < j) := by
    rintro ⟨hip, hpj⟩
    have he := crossing_peak f H i p j hip hpj (hb i hi (by omega))
      (hb j (by omega) hj) (hp p h) (hv p hip hpj)
    have hiTop := ternary_top_only a H y ha hupper i hi (by omega) he.1
    have hjTop := ternary_top_only a H y ha hupper j (by omega) hj he.2
    rcases h with rfl | rfl <;> omega
  have hno1 := hno a (Or.inl rfl)
  have hno2 := hno (2*a) (Or.inr rfl)
  by_cases hi1 : i < a
  · have hja : j ≤ a := by omega
    by_cases hj1 : j < a
    · exact full_translate a 0 f y hfull (hc 0 (Or.inl rfl))
        i j (by omega) hij (by omega) hv
    · have he : j = a := by omega
      subst j
      exact attached_left a H a f y hattach (hp a (Or.inl rfl))
        (hl a (Or.inl rfl)) i (by omega) hi1 hv
  by_cases hi2 : i = a
  · subst i
    have hj2 : j ≤ 2*a := by omega
    by_cases hjlt : j < 2*a
    · exact attached_right a H a f y hattach (hp a (Or.inl rfl))
        (hc a (Or.inr (Or.inl rfl))) j hij (by omega) hv
    · have he : j = 2*a := by omega
      subst j
      apply equal_peaks_clearance f H a (2*a)
        (hp a (Or.inl rfl)) (hp (2*a) (Or.inr rfl))
      intro t ht ht2
      exact ternary_low a H y ha hupper t (by omega) (by omega)
        (by omega) (by omega)
  by_cases hi3 : i < 2*a
  · have hj2 : j ≤ 2*a := by omega
    by_cases hjlt : j < 2*a
    · exact full_translate a a f y hfull (hc a (Or.inr (Or.inl rfl)))
        i j (by omega) hij (by omega) hv
    · have he : j = 2*a := by omega
      subst j
      exact attached_left a H (2*a) f y hattach (hp (2*a) (Or.inr rfl))
        (hl (2*a) (Or.inr (Or.inl rfl))) i (by omega) hi3 hv
  by_cases hi4 : i = 2*a
  · subst i
    exact attached_right a H (2*a) f y hattach (hp (2*a) (Or.inr rfl))
      (hc (2*a) (Or.inr (Or.inr rfl))) j hij (by omega) hv
  · exact full_translate a (2*a) f y hfull (hc (2*a) (Or.inr (Or.inr rfl)))
      i j (by omega) hij (by omega) hv


/-- The recursive profile is palindromic on its exact open integer interval. -/
theorem profile_palindrome (h : ℕ → ℤ) (k : ℕ) :
    ∀ d, 0 < d → d < (3:ℤ)^k →
      profile h k ((3:ℤ)^k-d) = profile h k d := by
  induction k with
  | zero => intro d hd hda; norm_num at hda; omega
  | succ k ih =>
    simpa only [profile, pow_succ, mul_comm (3:ℤ)] using
      ternary_palindrome ((3:ℤ)^k) (h (k+1)) (profile h k) (by positivity) ih

/-- Symbolic full clearance for every weakly visible pair. No visibility or
clearance assertion is assumed about the resulting word. -/
theorem profile_full (h : ℕ → ℤ) (k : ℕ)
    (hg : PositiveGaps h k) (hm : DecreasingGaps h k)
    (htail : ∀ r, 2 ≤ r → r < k → 2*(h k-h r) < 3*(h r-h (r-1))) :
    Full ((3:ℤ)^k) (profile h k) := by
  induction k with
  | zero => intro i j hi hij hja; norm_num at hja; omega
  | succ k ih =>
    have hgk : PositiveGaps h k := fun r hr hrk => hg r hr (by omega)
    have hmk : DecreasingGaps h k := fun r hr hrk => hm r hr (by omega)
    have htk : ∀ r, 2 ≤ r → r < k → 2*(h k-h r) < 3*(h r-h (r-1)) := by
      intro r hr hrk
      have ht := htail r hr (by omega)
      have hs := levels_le h (k+1) hg k (k+1) (by omega) (by omega) (by omega)
      omega
    have hu : ∀ d, 0 < d → d < (3:ℤ)^k → profile h k d ≤ h (k+1)-1 := by
      intro d hd hda
      by_cases hk : k = 0
      · subst k; norm_num at hda; omega
      · have hb := profile_upper h k hgk d hd hda
        have hs := hg (k+1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        omega
    have hat : Attached ((3:ℤ)^k) (h (k+1)) (profile h k) := by
      by_cases hk : k = 0
      · subst k; intro d hd hda; norm_num at hda; omega
      · apply profile_attached h k (h (k+1)) hgk hmk
        · have hs := hg (k+1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hs
          omega
        · exact fun r hr hrk => htail r hr (by omega)
    simpa only [profile, pow_succ, mul_comm (3:ℤ)] using
      ternary_full ((3:ℤ)^k) (h (k+1)) (profile h k) (by positivity)
        (ih hgk hmk htk) (profile_palindrome h k) hu hat

end Candidates.A400000ClearanceGeometry
