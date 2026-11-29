import Sorry.Erdos.Erdos142.ReflectionPopularTargets

/-!
# Quantitative positional constraints for an odd reflection gap

For `A : Finset ℤ`, let `m = A.card` and write
`S = ν(d-h) + ν(d) + ν(d+h)`, where `ν = reflectionMultiplicity A`.
Let `q` and `r` count the vertices with `(a-d) % 2 = 0` and `= 1`, respectively.
If `A` is 3-AP-free and `h` is odd, then `S ≤ m + min q r` and `2*S ≤ 3*m`.
There are no interval, size, or mass hypotheses, and negative odd gaps are allowed.

For each target `s`, draw an arc `a → 2*a-s` when both vertices are in `A`
and `a ≠ s`, excluding self-loops. Each label's endpoints are the injective
image of its admissible centres, so total indegree is `S`. Endpoints have the
relative parity of their label: the middle label enters only relative-even
vertices, and the outer labels enter only relative-odd vertices. Thus indegree
is at most one except on the set `D` of vertices receiving both outer labels,
where it is two. This gives `S ≤ m + D.card` and `D.card ≤ r`.

The two predecessors of each vertex in `D` differ by `h`. Assign the
relative-even predecessor to that vertex. If the same `a` were assigned to
two distinct successors, the labels from `a` to those successors would be
opposite, and their other predecessors would be `a-h` and `a+h`. This would
make a nonconstant 3-AP with `a`. The assignment gives `D.card ≤ q`.
Since `q+r=m`, the first inequality implies the second.

Both bounds are attained by `A = {0, 1, 3, 4}`, `d = 2`, `h = 3`.
The previous weaker inequalities are retained as corollaries, and the
finite regression examples are retained below.
-/

set_option autoImplicit false

open Finset

namespace Erdos142

/-- Endpoints of the nontrivial reflection representations of a fixed target. -/
private def oddGapEndpoints (A : Finset ℤ) (s : ℤ) : Finset ℤ :=
  (A.filter (fun a => 2 * a - s ∈ A ∧ a ≠ s)).image (fun a => 2 * a - s)

private theorem mem_oddGapEndpoints (A : Finset ℤ) (s b : ℤ) :
    b ∈ oddGapEndpoints A s ↔ ∃ a ∈ A, 2 * a - s = b ∧ a ≠ s ∧ b ∈ A := by
  constructor
  · intro hb
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
    obtain ⟨haA, habA, hne⟩ := Finset.mem_filter.mp ha
    exact ⟨a, haA, hab, hne, hab ▸ habA⟩
  · rintro ⟨a, ha, hab, hne, hbA⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hab.symm ▸ hbA, hne⟩, hab⟩

private theorem oddGapEndpoints_subset (A : Finset ℤ) (s : ℤ) :
    oddGapEndpoints A s ⊆ A := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
  exact hab ▸ (Finset.mem_filter.mp ha).2.1

private theorem oddGapEndpoints_card (A : Finset ℤ) (s : ℤ) :
    (oddGapEndpoints A s).card = reflectionMultiplicity A s := by
  rw [reflectionMultiplicity_eq_card_filter]
  exact Finset.card_image_of_injective _ (fun a b hab => by omega)

example : oddGapEndpoints ({0, 1, 3, 4} : Finset ℤ) 2 = {0, 4} := by decide

private theorem endpoint_sum (A : Finset ℤ) (s : ℤ) :
    (∑ b ∈ A, if b ∈ oddGapEndpoints A s then 1 else 0) = reflectionMultiplicity A s := by
  rw [← Finset.card_eq_sum_ite (oddGapEndpoints_subset A s), oddGapEndpoints_card]

private theorem endpoint_parity (A : Finset ℤ) (s b d : ℤ)
    (hb : b ∈ oddGapEndpoints A s) : (b - d) % 2 = (s - d) % 2 := by
  obtain ⟨a, ha, hab, hne, _⟩ := (mem_oddGapEndpoints A s b).mp hb
  omega

private theorem saturated_even_predecessor (A : Finset ℤ) (d h b : ℤ)
    (hodd : h % 2 = 1)
    (hb : b ∈ oddGapEndpoints A (d-h) ∧ b ∈ oddGapEndpoints A (d+h)) :
    ∃ a ∈ A, (a-d) % 2 = 0 ∧ (b = 2*a-(d-h) ∨ b = 2*a-(d+h)) := by
  obtain ⟨x, hx, hxb, hxn, _⟩ := (mem_oddGapEndpoints A (d-h) b).mp hb.1
  obtain ⟨y, hy, hyb, hyn, _⟩ := (mem_oddGapEndpoints A (d+h) b).mp hb.2
  by_cases hp : (x-d) % 2 = 0
  · exact ⟨x, hx, hp, Or.inl hxb.symm⟩
  · exact ⟨y, hy, by omega, Or.inr hyb.symm⟩

private theorem saturated_successor_unique (A : Finset ℤ) (d h a b c : ℤ)
    (hfree : ThreeAPFree (A : Set ℤ)) (hodd : h % 2 = 1) (ha : a ∈ A)
    (hb : b ∈ oddGapEndpoints A (d-h) ∧ b ∈ oddGapEndpoints A (d+h))
    (hc : c ∈ oddGapEndpoints A (d-h) ∧ c ∈ oddGapEndpoints A (d+h))
    (hab : b = 2*a-(d-h) ∨ b = 2*a-(d+h))
    (hac : c = 2*a-(d-h) ∨ c = 2*a-(d+h)) : b = c := by
  rcases hab with hab | hab <;> rcases hac with hac | hac
  · omega
  · obtain ⟨x, hx, hxb, hxn, _⟩ := (mem_oddGapEndpoints A (d+h) b).mp hb.2
    obtain ⟨y, hy, hyc, hyn, _⟩ := (mem_oddGapEndpoints A (d-h) c).mp hc.1
    have hAP := hfree hx ha hy (by omega)
    omega
  · obtain ⟨x, hx, hxc, hxn, _⟩ := (mem_oddGapEndpoints A (d+h) c).mp hc.2
    obtain ⟨y, hy, hyb, hyn, _⟩ := (mem_oddGapEndpoints A (d-h) b).mp hb.1
    have hAP := hfree hx ha hy (by omega)
    omega
  · omega

/-- For an odd target gap, the total multiplicity is at most the set size
plus the smaller relative-parity class. -/
theorem reflectionMultiplicity_oddGap_le_card_add_min (A : Finset ℤ) (d h : ℤ)
    (hfree : ThreeAPFree (A : Set ℤ)) (hodd : h % 2 = 1) :
    reflectionMultiplicity A (d-h) + reflectionMultiplicity A d +
      reflectionMultiplicity A (d+h) ≤ A.card +
      min (A.filter (fun a => (a-d) % 2 = 0)).card
        (A.filter (fun a => (a-d) % 2 = 1)).card := by
  classical
  let D := A.filter (fun b => b ∈ oddGapEndpoints A (d-h) ∧ b ∈ oddGapEndpoints A (d+h))
  have hsat (b : ℤ) (hb : b ∈ D) :
      b ∈ oddGapEndpoints A (d-h) ∧ b ∈ oddGapEndpoints A (d+h) :=
    (Finset.mem_filter.mp hb).2
  have hr : D.card ≤ (A.filter (fun b => (b-d) % 2 = 1)).card := by
    apply Finset.card_le_card
    intro b hb
    have hp := endpoint_parity A (d-h) b d (hsat b hb).1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, by omega⟩
  have hex (b : D) : ∃ a ∈ A, (a-d) % 2 = 0 ∧
      ((b : ℤ) = 2*a-(d-h) ∨ (b : ℤ) = 2*a-(d+h)) :=
    saturated_even_predecessor A d h b hodd (hsat b b.property)
  choose f hf hpar harc using hex
  have hq : D.card ≤ (A.filter (fun a => (a-d) % 2 = 0)).card := by
    apply Finset.card_le_card_of_injective (f := fun b : D =>
      ⟨f b, Finset.mem_filter.mpr ⟨hf b, hpar b⟩⟩)
    intro b c heq
    have hfc : f b = f c := congrArg Subtype.val heq
    apply Subtype.ext
    exact saturated_successor_unique A d h (f b) b c hfree hodd (hf b)
      (hsat b b.property) (hsat c c.property) (harc b) (by simpa only [hfc] using harc c)
  let inn : ℤ → ℕ := fun b =>
    (if b ∈ oddGapEndpoints A (d-h) then 1 else 0) +
    (if b ∈ oddGapEndpoints A d then 1 else 0) +
    (if b ∈ oddGapEndpoints A (d+h) then 1 else 0)
  have hpoint (b : ℤ) (hb : b ∈ A) : inn b ≤ 1 + (if b ∈ D then 1 else 0) := by
    by_cases hz : b ∈ oddGapEndpoints A d
    · have hzp := endpoint_parity A d b d hz
      have hm : b ∉ oddGapEndpoints A (d-h) := fun hm => by
        have hmp := endpoint_parity A (d-h) b d hm
        omega
      have hp : b ∉ oddGapEndpoints A (d+h) := fun hp => by
        have hpp := endpoint_parity A (d+h) b d hp
        omega
      simp [inn, D, hm, hz, hp]
    · by_cases hm : b ∈ oddGapEndpoints A (d-h) <;>
        by_cases hp : b ∈ oddGapEndpoints A (d+h) <;> simp [inn, D, hb, hm, hz, hp]
  have hsumD : (∑ b ∈ A, if b ∈ D then (1 : ℕ) else 0) = D.card :=
    (Finset.card_eq_sum_ite (Finset.filter_subset _ _)).symm
  have hsum := Finset.sum_le_sum hpoint
  simp only [inn, Finset.sum_add_distrib, endpoint_sum, hsumD, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hsum
  exact hsum.trans (Nat.add_le_add_left (le_min hq hr) A.card)

private theorem relative_parity_card (A : Finset ℤ) (d : ℤ) :
    (A.filter (fun a => (a-d) % 2 = 0)).card +
      (A.filter (fun a => (a-d) % 2 = 1)).card = A.card := by
  have heq : A.filter (fun a => (a-d) % 2 = 1) =
      A.filter (fun a => ¬ (a-d) % 2 = 0) := by
    apply Finset.filter_congr
    intro a ha
    omega
  rw [heq]
  exact Finset.card_filter_add_card_filter_not _

/-- Twice the three-target multiplicity sum is at most three times the set size. -/
theorem two_mul_reflectionMultiplicity_oddGap_le_three_card (A : Finset ℤ) (d h : ℤ)
    (hfree : ThreeAPFree (A : Set ℤ)) (hodd : h % 2 = 1) :
    2 * (reflectionMultiplicity A (d-h) + reflectionMultiplicity A d +
      reflectionMultiplicity A (d+h)) ≤ 3 * A.card := by
  have hb := reflectionMultiplicity_oddGap_le_card_add_min A d h hfree hodd
  have hpart := relative_parity_card A d
  have hq := min_le_left (A.filter (fun a => (a-d) % 2 = 0)).card
    (A.filter (fun a => (a-d) % 2 = 1)).card
  have hr := min_le_right (A.filter (fun a => (a-d) % 2 = 0)).card
    (A.filter (fun a => (a-d) % 2 = 1)).card
  omega

/-- For an odd target gap, twice the total multiplicity is at most three
set sizes plus the smaller relative-parity class. -/
theorem two_mul_reflectionMultiplicity_oddGap_le (A : Finset ℤ) (d h : ℤ)
    (hfree : ThreeAPFree (A : Set ℤ)) (hodd : h % 2 = 1) :
    2 * (reflectionMultiplicity A (d-h) + reflectionMultiplicity A d +
      reflectionMultiplicity A (d+h)) ≤ 3 * A.card +
      min (A.filter (fun a => (a-d) % 2 = 0)).card
        (A.filter (fun a => (a-d) % 2 = 1)).card := by
  have hb := two_mul_reflectionMultiplicity_oddGap_le_three_card A d h hfree hodd
  omega

/-- For any odd gap and any middle target, four times the three-target
reflection multiplicity sum is at most seven times the set size. -/
theorem four_mul_reflectionMultiplicity_oddGap_le (A : Finset ℤ) (d h : ℤ)
    (hfree : ThreeAPFree (A : Set ℤ)) (hodd : h % 2 = 1) :
    4 * (reflectionMultiplicity A (d-h) + reflectionMultiplicity A d +
      reflectionMultiplicity A (d+h)) ≤ 7 * A.card := by
  have hb := two_mul_reflectionMultiplicity_oddGap_le_three_card A d h hfree hodd
  omega

/-- For any odd gap and any middle target, three times the three-target
reflection multiplicity sum is at most five times the set size. -/
theorem three_mul_reflectionMultiplicity_oddGap_le (A : Finset ℤ) (d h : ℤ)
    (hfree : ThreeAPFree (A : Set ℤ)) (hodd : h % 2 = 1) :
    3 * (reflectionMultiplicity A (d-h) + reflectionMultiplicity A d +
      reflectionMultiplicity A (d+h)) ≤ 5 * A.card := by
  have hb := two_mul_reflectionMultiplicity_oddGap_le_three_card A d h hfree hodd
  omega

/-- The same four-point set attains both sharp odd-gap bounds. -/
theorem reflectionMultiplicity_oddGap_sharp_witness :
    let A : Finset ℤ := {0, 1, 3, 4}
    let d : ℤ := 2
    let h : ℤ := 3
    let S := reflectionMultiplicity A (d-h) + reflectionMultiplicity A d +
      reflectionMultiplicity A (d+h)
    A.card = 4 ∧ ThreeAPFree (A : Set ℤ) ∧ h % 2 = 1 ∧
      S = A.card + min (A.filter (fun a => (a-d) % 2 = 0)).card
        (A.filter (fun a => (a-d) % 2 = 1)).card ∧
      2 * S = 3 * A.card := by decide

/-! ## Satisfiability, relative parity, and structural regression models -/

example : ThreeAPFree (({0, 1, 3, 4} : Finset ℤ) : Set ℤ) ∧ (3 : ℤ) % 2 = 1 := by decide

example : ThreeAPFree (({1, 2, 4, 8} : Finset ℤ) : Set ℤ) ∧
    (({1, 2, 4, 8} : Finset ℤ).filter (fun a => (a-1) % 2 = 0)).card = 1 ∧
    (({1, 2, 4, 8} : Finset ℤ).filter (fun a => (a-1) % 2 = 1)).card = 3 := by decide

example : 2 * (reflectionMultiplicity ({1, 2, 4, 8} : Finset ℤ) 0 +
    reflectionMultiplicity ({1, 2, 4, 8} : Finset ℤ) 1 +
    reflectionMultiplicity ({1, 2, 4, 8} : Finset ℤ) 2) ≤ 3 * 4 + min 1 3 :=
  two_mul_reflectionMultiplicity_oddGap_le _ 1 1 (by decide) (by decide)

example : 4 * (reflectionMultiplicity (∅ : Finset ℤ) (-3) +
    reflectionMultiplicity (∅ : Finset ℤ) 0 + reflectionMultiplicity (∅ : Finset ℤ) 3) ≤
    7 * (∅ : Finset ℤ).card :=
  four_mul_reflectionMultiplicity_oddGap_le _ 0 3 (by simp) (by decide)

example : 4 * (reflectionMultiplicity ({5} : Finset ℤ) 2 +
    reflectionMultiplicity ({5} : Finset ℤ) 5 + reflectionMultiplicity ({5} : Finset ℤ) 8) ≤
    7 * ({5} : Finset ℤ).card :=
  four_mul_reflectionMultiplicity_oddGap_le _ 5 3 (by decide) (by decide)

example : ThreeAPFree (({-17, -6, -5, -3, 1, 2, 4} : Finset ℤ) : Set ℤ) ∧
    reflectionMultiplicity ({-17, -6, -5, -3, 1, 2, 4} : Finset ℤ) (-7) +
    reflectionMultiplicity ({-17, -6, -5, -3, 1, 2, 4} : Finset ℤ) 0 +
    reflectionMultiplicity ({-17, -6, -5, -3, 1, 2, 4} : Finset ℤ) 7 = 10 := by decide

example : let A : Finset ℤ := {-17, -6, -5, -3, 1, 2, 4}
    ∀ b ∈ ({-5, -3, 1} : Finset ℤ),
      b ∈ oddGapEndpoints A (-7) ∧ b ∈ oddGapEndpoints A 7 ∧
      (({-7, 0, 7} : Finset ℤ).filter (fun s => 2*b-s ∈ A ∧ b ≠ s)).card = 2 := by decide

example : 2 * (-5 : ℤ) - (-7) = -3 ∧ 2 * (-3 : ℤ) - (-7) = 1 ∧
    2 * (1 : ℤ) - 7 = -5 := by decide

example : ThreeAPFree (({1, 2, 4, 5, 10, 11, 13} : Finset ℤ) : Set ℤ) ∧
    (8 : ℤ) ∉ ({1, 2, 4, 5, 10, 11, 13} : Finset ℤ) := by decide

example : let A : Finset ℤ := {1, 2, 4, 5, 10, 11, 13}
    (5 : ℤ) ∈ oddGapEndpoints A (-3) ∧ (5 : ℤ) ∈ oddGapEndpoints A 3 ∧
    (({-3, 0, 3} : Finset ℤ).filter (fun s => 2*5-s ∈ A ∧ (5 : ℤ) ≠ s)).card = 2 ∧
    (({-3, 0, 3} : Finset ℤ).filter (fun s => 2*4-s ∈ A ∧ (4 : ℤ) ≠ s)).card = 2 ∧
    (4 : ℤ) ∈ oddGapEndpoints A 0 ∧ (4 : ℤ) ∉ oddGapEndpoints A (-3) ∧
    (4 : ℤ) ∉ oddGapEndpoints A 3 := by decide

example : 4 * (reflectionMultiplicity ({0, 1, 3, 4} : Finset ℤ) 5 +
    reflectionMultiplicity ({0, 1, 3, 4} : Finset ℤ) 2 +
    reflectionMultiplicity ({0, 1, 3, 4} : Finset ℤ) (-1)) ≤
    7 * ({0, 1, 3, 4} : Finset ℤ).card :=
  four_mul_reflectionMultiplicity_oddGap_le _ 2 (-3) (by decide) (by decide)

example : 3 * (reflectionMultiplicity ({1, 2, 4, 8} : Finset ℤ) 0 +
    reflectionMultiplicity ({1, 2, 4, 8} : Finset ℤ) 1 +
    reflectionMultiplicity ({1, 2, 4, 8} : Finset ℤ) 2) ≤
    5 * ({1, 2, 4, 8} : Finset ℤ).card :=
  three_mul_reflectionMultiplicity_oddGap_le _ 1 1 (by decide) (by decide)

example : 3 * (reflectionMultiplicity ({0, 1, 3, 4} : Finset ℤ) 5 +
    reflectionMultiplicity ({0, 1, 3, 4} : Finset ℤ) 2 +
    reflectionMultiplicity ({0, 1, 3, 4} : Finset ℤ) (-1)) ≤
    5 * ({0, 1, 3, 4} : Finset ℤ).card :=
  three_mul_reflectionMultiplicity_oddGap_le _ 2 (-3) (by decide) (by decide)

end Erdos142
