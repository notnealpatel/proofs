/-
Recovered low-parent research from /tmp/LowParentFan.lean and
/tmp/LowParentBlocks.lean. Not a production module or a global capacity proof.
All terrain indices and intervening points are retained; weak ties count.

For arbitrary b : Nat -> Nat, a target fan block with all selected heights <=3
has all interior terrain <=3 (strictly <3 at an unselected index). If earlier
selected visibility is invariant under unit lowering, at most two nonseed
height-three parents occur in such a block. A globally low target fan then has
at least b(t)-3 distinct nonseed low resources, provided its cardinality is
b(t). Each contributes at least one to the displayed natural-number capacity.

These are CONDITIONAL local results, not EventualThreeEpsilon or a Hall
allocation over multiple targets. In particular the bound on selected parent
heights must NOT be assumed for all canonical target fans. Unit-lowering and
selected count do hold for canonical history, but do not supply that bound.
The local block proofs subsume the recovered global envelope arguments; those
are retained below as corollaries instead of duplicate proofs.
-/
import Combinatorics.A400000VisibilityBridge

set_option autoImplicit false

namespace LowParentFan

open Candidates.A400000GreedyVisibility

/-- Weak (collinearity-allowing) visibility of `j` from `(q,h)`. -/
def Vis (b : ℕ → ℕ) (q h j : ℕ) : Prop :=
  j < q ∧ ∀ k : ℕ, j < k → k < q →
    ((q : ℤ) - (j : ℤ)) * (b k : ℤ) ≤
      ((q : ℤ) - (k : ℤ)) * (b j : ℤ) +
        ((k : ℤ) - (j : ℤ)) * (h : ℤ)

noncomputable def visibleSet (b : ℕ → ℕ) (q h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range q).filter (Vis b q h)

noncomputable def resources (b : ℕ → ℕ) (t : ℕ) : Finset ℕ := by
  classical
  exact (visibleSet b t (b t)).filter (fun j => j ≠ 0 ∧ b j < 3)

@[simp] theorem mem_visibleSet (b : ℕ → ℕ) (q h j : ℕ) :
    j ∈ visibleSet b q h ↔ Vis b q h j := by
  classical
  simp [visibleSet, Vis]

@[simp] theorem mem_resources (b : ℕ → ℕ) (t j : ℕ) :
    j ∈ resources b t ↔ Vis b t (b t) j ∧ j ≠ 0 ∧ b j < 3 := by
  classical
  simp [resources]

/-- The finite seqPrefix of `b` used only to invoke the proved generic list
geometry. -/
def seqPrefix (b : ℕ → ℕ) (q : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin q => b i)

@[simp] theorem seqPrefix_length (b : ℕ → ℕ) (q : ℕ) :
    (seqPrefix b q).length = q := by
  simp [seqPrefix]

@[simp] theorem seqPrefix_getD (b : ℕ → ℕ) (q k : ℕ) (hk : k < q) :
    (seqPrefix b q).getD k 0 = b k := by
  simp [seqPrefix, List.getD, hk]

/-- `Vis` is exactly the library's list visibility on the finite seqPrefix. -/
theorem vis_iff_visible_seqPrefix (b : ℕ → ℕ) (q h j : ℕ) :
    Vis b q h j ↔ Visible (seqPrefix b q) h j := by
  constructor
  · intro hv
    refine ⟨by simpa using hv.1, ?_⟩
    intro k hjk hkq
    have hjq : j < q := hv.1
    have hkq' : k < q := by simpa using hkq
    rw [seqPrefix_length, seqPrefix_getD b q k hkq',
      seqPrefix_getD b q j hjq]
    exact hv.2 k hjk hkq'
  · intro hv
    have hjq : j < q := by simpa using hv.1
    refine ⟨hjq, ?_⟩
    intro k hjk hkq
    have hkq' : k < (seqPrefix b q).length := by simpa using hkq
    have hi := hv.2 k hjk hkq'
    rw [seqPrefix_length, seqPrefix_getD b q k hkq,
      seqPrefix_getD b q j hjq] at hi
    exact hi

/-- The recovered finite encoding is exactly the canonical production prefix,
not a compressed or restarted history. -/
theorem seqPrefix_term_eq (q : ℕ) : seqPrefix term q = prefixTerms q := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [seqPrefix, prefixTerms_eq]

/-- The canonical fan agrees with the actual production visible-index set. -/
theorem visibleSet_term_eq (q h : ℕ) :
    visibleSet term q h = visibleIndices (prefixTerms q) h := by
  classical
  ext j
  rw [mem_visibleSet, mem_visibleIndices, vis_iff_visible_seqPrefix,
    seqPrefix_term_eq]

/-- Canonical history supplies historical unit lowering, independently of any
bound on the heights of its selected parents. -/
theorem canonical_unit_lowering (q : ℕ) (hq : 1 ≤ q) (j : ℕ) :
    Vis term q (term q - 1) j ↔ Vis term q (term q) j := by
  rw [← mem_visibleSet, ← mem_visibleSet,
    visibleSet_term_eq, visibleSet_term_eq]
  exact Iff.of_eq (congrArg (fun s : Finset ℕ => j ∈ s)
    (visibleIndices_unit_lowering (prefixTerms q) (by simp only [prefixTerms_length]; omega)))

/-- Canonical selected cardinality, with no low-parent assumption. -/
theorem canonical_selected_card (t : ℕ) :
    (visibleSet term t (term t)).card = term t := by
  rw [visibleSet_term_eq]
  exact count_nextHeight (prefixTerms t)

end LowParentFan

namespace LowParentBlocks

open Candidates.A400000GreedyVisibility
open LowParentFan

/-- Localized strict-chord envelope for an unselected terrain index. The height
bound is required only for selected target parents in the fixed interval
`[u,w]`. The extrema `p,q` chosen around `k` remain in that interval. -/
theorem unselected_between_low_block_le_three
    (b : ℕ → ℕ) (t : ℕ) {u w k : ℕ}
    (huP : u ∈ visibleSet b t (b t)) (hu0 : u ≠ 0)
    (hwP : w ∈ visibleSet b t (b t)) (hw0 : w ≠ 0)
    (huw : u < w)
    (hblock : ∀ j, j ∈ visibleSet b t (b t) →
      u ≤ j → j ≤ w → b j ≤ 3)
    (huk : u < k) (hkw : k < w)
    (hkP : k ∉ visibleSet b t (b t)) :
    b k ≤ 3 := by
  have _huw_used : u < w := huw
  classical
  let P := visibleSet b t (b t)
  let L := P.filter (fun j => j ≤ k)
  let R := P.filter (fun j => k < j)
  have huL : u ∈ L := by simp [L, P, huP, huk.le]
  have hwR : w ∈ R := by simp [R, P, hwP, hkw]
  have hL : L.Nonempty := ⟨u, huL⟩
  have hR : R.Nonempty := ⟨w, hwR⟩
  let p := L.max' hL
  let q := R.min' hR
  have hpL : p ∈ L := Finset.max'_mem L hL
  have hqR : q ∈ R := Finset.min'_mem R hR
  have hpP : p ∈ P := (Finset.mem_filter.1 hpL).1
  have hpk : p ≤ k := (Finset.mem_filter.1 hpL).2
  have hqP : q ∈ P := (Finset.mem_filter.1 hqR).1
  have hkq : k < q := (Finset.mem_filter.1 hqR).2
  have hup : u ≤ p := Finset.le_max' L u huL
  have hqw : q ≤ w := Finset.min'_le R w hwR
  have hpw : p ≤ w := le_trans hpk hkw.le
  have huq : u ≤ q := by omega
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have _endpoints_nonseed : p ≠ 0 ∧ q ≠ 0 := ⟨hp0, hq0⟩
  have _ordered_endpoints : u ≤ p ∧ p ≤ k ∧ k < q ∧ q ≤ w :=
    ⟨hup, hpk, hkq, hqw⟩
  have hpk' : p < k := by
    have hpne : p ≠ k := by
      intro h
      apply hkP
      rw [← h]
      simpa [P] using hpP
    omega
  have hpvis : Vis b t (b t) p := by simpa [P] using hpP
  have hqvis : Vis b t (b t) q := by simpa [P] using hqP
  have hgap : ∀ j, p < j → j < q →
      ¬ Visible (seqPrefix b t) (b t) j := by
    intro j hpj hjq hjvis
    have hjP : j ∈ P := by
      have hjVis : Vis b t (b t) j :=
        (vis_iff_visible_seqPrefix b t (b t) j).2 hjvis
      simpa [P] using hjVis
    rcases le_or_gt j k with hjk | hkj
    · have hjL : j ∈ L := by simp [L, hjP, hjk]
      have hjp : j ≤ p := Finset.le_max' L j hjL
      omega
    · have hjR : j ∈ R := by simp [R, hjP, hkj]
      have hqj : q ≤ j := Finset.min'_le R j hjR
      omega
  have hchord := consecutive_visible_strict_chord
    (seqPrefix b t) (b t)
    ((vis_iff_visible_seqPrefix b t (b t) p).1 hpvis)
    ((vis_iff_visible_seqPrefix b t (b t) q).1 hqvis)
    hgap hpk' hkq
  have hp3 : b p ≤ 3 := hblock p (by simpa [P] using hpP) hup hpw
  have hq3 : b q ≤ 3 := hblock q (by simpa [P] using hqP) huq hqw
  have hkt : k < t := lt_trans hkq hqvis.1
  rw [seqPrefix_getD b t p hpvis.1,
      seqPrefix_getD b t q hqvis.1,
      seqPrefix_getD b t k hkt] at hchord
  have hpkZ : (p : ℤ) < (k : ℤ) := by exact_mod_cast hpk'
  have hkqZ : (k : ℤ) < (q : ℤ) := by exact_mod_cast hkq
  have hp3Z : (b p : ℤ) ≤ 3 := by exact_mod_cast hp3
  have hq3Z : (b q : ℤ) ≤ 3 := by exact_mod_cast hq3
  have hbkZ : (b k : ℤ) < 3 := by nlinarith
  exact_mod_cast hbkZ.le

/-- A selected-parent height bound on `[u,w]` extends to every terrain index in
its open interior.  No terrain or selected-parent bound outside this block is
assumed. -/
theorem terrain_between_low_block_le_three
    (b : ℕ → ℕ) (t : ℕ) {u w : ℕ}
    (huP : u ∈ visibleSet b t (b t)) (hu0 : u ≠ 0)
    (hwP : w ∈ visibleSet b t (b t)) (hw0 : w ≠ 0)
    (huw : u < w)
    (hblock : ∀ j, j ∈ visibleSet b t (b t) →
      u ≤ j → j ≤ w → b j ≤ 3) :
    ∀ k, u < k → k < w → b k ≤ 3 := by
  intro k huk hkw
  by_cases hkP : k ∈ visibleSet b t (b t)
  · exact hblock k hkP huk.le hkw.le
  · exact unselected_between_low_block_le_three b t huP hu0 hwP hw0 huw
      hblock huk hkw hkP

/-- Three ordered nonseed height-three parents cannot occur inside a low
selected-parent block.  Stability is used only at the last parent `w`; the
local envelope supplies the terrain bound between `u` and `w`. -/
theorem no_three_height_three_in_low_block
    (b : ℕ → ℕ) (t : ℕ) {u v w : ℕ}
    (huP : u ∈ visibleSet b t (b t)) (hu0 : u ≠ 0) (hu3 : b u = 3)
    (hvP : v ∈ visibleSet b t (b t)) (hv0 : v ≠ 0) (hv3 : b v = 3)
    (hwP : w ∈ visibleSet b t (b t)) (hw0 : w ≠ 0) (hw3 : b w = 3)
    (huv : u < v) (hvw : v < w)
    (hblock : ∀ j, j ∈ visibleSet b t (b t) →
      u ≤ j → j ≤ w → b j ≤ 3)
    (hstable : ∀ q, 1 ≤ q → q < t → ∀ j,
      Vis b q (b q - 1) j ↔ Vis b q (b q) j) :
    False := by
  have _middle_selected_nonseed :
      v ∈ visibleSet b t (b t) ∧ v ≠ 0 := ⟨hvP, hv0⟩
  have huw : u < w := lt_trans huv hvw
  have hterrain := terrain_between_low_block_le_three b t
    huP hu0 hwP hw0 huw hblock
  have hwvis : Vis b t (b t) w := (mem_visibleSet b t (b t) w).1 hwP
  have hw1 : 1 ≤ w := by omega
  have hvis : Vis b w 3 u := by
    refine ⟨huw, ?_⟩
    intro k huk hkw
    have hbk : b k ≤ 3 := hterrain k huk hkw
    have hukZ : (u : ℤ) < (k : ℤ) := by exact_mod_cast huk
    have hkwZ : (k : ℤ) < (w : ℤ) := by exact_mod_cast hkw
    have hbkZ : (b k : ℤ) ≤ 3 := by exact_mod_cast hbk
    rw [hu3]
    norm_num
    nlinarith
  have hlow : Vis b w (b w - 1) u :=
    (hstable w hw1 hwvis.1 u).2 (by simpa [hw3] using hvis)
  have hineq := hlow.2 v huv hvw
  rw [hu3, hv3, hw3] at hineq
  norm_num at hineq
  have huvZ : (u : ℤ) < (v : ℤ) := by exact_mod_cast huv
  have hvwZ : (v : ℤ) < (w : ℤ) := by exact_mod_cast hvw
  nlinarith

/-- Optional finite-set form: a selected interval whose selected parents all
have height at most three contains at most two nonseed height-three parents. -/
theorem low_block_height_three_card_le_two
    (b : ℕ → ℕ) (t u w : ℕ)
    (hblock : ∀ j, j ∈ visibleSet b t (b t) →
      u ≤ j → j ≤ w → b j ≤ 3)
    (hstable : ∀ q, 1 ≤ q → q < t → ∀ j,
      Vis b q (b q - 1) j ↔ Vis b q (b q) j) :
    ((visibleSet b t (b t)).filter
      (fun j => j ≠ 0 ∧ u ≤ j ∧ j ≤ w ∧ b j = 3)).card ≤ 2 := by
  classical
  let P := visibleSet b t (b t)
  let H := P.filter (fun j => j ≠ 0 ∧ u ≤ j ∧ j ≤ w ∧ b j = 3)
  have no_three : ∀ a c d : ℕ,
      a ∈ H → c ∈ H → d ∈ H → a < c → c < d → False := by
    intro a c d ha hc hd hac hcd
    have ha' : a ∈ P ∧ a ≠ 0 ∧ u ≤ a ∧ a ≤ w ∧ b a = 3 := by
      simpa [H] using ha
    have hc' : c ∈ P ∧ c ≠ 0 ∧ u ≤ c ∧ c ≤ w ∧ b c = 3 := by
      simpa [H] using hc
    have hd' : d ∈ P ∧ d ≠ 0 ∧ u ≤ d ∧ d ≤ w ∧ b d = 3 := by
      simpa [H] using hd
    apply no_three_height_three_in_low_block b t
      (u := a) (v := c) (w := d)
      (by simpa [P] using ha'.1) ha'.2.1 ha'.2.2.2.2
      (by simpa [P] using hc'.1) hc'.2.1 hc'.2.2.2.2
      (by simpa [P] using hd'.1) hd'.2.1 hd'.2.2.2.2
      hac hcd
    · intro j hjP haj hjd
      apply hblock j (by simpa [P] using hjP)
      · exact le_trans ha'.2.2.1 haj
      · exact le_trans hjd hd'.2.2.2.1
    · exact hstable
  change H.card ≤ 2
  by_contra hnot
  have hthree : 2 < H.card := by omega
  rw [Finset.two_lt_card] at hthree
  rcases hthree with ⟨a, ha, c, hc, d, hd, hac, had, hcd⟩
  rcases Nat.lt_or_gt_of_ne hac with haclt | hcalt
  · rcases Nat.lt_or_gt_of_ne hcd with hcdlt | hdclt
    · exact no_three a c d ha hc hd haclt hcdlt
    · rcases Nat.lt_or_gt_of_ne had with hadlt | hdalt
      · exact no_three a d c ha hd hc hadlt hdclt
      · exact no_three d a c hd ha hc hdalt haclt
  · rcases Nat.lt_or_gt_of_ne had with hadlt | hdalt
    · exact no_three c a d hc ha hd hcalt hadlt
    · rcases Nat.lt_or_gt_of_ne hcd with hcdlt | hdclt
      · exact no_three c d a hc hd ha hcdlt hdalt
      · exact no_three d c a hd hc ha hdclt hcalt

end LowParentBlocks

namespace LowParentFan

open Candidates.A400000GreedyVisibility

/-- Global-fan version of the local unselected-index envelope. -/
theorem unselected_between_le_three
    (b : ℕ → ℕ) (t : ℕ)
    (hparent : ∀ j, j ∈ visibleSet b t (b t) → j ≠ 0 → b j ≤ 3)
    {u w k : ℕ}
    (huP : u ∈ visibleSet b t (b t)) (hu0 : u ≠ 0)
    (hwP : w ∈ visibleSet b t (b t))
    (huk : u < k) (hkw : k < w)
    (hkP : k ∉ visibleSet b t (b t)) :
    b k ≤ 3 := by
  apply LowParentBlocks.unselected_between_low_block_le_three b t
    huP hu0 hwP (by omega) (by omega) ?_ huk hkw hkP
  intro j hj huj _
  exact hparent j hj (by omega)

/-- A global selected-parent bound controls terrain only between selected
nonseed endpoints; no bound outside the bracket is inferred. -/
theorem terrain_between_selected_le_three
    (b : ℕ → ℕ) (t : ℕ)
    (hparent : ∀ j, j ∈ visibleSet b t (b t) → j ≠ 0 → b j ≤ 3)
    {u w k : ℕ}
    (huP : u ∈ visibleSet b t (b t)) (hu0 : u ≠ 0)
    (hwP : w ∈ visibleSet b t (b t))
    (huk : u < k) (hkw : k < w) :
    b k ≤ 3 := by
  apply LowParentBlocks.terrain_between_low_block_le_three b t
    huP hu0 hwP (by omega) (by omega) ?_ k huk hkw
  intro j hj huj _
  exact hparent j hj (by omega)

/-- A globally low target fan has at most two nonseed height-three parents.
The historical positive-height hypothesis is retained; only its upper bound
is needed in this proof. -/
theorem target_height_three_card_le_two
    (b : ℕ → ℕ) (t : ℕ)
    (hparent : ∀ j, j ∈ visibleSet b t (b t) → j ≠ 0 →
      1 ≤ b j ∧ b j ≤ 3)
    (hstable : ∀ q, 1 ≤ q → q < t → ∀ j,
      Vis b q (b q - 1) j ↔ Vis b q (b q) j) :
    ((visibleSet b t (b t)).filter (fun j => j ≠ 0 ∧ b j = 3)).card ≤ 2 := by
  classical
  have hlocal := LowParentBlocks.low_block_height_three_card_le_two b t 1 t
    (fun j hj hj1 _ => (hparent j hj (by omega)).2) hstable
  have heq : ((visibleSet b t (b t)).filter
      (fun j => j ≠ 0 ∧ 1 ≤ j ∧ j ≤ t ∧ b j = 3)) =
      ((visibleSet b t (b t)).filter (fun j => j ≠ 0 ∧ b j = 3)) := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hj0, _, _, hj3⟩
      exact ⟨hj, hj0, hj3⟩
    · rintro ⟨hj, hj0, hj3⟩
      have hjt := ((mem_visibleSet b t (b t) j).1 hj).1
      exact ⟨hj, hj0, by omega, by omega, hj3⟩
  rwa [heq] at hlocal

/-- Direct low-parent capacity at an arbitrary finite target.  The only terrain
bound is on nonseed indices selected by the target fan. -/
theorem low_parent_fan_capacity
    (b : ℕ → ℕ) (t : ℕ)
    (ht : 1 ≤ t)
    (hstable : ∀ q, 1 ≤ q → q < t → ∀ j,
      Vis b q (b q - 1) j ↔ Vis b q (b q) j)
    (hparent : ∀ j, j ∈ visibleSet b t (b t) → j ≠ 0 →
      1 ≤ b j ∧ b j ≤ 3)
    (hcard : (visibleSet b t (b t)).card = b t)
    (hlarge : 3 < b t) :
    b t - 3 ≤ ∑ j ∈ resources b t, (3 - b j) := by
  have _ht : 0 < t := ht
  classical
  let P := visibleSet b t (b t)
  let H := P.filter (fun j => j ≠ 0 ∧ b j = 3)
  let R := resources b t
  have hH : H.card ≤ 2 := by
    simpa [H, P] using target_height_three_card_le_two b t hparent hstable
  have hsubset : P ⊆ insert 0 (H ∪ R) := by
    intro j hj
    have hjvis : Vis b t (b t) j := by simpa [P] using hj
    by_cases hj0 : j = 0
    · simp [hj0]
    have hjle : b j ≤ 3 := (hparent j (by simpa [P] using hj) hj0).2
    by_cases hjlow : b j < 3
    · have hjR : j ∈ R := by
        simpa [R] using (show j ∈ resources b t from
          (mem_resources b t j).2 ⟨hjvis, hj0, hjlow⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_union_right H hjR)
    · have hj3 : b j = 3 := by omega
      have hjH : j ∈ H := by simp [H, hj, hj0, hj3]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left R hjH)
  have hPcard : P.card = b t := by simpa [P] using hcard
  have hcover : P.card ≤ H.card + R.card + 1 := by
    calc
      P.card ≤ (insert 0 (H ∪ R)).card := Finset.card_le_card hsubset
      _ ≤ (H ∪ R).card + 1 := Finset.card_insert_le 0 (H ∪ R)
      _ ≤ H.card + R.card + 1 := Nat.add_le_add_right (Finset.card_union_le H R) 1
  have hR : b t - 3 ≤ R.card := by omega
  have hsum : R.card ≤ ∑ j ∈ R, (3 - b j) := by
    calc
      R.card = ∑ _j ∈ R, 1 := by simp
      _ ≤ ∑ j ∈ R, (3 - b j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjlow : b j < 3 := by
          have : j ∈ resources b t := by simpa [R] using hj
          exact ((mem_resources b t j).1 this).2.2
        omega
  simpa [R] using hR.trans hsum

/-- Canonical specialization, still conditional on this target's selected
nonseed parents being at most three. There is NO assertion that the hypothesis
holds at every target, nor any global distinctness across different targets. -/
theorem canonical_low_parent_fan_capacity (t : ℕ) (ht : 1 ≤ t)
    (hparent : ∀ j, j ∈ visibleSet term t (term t) → j ≠ 0 → term j ≤ 3)
    (hlarge : 3 < term t) :
    term t - 3 ≤ ∑ j ∈ resources term t, (3 - term j) := by
  apply low_parent_fan_capacity term t ht
  · intro q hq _ j
    exact canonical_unit_lowering q hq j
  · intro j hj hj0
    exact ⟨by have := term_pos (by omega : 0 < j); omega, hparent j hj hj0⟩
  · exact canonical_selected_card t
  · exact hlarge

end LowParentFan

#print axioms LowParentFan.seqPrefix_term_eq
#print axioms LowParentFan.visibleSet_term_eq
#print axioms LowParentFan.canonical_unit_lowering
#print axioms LowParentFan.canonical_selected_card
#print axioms LowParentFan.canonical_low_parent_fan_capacity
#print axioms LowParentBlocks.unselected_between_low_block_le_three
#print axioms LowParentBlocks.terrain_between_low_block_le_three
#print axioms LowParentBlocks.no_three_height_three_in_low_block
#print axioms LowParentBlocks.low_block_height_three_card_le_two
#print axioms LowParentFan.unselected_between_le_three
#print axioms LowParentFan.terrain_between_selected_le_three
#print axioms LowParentFan.target_height_three_card_le_two
#print axioms LowParentFan.low_parent_fan_capacity
