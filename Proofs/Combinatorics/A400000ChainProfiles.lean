module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000ChainProfiles

/-- Data for one block of a finite chain. Events and resources are distinct carriers;
`incoming` restricts allowed event subsets and `outgoing` is charged when forced. -/
structure Block (Event Resource : Type*) where
  demand : Event → ℕ
  capacity : Resource → ℕ
  incident : Event → Resource → Prop
  incoming : Finset Event
  outgoing : Finset Resource

variable {Event Resource : Type*} [Fintype Event] [Fintype Resource]

/-- Resources incident with at least one event in `Q`. -/
noncomputable def neighborhood (B : Block Event Resource) (Q : Finset Event) : Finset Resource := by
  classical
  exact Finset.univ.filter (fun r => ∃ e ∈ Q, B.incident e r)

/-- Signed reward of selecting `Q`, charging outgoing resources when `y` is true. -/
noncomputable def reward (B : Block Event Resource) (Q : Finset Event) (y : Bool) : ℤ := by
  classical
  exact
    (∑ e ∈ Q, (B.demand e : ℤ)) -
      ∑ r ∈ neighborhood B Q ∪ (if y then B.outgoing else ∅), (B.capacity r : ℤ)

/-- Event subsets allowed by the incoming-boundary choice `x`. -/
noncomputable def choices (B : Block Event Resource) (x : Bool) : Finset (Finset Event) := by
  classical
  exact Finset.univ.filter (fun Q => x = true ∨ Disjoint Q B.incoming)

omit [Fintype Resource] in
/-- The empty event set is always an allowed choice. -/
theorem choices_nonempty (B : Block Event Resource) (x : Bool) :
    (choices B x).Nonempty := by
  classical
  refine ⟨∅, ?_⟩
  simp [choices]

omit [Fintype Resource] in
@[simp] theorem mem_choices (B : Block Event Resource) (x : Bool) (Q : Finset Event) :
    Q ∈ choices B x ↔ x = true ∨ Disjoint Q B.incoming := by
  classical
  simp [choices]

omit [Fintype Event] in
@[simp] theorem mem_neighborhood (B : Block Event Resource) (Q : Finset Event) (r : Resource) :
    r ∈ neighborhood B Q ↔ ∃ e ∈ Q, B.incident e r := by
  classical
  simp [neighborhood]

/-- Maximum local signed reward over the choices allowed by `x`. -/
noncomputable def profile (B : Block Event Resource) (x y : Bool) : ℤ :=
  (choices B x).sup' (choices_nonempty B x) (fun Q => reward B Q y)

theorem reward_le_profile (B : Block Event Resource) (Q : Finset Event) (x y : Bool)
    (hQ : x = true ∨ Disjoint Q B.incoming) :
    reward B Q y ≤ profile B x y := by
  classical
  exact Finset.le_sup' (fun T => reward B T y) (mem_choices B x Q |>.2 hQ)

theorem exists_profile_eq_reward (B : Block Event Resource) (x y : Bool) :
    ∃ Q, (x = true ∨ Disjoint Q B.incoming) ∧ profile B x y = reward B Q y := by
  classical
  obtain ⟨Q, hQ, hmax⟩ :=
    Finset.exists_mem_eq_sup' (choices_nonempty B x) (fun T => reward B T y)
  exact ⟨Q, (mem_choices B x Q).1 hQ, hmax⟩

omit [Fintype Event] in
private theorem reward_false_eq [DecidableEq Resource]
    (B : Block Event Resource) (Q : Finset Event) :
    reward B Q false =
      (∑ e ∈ Q, (B.demand e : ℤ)) -
        ∑ r ∈ neighborhood B Q, (B.capacity r : ℤ) := by
  classical
  simpa [reward, neighborhood, Finset.union_empty]

omit [Fintype Event] in
private theorem reward_true_eq [DecidableEq Resource]
    (B : Block Event Resource) (Q : Finset Event) :
    reward B Q true =
      (∑ e ∈ Q, (B.demand e : ℤ)) -
        ∑ r ∈ neighborhood B Q ∪ B.outgoing, (B.capacity r : ℤ) := by
  simp [reward]
  apply Finset.sum_congr
  · ext r
    simp
  · intro r _
    rfl

omit [Fintype Event] [Fintype Resource] in
private theorem capacity_sum_mono (B : Block Event Resource)
    {S T : Finset Resource} (hST : S ⊆ T) :
    (∑ r ∈ S, (B.capacity r : ℤ)) ≤ ∑ r ∈ T, (B.capacity r : ℤ) := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun r _ _ => Int.natCast_nonneg (B.capacity r))

omit [Fintype Event] in
private theorem neighborhood_inter_subset [DecidableEq Event] [DecidableEq Resource]
    (B : Block Event Resource)
    (U V : Finset Event) :
    neighborhood B (U ∩ V) ⊆ neighborhood B U ∩ neighborhood B V := by
  classical
  intro r hr
  obtain ⟨e, he, her⟩ := (mem_neighborhood B (U ∩ V) r).1 hr
  have heU : e ∈ U := (Finset.mem_inter.1 he).1
  have heV : e ∈ V := (Finset.mem_inter.1 he).2
  exact Finset.mem_inter.2 ⟨(mem_neighborhood B U r).2 ⟨e, heU, her⟩,
    (mem_neighborhood B V r).2 ⟨e, heV, her⟩⟩

omit [Fintype Event] in
private theorem neighborhood_union [DecidableEq Event] [DecidableEq Resource]
    (B : Block Event Resource) (U V : Finset Event) :
    neighborhood B (U ∪ V) = neighborhood B U ∪ neighborhood B V := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨e, he, her⟩ := (mem_neighborhood B (U ∪ V) r).1 hr
    rcases Finset.mem_union.1 he with heU | heV
    · exact Finset.mem_union_left _ ((mem_neighborhood B U r).2 ⟨e, heU, her⟩)
    · exact Finset.mem_union_right _ ((mem_neighborhood B V r).2 ⟨e, heV, her⟩)
  · intro hr
    rcases Finset.mem_union.1 hr with hrU | hrV
    · obtain ⟨e, heU, her⟩ := (mem_neighborhood B U r).1 hrU
      exact (mem_neighborhood B (U ∪ V) r).2 ⟨e, Finset.mem_union_left _ heU, her⟩
    · obtain ⟨e, heV, her⟩ := (mem_neighborhood B V r).1 hrV
      exact (mem_neighborhood B (U ∪ V) r).2 ⟨e, Finset.mem_union_right _ heV, her⟩

omit [Fintype Event] in
private theorem reward_cross [DecidableEq Event] [DecidableEq Resource]
    (B : Block Event Resource) (U V : Finset Event) :
    reward B U false + reward B V true ≤
      reward B (U ∩ V) false + reward B (U ∪ V) true := by
  classical
  have hNsub : neighborhood B (U ∩ V) ⊆
      neighborhood B U ∩ (neighborhood B V ∪ B.outgoing) := by
    intro r hr
    have hr' := neighborhood_inter_subset B U V hr
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hr').1,
      Finset.mem_union_left _ (Finset.mem_inter.1 hr').2⟩
  have hcapSub := capacity_sum_mono B hNsub
  have hcost :
      (∑ r ∈ neighborhood B (U ∩ V), (B.capacity r : ℤ)) +
          ∑ r ∈ neighborhood B (U ∪ V) ∪ B.outgoing, (B.capacity r : ℤ) ≤
        (∑ r ∈ neighborhood B U, (B.capacity r : ℤ)) +
          ∑ r ∈ neighborhood B V ∪ B.outgoing, (B.capacity r : ℤ) := by
    calc
      (∑ r ∈ neighborhood B (U ∩ V), (B.capacity r : ℤ)) +
            ∑ r ∈ neighborhood B (U ∪ V) ∪ B.outgoing, (B.capacity r : ℤ) =
          (∑ r ∈ neighborhood B (U ∩ V), (B.capacity r : ℤ)) +
            ∑ r ∈ neighborhood B U ∪ (neighborhood B V ∪ B.outgoing),
              (B.capacity r : ℤ) := by rw [neighborhood_union, Finset.union_assoc]
      _ ≤ (∑ r ∈ neighborhood B U ∩ (neighborhood B V ∪ B.outgoing),
              (B.capacity r : ℤ)) +
            ∑ r ∈ neighborhood B U ∪ (neighborhood B V ∪ B.outgoing),
              (B.capacity r : ℤ) := add_le_add hcapSub (le_refl _)
      _ = (∑ r ∈ neighborhood B U ∪ (neighborhood B V ∪ B.outgoing),
              (B.capacity r : ℤ)) +
            ∑ r ∈ neighborhood B U ∩ (neighborhood B V ∪ B.outgoing),
              (B.capacity r : ℤ) := add_comm _ _
      _ = (∑ r ∈ neighborhood B U, (B.capacity r : ℤ)) +
            ∑ r ∈ neighborhood B V ∪ B.outgoing, (B.capacity r : ℤ) :=
        Finset.sum_union_inter
  have hdemand :
      (∑ e ∈ U, (B.demand e : ℤ)) + ∑ e ∈ V, (B.demand e : ℤ) =
        (∑ e ∈ U ∩ V, (B.demand e : ℤ)) + ∑ e ∈ U ∪ V, (B.demand e : ℤ) := by
    rw [add_comm (∑ e ∈ U ∩ V, (B.demand e : ℤ))]
    exact (Finset.sum_union_inter).symm
  rw [reward_false_eq, reward_true_eq, reward_false_eq, reward_true_eq]
  omega

/-- The empty choice witnesses that the unconstrained-zero-boundary profile is nonnegative. -/
theorem profile_false_false_nonneg (B : Block Event Resource) :
    0 ≤ profile B false false := by
  classical
  have h := reward_le_profile B ∅ false false
    (Or.inr (Finset.disjoint_empty_left B.incoming))
  simpa [reward, neighborhood, Finset.union_empty] using h

/-- Allowing events incident with the incoming boundary cannot decrease the profile. -/
theorem profile_incoming_mono (B : Block Event Resource) (y : Bool) :
    profile B false y ≤ profile B true y := by
  obtain ⟨Q, _, hQ⟩ := exists_profile_eq_reward B false y
  rw [hQ]
  exact reward_le_profile B Q true y (Or.inl rfl)

/-- Charging the outgoing boundary cannot increase the profile. -/
theorem profile_outgoing_antitone (B : Block Event Resource) (x : Bool) :
    profile B x true ≤ profile B x false := by
  classical
  obtain ⟨Q, hQ, hmax⟩ := exists_profile_eq_reward B x true
  rw [hmax]
  apply le_trans ?_ (reward_le_profile B Q x false hQ)
  rw [reward_true_eq, reward_false_eq]
  have hcap := capacity_sum_mono B (Finset.subset_union_left :
    neighborhood B Q ⊆ neighborhood B Q ∪ B.outgoing)
  omega

/-- The four local profiles obey the Boolean supermodular inequality. -/
theorem profile_supermodular (B : Block Event Resource) :
    profile B false true + profile B true false ≤
      profile B false false + profile B true true := by
  classical
  obtain ⟨U, _, hU⟩ := exists_profile_eq_reward B true false
  obtain ⟨V, hV, hVmax⟩ := exists_profile_eq_reward B false true
  have hVdisj : Disjoint V B.incoming := hV.resolve_left (by simp)
  have hInterDisj : Disjoint (U ∩ V) B.incoming := by
    exact hVdisj.mono_left Finset.inter_subset_right
  calc
    profile B false true + profile B true false =
        reward B V true + reward B U false := by rw [hVmax, hU]
    _ = reward B U false + reward B V true := add_comm _ _
    _ ≤ reward B (U ∩ V) false + reward B (U ∪ V) true := reward_cross B U V
    _ ≤ profile B false false + profile B true true :=
      add_le_add
        (reward_le_profile B (U ∩ V) false false (Or.inr hInterDisj))
        (reward_le_profile B (U ∪ V) true true (Or.inl rfl))


/-- The all-zero-boundary local deficiency. -/
noncomputable def alpha (B : Block Event Resource) : ℤ := profile B false false

/-- The gain from allowing incoming-terminal events. -/
noncomputable def beta (B : Block Event Resource) : ℤ :=
  profile B true false - profile B false false

/-- The cost of forcing the outgoing terminals. -/
noncomputable def gamma (B : Block Event Resource) : ℤ :=
  profile B false false - profile B false true

/-- The Boolean interaction coefficient of a local profile. -/
noncomputable def eta (B : Block Event Resource) : ℤ :=
  profile B true true - profile B true false - profile B false true + profile B false false

theorem alpha_nonneg (B : Block Event Resource) : 0 ≤ alpha B :=
  profile_false_false_nonneg B

theorem beta_nonneg (B : Block Event Resource) : 0 ≤ beta B :=
  sub_nonneg.mpr (profile_incoming_mono B false)

theorem gamma_nonneg (B : Block Event Resource) : 0 ≤ gamma B :=
  sub_nonneg.mpr (profile_outgoing_antitone B false)

theorem eta_nonneg (B : Block Event Resource) : 0 ≤ eta B := by
  have h := profile_supermodular B
  unfold eta
  omega

theorem eta_le_gamma (B : Block Event Resource) : eta B ≤ gamma B := by
  have h := profile_outgoing_antitone B true
  unfold eta gamma
  omega

/-- Exact Boolean-polynomial reconstruction of the four signed profile values. -/
theorem profile_eq_coefficients (B : Block Event Resource) (x y : Bool) :
    profile B x y = alpha B + (if x then beta B else 0) -
      (if y then gamma B else 0) + (if x && y then eta B else 0) := by
  cases x <;> cases y
  all_goals dsimp [alpha, beta, gamma, eta]
  all_goals ring

/-- Edge score of a Boolean word on the vertices of a chain. -/
def wordScore {K : ℕ} (f : Fin K → Bool → Bool → ℤ)
    (b : Fin (K + 1) → Bool) : ℤ :=
  ∑ i, f i (b i.castSucc) (b i.succ)

/-- Both endpoint vertices are false, including the coincident endpoints for `K = 0`. -/
def ValidSentinel {K : ℕ} (b : Fin (K + 1) → Bool) : Prop :=
  b 0 = false ∧ b (Fin.last K) = false

/-- True precisely at vertex indices in the inclusive interval `[p,q]`. -/
def singleRun {K : ℕ} (p q : ℕ) (j : Fin (K + 1)) : Bool :=
  decide (p ≤ j.val ∧ j.val ≤ q)

/-- A nonempty true run strictly between the two sentinels. -/
def ValidRun (K p q : ℕ) : Prop := 1 ≤ p ∧ p ≤ q ∧ q < K

private def natRun (p q j : ℕ) : Bool := decide (p ≤ j ∧ j ≤ q)
private def natScore (g : ℕ → Bool → Bool → ℤ) (b : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, g i (b i) (b (i + 1))

/-- Split at the last false vertex before the right sentinel. The last block is either
one false-false edge, or exactly one nonempty true interval. -/
private theorem natScore_nonpos {K : ℕ} (g : ℕ → Bool → Bool → ℤ)
    (hzero : ∀ i < K, g i false false = 0)
    (hrun : ∀ p q, ValidRun K p q → natScore g (natRun p q) K ≤ 0)
    (b : ℕ → Bool) (hleft : b 0 = false) (hright : b K = false) :
    natScore g b K ≤ 0 := by
  classical
  have hprefixAll : ∀ n, n ≤ K → b n = false → natScore g b n ≤ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hbn
      by_cases hn0 : n = 0
      · subst n
        simp [natScore]
      have hnpos : 0 < n := by omega
      let s := (Finset.range n).filter (fun j => b j = false)
      have hs : s.Nonempty := ⟨0, by simp [s, hnpos, hleft]⟩
      let p := s.max' hs
      have hp_mem : p ∈ s := Finset.max'_mem s hs
      have hp : p < n := (Finset.mem_filter.mp hp_mem).1 |> Finset.mem_range.mp
      have hbp : b p = false := (Finset.mem_filter.mp hp_mem).2
      have hmid : ∀ j, p < j → j < n → b j = true := by
        intro j hpj hjn
        apply Bool.eq_true_of_not_eq_false
        intro hj
        have hmem : j ∈ s := by simp [s, hjn, hj]
        have hle : j ≤ p := Finset.le_max' s j hmem
        omega
      have hprefix : natScore g b p ≤ 0 := ih p hp (by omega) hbp
      have hblock : (∑ i ∈ Finset.Ico p n, g i (b i) (b (i + 1))) ≤ 0 := by
        by_cases hadj : n = p + 1
        · have hnxt : b (p + 1) = false := by simpa [hadj] using hbn
          simp [hadj, hbp, hnxt, hzero p (by omega)]
        · have hvalid : ValidRun K (p + 1) (n - 1) := by
            unfold ValidRun
            omega
          have hagree : ∀ j, p ≤ j → j ≤ n → natRun (p + 1) (n - 1) j = b j := by
            intro j hpj hjn
            by_cases hjp : j = p
            · subst j
              simp [natRun, hbp]
            by_cases hjn' : j = n
            · subst j
              have : ¬ n ≤ n - 1 := by omega
              simp [natRun, this, hbn]
            have ht : b j = true := hmid j (by omega) (by omega)
            simp [natRun, show p + 1 ≤ j by omega, show j ≤ n - 1 by omega, ht]
          have hscore : natScore g (natRun (p + 1) (n - 1)) K =
              ∑ i ∈ Finset.Ico p n, g i (b i) (b (i + 1)) := by
            unfold natScore
            calc
              _ = ∑ i ∈ Finset.Ico p n,
                  g i (natRun (p + 1) (n - 1) i) (natRun (p + 1) (n - 1) (i + 1)) := by
                symm
                apply Finset.sum_subset
                · intro i hi
                  simp only [Finset.mem_Ico] at hi
                  exact Finset.mem_range.mpr (by omega)
                · intro i hi hnot
                  have hiK : i < K := Finset.mem_range.mp hi
                  have hout : i < p ∨ n ≤ i := by
                    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
                    omega
                  have hi0 : natRun (p + 1) (n - 1) i = false := by
                    have : ¬ (p + 1 ≤ i ∧ i ≤ n - 1) := by omega
                    exact decide_eq_false this
                  have hi1 : natRun (p + 1) (n - 1) (i + 1) = false := by
                    have : ¬ (p + 1 ≤ i + 1 ∧ i + 1 ≤ n - 1) := by omega
                    exact decide_eq_false this
                  rw [hi0, hi1, hzero i hiK]
              _ = _ := by
                apply Finset.sum_congr rfl
                intro i hi
                have hi' := Finset.mem_Ico.mp hi
                rw [hagree i (by omega) (by omega), hagree (i + 1) (by omega) (by omega)]
          rw [← hscore]
          exact hrun _ _ hvalid
      have hsplit := Finset.sum_range_add_sum_Ico (fun i => g i (b i) (b (i + 1)))
        (show p ≤ n by omega)
      unfold natScore at hprefix ⊢
      rw [← hsplit]
      omega
  exact hprefixAll K le_rfl hright

/-- The inclusive run lies strictly between the sentinel vertices. -/
theorem singleRun_validSentinel {K p q : ℕ} (h : ValidRun K p q) :
    ValidSentinel (singleRun (K := K) p q) := by
  rcases h with ⟨hp, hpq, hq⟩
  constructor
  · simp [singleRun, show ¬ p ≤ 0 by omega]
  · simp [singleRun, show ¬ K ≤ q by omega]

private theorem wordScore_eq_natScore {K : ℕ}
    (f : Fin K → Bool → Bool → ℤ) (b : Fin (K + 1) → Bool)
    (g : ℕ → Bool → Bool → ℤ) (c : ℕ → Bool)
    (hg : ∀ i : Fin K, g i.val = f i)
    (hc : ∀ j : Fin (K + 1), c j.val = b j) :
    wordScore f b = natScore g c K := by
  unfold wordScore natScore
  rw [← Fin.sum_univ_eq_sum_range (fun i => g i (c i) (c (i + 1))) K]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hg i, ← hc i.castSucc, ← hc i.succ]
  rfl

/-- Sufficiency uses splitting at false vertices and requires no inequality between
any of the four pairwise scores. Only the false-false baseline is fixed to zero. -/
theorem wordScore_nonpos_of_singleRuns {K : ℕ}
    (f : Fin K → Bool → Bool → ℤ)
    (hzero : ∀ i, f i false false = 0)
    (hrun : ∀ p q, ValidRun K p q → wordScore f (singleRun p q) ≤ 0)
    (b : Fin (K + 1) → Bool) (hb : ValidSentinel b) : wordScore f b ≤ 0 := by
  let g : ℕ → Bool → Bool → ℤ := fun i =>
    if hi : i < K then f ⟨i, hi⟩ else fun _ _ => 0
  let c : ℕ → Bool := fun j =>
    if hj : j < K + 1 then b ⟨j, hj⟩ else false
  have hg (i : Fin K) : g i.val = f i := by simp [g, i.isLt]
  have hc (j : Fin (K + 1)) : c j.val = b j := by
    dsimp only [c]
    rw [dite_eq_left j.isLt]
  rw [wordScore_eq_natScore f b g c hg hc]
  apply natScore_nonpos g
  · intro i hi
    simpa [g, hi] using hzero ⟨i, hi⟩
  · intro p q hpq
    rw [← wordScore_eq_natScore f (singleRun p q) g (natRun p q) hg
      (fun j => rfl)]
    exact hrun p q hpq
  · change c (0 : Fin (K + 1)).val = false
    rw [hc]
    exact hb.1
  · change c (Fin.last K).val = false
    rw [hc]
    exact hb.2

/-- The constant-false test word forces every nonnegative baseline edge score to vanish. -/
theorem baseline_zero_of_all_nonpos {K : ℕ}
    (f : Fin K → Bool → Bool → ℤ)
    (hbase : ∀ i, 0 ≤ f i false false)
    (hall : ∀ b : Fin (K + 1) → Bool,
      b 0 = false → b (Fin.last K) = false → wordScore f b ≤ 0) :
    ∀ i, f i false false = 0 := by
  let b0 : Fin (K + 1) → Bool := fun _ => false
  have hle : wordScore f b0 ≤ 0 := hall b0 (by simp [b0]) (by simp [b0])
  have hnonneg : 0 ≤ wordScore f b0 := by
    unfold wordScore
    apply Finset.sum_nonneg
    intro i hi
    simpa [b0] using hbase i
  have heq : wordScore f b0 = 0 := le_antisymm hle hnonneg
  have hsum : (∑ i : Fin K, f i false false) = 0 := by
    simpa [wordScore, b0] using heq
  intro i
  exact
    ((Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun j : Fin K => f j false false)
      (by
        intro j hj
        exact hbase j)).mp hsum) i (Finset.mem_univ i)

/-- Exact single-run criterion, for every chain length, including zero and one. -/
theorem all_sentinel_words_nonpos_iff {K : ℕ}
    (f : Fin K → Bool → Bool → ℤ)
    (hbase : ∀ i, 0 ≤ f i false false) :
    (∀ b : Fin (K + 1) → Bool, ValidSentinel b → wordScore f b ≤ 0) ↔
      (∀ i, f i false false = 0) ∧
      (∀ p q, ValidRun K p q → wordScore f (singleRun p q) ≤ 0) := by
  constructor
  · intro hall
    constructor
    · apply baseline_zero_of_all_nonpos f hbase
      intro b hleft hright
      exact hall b ⟨hleft, hright⟩
    · intro p q hpq
      exact hall _ (singleRun_validSentinel hpq)
  · rintro ⟨hzero, hrun⟩ b hb
    exact wordScore_nonpos_of_singleRuns f hzero hrun b hb


open Finset
open scoped BigOperators

section Chain
variable {K : ℕ} {Event Resource : Fin K → Type*}
variable [∀ i, Fintype (Event i)] [∀ i, Fintype (Resource i)]

/-- A global event subset, represented by its intersections with disjoint blocks. -/
abbrev Selection (Event : Fin K → Type*) := ∀ i, Finset (Event i)

/-- Same-block incidence and the sole allowed adjacent-block rectangle. -/
def Eligible (B : ∀ i, Block (Event i) (Resource i))
    (i : Fin K) (r : Resource i) (j : Fin K) (e : Event j) : Prop :=
  (∃ h : j = i, (B i).incident (h ▸ e) r) ∨
    (j.val = i.val + 1 ∧ r ∈ (B i).outgoing ∧ e ∈ (B j).incoming)

/-- Whether the next event block meets its incoming terminal set. -/
def Crosses (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) (i : Fin K) : Prop :=
  ∃ j : Fin K, j.val = i.val + 1 ∧ ¬Disjoint (Q j) (B j).incoming

/-- Deduplicated resource neighborhood, resolved in resource block `i`. -/
noncomputable def globalNeighborhood (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) (i : Fin K) : Finset (Resource i) := by
  classical
  exact neighborhood (B i) (Q i) ∪ if Crosses B Q i then (B i).outgoing else ∅

omit [∀ i, Fintype (Event i)] in
@[simp] theorem mem_globalNeighborhood (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) (i : Fin K) (r : Resource i) :
    r ∈ globalNeighborhood B Q i ↔
      ∃ j : Fin K, ∃ e ∈ Q j, Eligible B i r j e := by
  classical
  simp only [globalNeighborhood, mem_union, mem_neighborhood]
  constructor
  · rintro (⟨e, he, hr⟩ | hr)
    · exact ⟨i, e, he, Or.inl ⟨rfl, hr⟩⟩
    · split_ifs at hr with h
      · obtain ⟨j, hj, hd⟩ := h
        obtain ⟨e, he, ht⟩ := Finset.not_disjoint_iff.mp hd
        exact ⟨j, e, he, Or.inr ⟨hj, hr, ht⟩⟩
      · exact False.elim (Finset.notMem_empty r hr)
  · rintro ⟨j, e, he, (⟨h, hr⟩ | ⟨hj, hr, ht⟩)⟩
    · subst j
      exact Or.inl ⟨e, he, hr⟩
    · right
      have hc : Crosses B Q i := ⟨j, hj, Finset.not_disjoint_iff.mpr ⟨e, he, ht⟩⟩
      simpa [hc] using hr

/-- Signed Hall deficiency; resource capacities are charged once per physical resource. -/
noncomputable def deficiency (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) : ℤ :=
  ∑ i, ((∑ e ∈ Q i, ((B i).demand e : ℤ)) -
    ∑ r ∈ globalNeighborhood B Q i, ((B i).capacity r : ℤ))

/-- The blockwise representation of maximum Hall deficiency, including the empty event subset. -/
noncomputable def maxBlockDeficiency (B : ∀ i, Block (Event i) (Resource i)) : ℤ := by
  classical
  exact Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Selection Event)).Nonempty)
    (deficiency B)

/-- Boundary bit words, with a false sentinel at each end. -/
def ValidBits (b : Fin (K + 1) → Bool) : Prop := b 0 = false ∧ b (Fin.last K) = false

noncomputable def bitWords (K : ℕ) : Finset (Fin (K + 1) → Bool) := by
  classical
  exact Finset.univ.filter ValidBits

lemma bitWords_nonempty (K : ℕ) : (bitWords K).Nonempty := by
  classical
  exact ⟨fun _ => false, by simp [bitWords, ValidBits]⟩

/-- The sum of local two-port profiles with the prescribed adjacent boundary bits. -/
noncomputable def profileScore (B : ∀ i, Block (Event i) (Resource i))
    (b : Fin (K + 1) → Bool) : ℤ :=
  ∑ i, profile (B i) (b i.castSucc) (b i.succ)

noncomputable def maxProfileScore (B : ∀ i, Block (Event i) (Resource i)) : ℤ := by
  classical
  exact (bitWords K).sup' (bitWords_nonempty K) (profileScore B)

/-- The bits induced by a global event subset, with an extra false terminal bit. -/
noncomputable def inducedBits (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) (j : Fin (K + 1)) : Bool := by
  classical
  exact if h : j.val < K then decide (¬Disjoint (Q ⟨j.val, h⟩) (B ⟨j.val, h⟩).incoming) else false

omit [∀ i, Fintype (Event i)] [∀ i, Fintype (Resource i)] in
@[simp] theorem inducedBits_castSucc (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) (i : Fin K) :
    inducedBits B Q i.castSucc = true ↔ ¬Disjoint (Q i) (B i).incoming := by
  classical
  simp [inducedBits, i.isLt]

omit [∀ i, Fintype (Event i)] [∀ i, Fintype (Resource i)] in
theorem inducedBits_valid (B : ∀ i, Block (Event i) (Resource i))
    (hfirst : ∀ i : Fin K, i.val = 0 → (B i).incoming = ∅)
    (Q : Selection Event) : ValidBits (inducedBits B Q) := by
  classical
  constructor
  · by_cases h : 0 < K
    · have hz : (B ⟨0, h⟩).incoming = ∅ := hfirst ⟨0, h⟩ rfl
      simp [inducedBits, h, hz]
      exact Finset.disjoint_empty_right _
    · simp [inducedBits, h]
  · simp [inducedBits]

omit [∀ i, Fintype (Event i)] [∀ i, Fintype (Resource i)] in
theorem crosses_iff_inducedBits (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) (i : Fin K) :
    Crosses B Q i ↔ inducedBits B Q i.succ = true := by
  classical
  simp only [inducedBits, Fin.val_succ]
  split_ifs with h
  · simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hd⟩
      have he : j = ⟨i.val + 1, h⟩ := Fin.ext hj
      cases he
      exact hd
    · intro hd
      exact ⟨⟨i.val + 1, h⟩, rfl, hd⟩
  · simp only [iff_false]
    rintro ⟨j, hj, -⟩
    omega

omit [∀ i, Fintype (Event i)] in
theorem deficiency_eq_induced_reward (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) :
    deficiency B Q = ∑ i, reward (B i) (Q i) (inducedBits B Q i.succ) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  simp only [reward, globalNeighborhood]
  congr 2
  rw [crosses_iff_inducedBits]
  cases inducedBits B Q i.succ <;> simp

/-- Every global subset gives a profile word whose score is at least its deficiency. -/
theorem deficiency_le_profileScore (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) : deficiency B Q ≤ profileScore B (inducedBits B Q) := by
  classical
  rw [deficiency_eq_induced_reward]
  apply Finset.sum_le_sum
  intro i hi
  apply reward_le_profile
  by_cases hd : Disjoint (Q i) (B i).incoming
  · exact Or.inr hd
  · exact Or.inl ((inducedBits_castSucc B Q i).mpr hd)

open Classical in
omit [∀ i, Fintype (Event i)] in
/-- If a profile word is feasible for local selections, forced costs cover all global edges. -/
theorem globalNeighborhood_subset_forced (B : ∀ i, Block (Event i) (Resource i))
    (b : Fin (K + 1) → Bool)
    (Q : Selection Event)
    (hQ : ∀ i, b i.castSucc = true ∨ Disjoint (Q i) (B i).incoming)
    (i : Fin K) :
    globalNeighborhood B Q i ⊆
      neighborhood (B i) (Q i) ∪ if b i.succ then (B i).outgoing else ∅ := by
  classical
  intro r hr
  simp only [globalNeighborhood, mem_union] at hr ⊢
  rcases hr with hr | hr
  · exact Or.inl hr
  · right
    split_ifs at hr with hc
    · obtain ⟨j, hj, hd⟩ := hc
      have he : j.castSucc = i.succ := Fin.ext hj
      have hbit : b i.succ = true := by
        rcases hQ j with hbit | hdis
        · simpa only [he] using hbit
        · exact False.elim (hd hdis)
      simp [hbit, hr]
    · exact False.elim (Finset.notMem_empty r hr)

omit [∀ i, Fintype (Event i)] in
/-- Arbitrary feasible local selections never undercharge actual global capacity. -/
theorem sum_reward_le_deficiency (B : ∀ i, Block (Event i) (Resource i))
    (b : Fin (K + 1) → Bool)
    (Q : Selection Event)
    (hQ : ∀ i, b i.castSucc = true ∨ Disjoint (Q i) (B i).incoming) :
    (∑ i, reward (B i) (Q i) (b i.succ)) ≤ deficiency B Q := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  apply sub_le_sub_left
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (globalNeighborhood_subset_forced B b Q hQ i) (by intros; positivity)

/-- Exact compression of the maximum global signed deficiency into two-port profiles. -/
theorem maxBlockDeficiency_eq_maxProfileScore
    (B : ∀ i, Block (Event i) (Resource i))
    (hfirst : ∀ i : Fin K, i.val = 0 → (B i).incoming = ∅) :
    maxBlockDeficiency B = maxProfileScore B := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro Q hQ
    apply (deficiency_le_profileScore B Q).trans
    apply Finset.le_sup'
    simp only [bitWords, mem_filter, mem_univ, true_and]
    exact inducedBits_valid B hfirst Q
  · apply Finset.sup'_le
    intro b hb
    choose Q hQ hmax using fun i => exists_profile_eq_reward (B i) (b i.castSucc) (b i.succ)
    have heq : profileScore B b = ∑ i, reward (B i) (Q i) (b i.succ) := by
      exact Finset.sum_congr rfl (fun i hi => hmax i)
    rw [heq]
    apply (sum_reward_le_deficiency B b Q hQ).trans
    exact Finset.le_sup' (deficiency B) (Finset.mem_univ Q)

/-- The ordinary global event subset corresponding to a blockwise selection. -/
noncomputable def eventSet (Q : Selection Event) : Finset (Σ i, Event i) :=
  Finset.univ.sigma Q

/-- Intersections of an ordinary global event subset with the disjoint blocks. -/
noncomputable def selectionOfEventSet (Q : Finset (Σ i, Event i)) : Selection Event := by
  classical
  exact fun i => Finset.univ.filter fun e => (⟨i, e⟩ : Σ i, Event i) ∈ Q

@[simp] theorem eventSet_selectionOfEventSet (Q : Finset (Σ i, Event i)) :
    eventSet (selectionOfEventSet Q) = Q := by
  classical
  ext ⟨i, e⟩
  simp [eventSet, selectionOfEventSet]

@[simp] theorem selectionOfEventSet_eventSet (Q : Selection Event) :
    selectionOfEventSet (eventSet Q) = Q := by
  classical
  funext i
  ext e
  simp [eventSet, selectionOfEventSet]

/-- The global deduplicated neighborhood for the actual incidence relation. -/
noncomputable def totalNeighborhood (B : ∀ i, Block (Event i) (Resource i))
    (Q : Finset (Σ i, Event i)) : Finset (Σ i, Resource i) := by
  classical
  exact Finset.univ.filter fun r => ∃ e ∈ Q, Eligible B r.1 r.2 e.1 e.2

/-- The standard signed Hall deficiency of an arbitrary subset of the global event carrier. -/
noncomputable def hallDeficiency (B : ∀ i, Block (Event i) (Resource i))
    (Q : Finset (Σ i, Event i)) : ℤ :=
  (∑ e ∈ Q, ((B e.1).demand e.2 : ℤ)) -
    ∑ r ∈ totalNeighborhood B Q, ((B r.1).capacity r.2 : ℤ)

/-- Maximum deficiency over all subsets of the global event carrier, including the empty subset. -/
noncomputable def maxDeficiency (B : ∀ i, Block (Event i) (Resource i)) : ℤ := by
  classical
  exact Finset.univ.sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Finset (Σ i, Event i))).Nonempty)
    (hallDeficiency B)

omit [∀ i, Fintype (Event i)] in
/-- The blockwise neighborhood is exactly the ordinary graph neighborhood, not a proxy graph. -/
theorem totalNeighborhood_eventSet (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) :
    totalNeighborhood B (eventSet Q) = Finset.univ.sigma (globalNeighborhood B Q) := by
  classical
  ext ⟨i, r⟩
  simp only [totalNeighborhood, mem_filter, mem_univ, true_and, mem_sigma,
    mem_globalNeighborhood, Sigma.exists, eventSet]

omit [∀ i, Fintype (Event i)] in
/-- The signed global deficiency decomposes over disjoint physical resource blocks. -/
theorem hallDeficiency_eventSet (B : ∀ i, Block (Event i) (Resource i))
    (Q : Selection Event) : hallDeficiency B (eventSet Q) = deficiency B Q := by
  classical
  unfold hallDeficiency
  rw [totalNeighborhood_eventSet]
  simp [eventSet, Finset.sum_sigma, deficiency, Finset.sum_sub_distrib]

theorem maxDeficiency_eq_maxBlockDeficiency
    (B : ∀ i, Block (Event i) (Resource i)) :
    maxDeficiency B = maxBlockDeficiency B := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro Q hQ
    have he := hallDeficiency_eventSet B (selectionOfEventSet Q)
    rw [eventSet_selectionOfEventSet] at he
    rw [he]
    exact Finset.le_sup' (deficiency B) (Finset.mem_univ _)
  · apply Finset.sup'_le
    intro Q hQ
    rw [← hallDeficiency_eventSet B Q]
    exact Finset.le_sup' (hallDeficiency B) (Finset.mem_univ _)

/-- Exact finite-chain compression for ordinary signed Hall deficiency.

The only non-local edges are the adjacent bicliques `outgoing_i × incoming_(i+1)`.
The first incoming terminal set is empty; no condition is needed on the last
outgoing set because the last boundary bit is false. Empty blocks and `K = 0`
are allowed. Capacities and demands are natural, cast to integers before subtraction. -/
theorem maxDeficiency_eq_maxProfileScore
    (B : ∀ i, Block (Event i) (Resource i))
    (hfirst : ∀ i : Fin K, i.val = 0 → (B i).incoming = ∅) :
    maxDeficiency B = maxProfileScore B := by
  rw [maxDeficiency_eq_maxBlockDeficiency, maxBlockDeficiency_eq_maxProfileScore B hfirst]

omit [∀ i, Fintype (Event i)] in
@[simp] theorem hallDeficiency_empty (B : ∀ i, Block (Event i) (Resource i)) :
    hallDeficiency B ∅ = 0 := by
  classical
  simp [hallDeficiency, totalNeighborhood]

theorem hallDeficiency_le_maxDeficiency (B : ∀ i, Block (Event i) (Resource i))
    (Q : Finset (Σ i, Event i)) : hallDeficiency B Q ≤ maxDeficiency B := by
  classical
  exact Finset.le_sup' (hallDeficiency B) (Finset.mem_univ Q)

theorem maxDeficiency_nonneg (B : ∀ i, Block (Event i) (Resource i)) :
    0 ≤ maxDeficiency B := by
  rw [← hallDeficiency_empty B]
  exact hallDeficiency_le_maxDeficiency B ∅

/-- Weighted Hall inequalities for every global event subset. -/
def Hall (B : ∀ i, Block (Event i) (Resource i)) : Prop :=
  ∀ Q : Finset (Σ i, Event i), hallDeficiency B Q ≤ 0

theorem hall_iff_maxDeficiency_eq_zero (B : ∀ i, Block (Event i) (Resource i)) :
    Hall B ↔ maxDeficiency B = 0 := by
  classical
  constructor
  · intro h
    exact le_antisymm (Finset.sup'_le _ _ fun Q _ => h Q) (maxDeficiency_nonneg B)
  · intro h Q
    exact (hallDeficiency_le_maxDeficiency B Q).trans_eq h

/-- Exact Hall criterion in terms of all sentinel profile words. -/
theorem hall_iff_all_profileScore_nonpos
    (B : ∀ i, Block (Event i) (Resource i))
    (hfirst : ∀ i : Fin K, i.val = 0 → (B i).incoming = ∅) :
    Hall B ↔ ∀ b, ValidBits b → profileScore B b ≤ 0 := by
  classical
  rw [hall_iff_maxDeficiency_eq_zero]
  constructor
  · intro h b hb
    have hm : profileScore B b ≤ maxProfileScore B :=
      Finset.le_sup' (profileScore B) (by simp [bitWords, hb])
    rw [← maxDeficiency_eq_maxProfileScore B hfirst, h] at hm
    exact hm
  · intro h
    apply le_antisymm _ (maxDeficiency_nonneg B)
    rw [maxDeficiency_eq_maxProfileScore B hfirst]
    exact Finset.sup'_le _ _ fun b hb => h b ((Finset.mem_filter.mp hb).2)

/-- Exact critical-interval Hall criterion. After every local baseline vanishes,
it suffices to test the words with one nonempty consecutive run of true interface
bits; arbitrary words introduce no further Hall obstructions. -/
theorem hall_iff_baseline_zero_and_singleRuns_nonpos
    (B : ∀ i, Block (Event i) (Resource i))
    (hfirst : ∀ i : Fin K, i.val = 0 → (B i).incoming = ∅) :
    Hall B ↔ (∀ i, alpha (B i) = 0) ∧
      (∀ p q, ValidRun K p q → profileScore B (singleRun p q) ≤ 0) := by
  rw [hall_iff_all_profileScore_nonpos B hfirst]
  exact all_sentinel_words_nonpos_iff (fun i => profile (B i))
    (fun i => profile_false_false_nonneg (B i))

/-- A chain with no blocks has zero global deficiency. -/
@[simp] theorem maxDeficiency_zero {E R : Fin 0 → Type*}
    [∀ i, Fintype (E i)] [∀ i, Fintype (R i)]
    (B : ∀ i, Block (E i) (R i)) : maxDeficiency B = 0 := by
  classical
  rw [maxDeficiency_eq_maxBlockDeficiency]
  apply Finset.sup'_eq_of_forall
  intro Q hQ
  simp [deficiency]

end Chain
end Candidates.A400000ChainProfiles
