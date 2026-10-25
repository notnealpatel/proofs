import Mathlib

/-!
# Graphs on fixed-degree monomials

## Source and formal objects

Primary: John Machacek, *Unique maximum independent sets in graphs on monomials
of a fixed degree*, arXiv:2010.11112v2, revised 14 March 2021 (v1: 21 October
2020), `main.tex`. The locations below refer to that version, not an assumed
identical published text. Its conjectural status is source-time status; no
present-day literature-wide openness claim is established here.

`Vertex n d` is a finite, labelled exponent vector with total degree `d`:
coordinates lie in `Fin (d + 1)`, a bound automatic for nonnegative compositions
of `d`. `graph n d` is the source's `G_n(d)`, with adjacency when the sum of
coordinatewise maxima, hence the monomial LCM degree, is `d + 1`. The field is
irrelevant. Equal total degree makes this equivalent to Manhattan distance two;
a separate formal bridge to an unbounded exponent-vector/monomial presentation
is not supplied. Variables and vertex subsets are labelled, not taken modulo
automorphisms.

`independenceNumber` is the source's `α_n(d)`, the SIZE of a largest independent
set. `a n d` is bold `a_n(d)`, the NUMBER of maximum-cardinality vertex subsets.
Neither counts all inclusion-maximal independent sets. `IsDominating` uses closed
neighborhoods: a vertex in the set is already dominated. `gamma` and
`independentGamma` minimize cardinality over dominating and independent
dominating sets respectively. Candidate families are nonempty, optima are
attained, and maximal independent sets are exactly independent dominating sets.
In particular the proved support gives `gamma ≤ independentGamma ≤ α`.
For the empty vertex type the domination minima are zero, without a default
optimum. Source assertions require `n ≥ 1`, and `pureVertex` witnesses nonempty
vertices for every `d ≥ 0` in that domain.

## Source claim map

The five final source assertions have `sorry` bodies; the finite optimization
support is proved separately. These are statement encodings, not proofs of the
conjectures.

* `MACHACEK-2021-CONJ-1.1-AH`: Conjecture 1.1, `conj:AH`, lines 121–133,
  attributed to Howroyd, OEIS A297557: `a 3 d` is 1 on multiples of 3 and 27
  otherwise for `d ≥ 9`. Theorem 2.1 (`thm:triangle`, lines 165–219) asserts
  uniqueness on multiples of 3 except `d = 6`; Figure 2 gives `a_3(6) = 2`.
  The abstract omits this exception. The other two residue classes remain
  conjectural in v2.
* `MACHACEK-2021-CONJ-4.1-UNIQUE`: Conjecture 4.1, `conj:1`, lines 598–605,
  is `∀ n ≥ 1, ∃ N, ∀ d ≥ N, n ∣ d → a n d = 1`. The threshold depends on `n`.
* `MACHACEK-2021-CONJ-4.2-PERIOD`: Conjecture 4.2, `conj:period`, lines
  607–610, has the same `∀ n ∃ N ∀ d` order and means `a n (d+n) = a n d`.
  It does not assert least period `n` or prescribe residue values. Contrary to
  the source's word “exactly” at line 616, Howroyd's formula is strictly stronger
  than the `n = 3, N = 9` periodicity instance.
* `MACHACEK-2021-CONJ-4.6-DOMINATION`: Conjecture 4.6, `conj:igamma`, lines
  707–714 and 741–744, asserts `i_n(d) = γ_n(d)` for the WHOLE graph. The failure
  of domination perfection for `n ≥ 3, d ≥ 4` (lines 753–761) concerns induced
  subgraphs and does not refute this equality.
* `MACHACEK-2021-HIST-WAGON-GAMMA3`: lines 746–751 report Wagon's historical
  formula `γ_3(d) = floor((d² + 7d - 23)/14)` for `d ≥ 14`. The numerator is
  nonnegative there, so natural subtraction/division has the intended meaning.

Other source directions have no specified conjectural value: odd-degree `a_4`
(`MACHACEK-2021-PROSE-ODD-A4`) and larger `n`
(`MACHACEK-2021-PROSE-LARGER-N`), lines 138–140;
further computation for `n ≥ 4` (`MACHACEK-2021-PROSE-COMPUTE-NGE4`),
lines 618–624; a formula for the independence SIZE `α_5`, not the optimizer
count `a_5` (`MACHACEK-2021-PROSE-ALPHA5-FORMULA`), lines 626–630; and domination
formulas/bounds (`MACHACEK-2021-PROSE-DOMINATION-FORMULAS`), lines 746–751.
These requests are not additional formal assertions. The displayed `α_5` list
omits degree 1: `G_5(1) = K_5`
forces `α_5(0) = α_5(1) = 1`.

## Source-proof cautions

Proposition 4.3's `n ≥ 0` claim `a_n(1) = n` fails at zero variables: the empty
graph has one maximum set, not zero. Proposition 4.5's induced-star criterion
needs at least `r ≥ 2`; its literal `r = 1` case fails for `n = 1`. Occurrences
of “unique maximal” in the running title, Figure 4 and Corollary 4.4 must not
be promoted to unique inclusion-maximality when the argument uses a unique
MAXIMUM set. Two deletion arguments are not verified proof inputs: the
triangular proof (lines 206–213) deletes only `d` boundary vertices but claims
`G_3(d-3)`, leaving `2d` too many vertices; no repaired deletion is established.
The tetrahedral proof (lines 518–522) needs `G'' = G' \ Y = G \ (X ∪ Y)`, not
`G \ Y`, before subtracting `x₁²` identifies degree `d-2` vertices. Its compressed
slice-uniqueness steps also need proof, not just this typo repair.

## Related explicit-bijection question: not a theorem target here

Ben Babcock and Adam Van Tuyl, *Revisiting the spreading and covering numbers*,
arXiv:1109.5847v2, revised 28 May 2013, `paper.tex`, Section 3: the theorem
(lines 232–287) proves `α_4(d)` equals the number of nonnegative-integer `2 × 2`
matrices of entry sum `d`, modulo INDEPENDENT row and column permutations
(`Sym(2) × Sym(2)`, not transposition or the full coordinate-permutation group).
Question 3.2, `BV-2013-Q-3.2-BIJECTION` (lines 289–304), instead asks for an
“explicit bijection” involving “the maximal independent sets” and “the number
of” matrix classes. Its left-hand type and meaning of explicitness are unresolved.
The paper defines maximal as inclusion-maximal, not maximum. At `d = 1`, `K_4`
has four maximal sets and four maximum sets, but only one matrix orbit, so both
FAMILY readings fail. A bijection from the vertices of ONE chosen maximum set
would follow abstractly from the numerical theorem; it does not encode an
explanatory construction. A faithful construction target still needs a specified
set, uniform forward/inverse maps and a structural or algorithmic criterion.
The obvious quotient projection is not a repair: at `d = 2` the unique maximum
set consists of four pure powers, all in the same row/column orbit. These small
obstructions are informal source-analysis examples, not added Lean theorems;
they do not resolve the author's unspecified intended construction question.

The other BV directions are likewise not precise new conjectures: the named-only
historical IGC (`BV-2013-HIST-IGC`, lines 105–108; see `GGR1984` for actual
statements); exact-value computation (`BV-2013-PROSE-EXACT-VALUES`, 123–130);
finite parity behavior with exception `d = 22`
(`BV-2013-PROSE-PARITY-PATTERN`, 499–504);
qualitative “far from optimal” GGR bounds (`BV-2013-PROSE-GGR-OPTIMALITY`, 506–513);
and choosing useful linear forms in an edge-ideal quotient
(`BV-2013-PROSE-LINEAR-FORMS`, 537–580). The last uses
`dim(T/I(G)) = α(G)` and a dimension-drop bound, but
specifies neither forms nor a quantified strict improvement. The greedy clique
cover is inclusion-minimal, not necessarily minimum; tie-breaking and updating
frequencies after deletions require specification. CHVT, *Computing the spreading
and covering numbers*, DOI 10.1081/AGB-100107953, was not available as primary
full text in the source evidence; no statement or absence of conjectures is
inferred from its metadata.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace MonomialGraphs

/-- A labelled degree-`d` monomial in `n` variables, represented by its
exponent vector. -/
abbrev Vertex (n d : ℕ) :=
  {x : Fin n → Fin (d + 1) // ∑ i, (x i).val = d}

/-- Degree of the least common multiple of the two represented monomials. -/
def lcmDegree {n d : ℕ} (x y : Vertex n d) : ℕ :=
  ∑ i, max (x.val i).val (y.val i).val

/-- The source's adjacency relation: the monomial LCM has degree `d + 1`. -/
def lcmAdj {n d : ℕ} (x y : Vertex n d) : Prop :=
  lcmDegree x y = d + 1

theorem lcmAdj_symm {n d : ℕ} (x y : Vertex n d) :
    lcmAdj x y → lcmAdj y x := by
  intro h
  unfold lcmAdj lcmDegree at h ⊢
  simpa only [max_comm] using h

theorem lcmAdj_irrefl {n d : ℕ} (x : Vertex n d) : ¬ lcmAdj x x := by
  intro h
  unfold lcmAdj lcmDegree at h
  simp only [max_self] at h
  rw [x.property] at h
  omega

/-- The pure power supported at coordinate `i`, providing an explicit
vertex whenever a coordinate is available. -/
def pureVertex (n d : ℕ) (i : Fin n) : Vertex n d := by
  classical
  refine ⟨fun j => ⟨if j = i then d else 0, by split <;> omega⟩, ?_⟩
  simp

/-- There is at least one degree-`d` monomial whenever there is a variable. -/
theorem vertex_nonempty (n d : ℕ) (hn : 1 ≤ n) : Nonempty (Vertex n d) := by
  exact ⟨pureVertex n d ⟨0, hn⟩⟩

/-- Machacek's graph `G_n(d)`. -/
def graph (n d : ℕ) : SimpleGraph (Vertex n d) where
  Adj := lcmAdj
  symm := ⟨lcmAdj_symm⟩
  loopless := ⟨lcmAdj_irrefl⟩

instance graphAdjDecidable (n d : ℕ) : DecidableRel (graph n d).Adj := by
  intro x y
  unfold graph lcmAdj lcmDegree
  infer_instance

/-! ## Finite independent and dominating sets -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite vertex subset containing no adjacent pair.  Requiring this also
for an equal pair is harmless because a `SimpleGraph` is loopless. -/
def IsIndependent (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

/-- Every vertex is in `s` or adjacent to a vertex in `s`. -/
def IsDominating (s : Finset V) : Prop :=
  ∀ v, v ∈ s ∨ ∃ u ∈ s, G.Adj u v

/-- An independent dominating set. -/
def IsIndependentDominating (s : Finset V) : Prop :=
  IsIndependent G s ∧ IsDominating G s

/-- All independent labelled vertex subsets. -/
def independentSets : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter (IsIndependent G)

@[simp] theorem mem_independentSets (s : Finset V) :
    s ∈ independentSets G ↔ IsIndependent G s := by
  simp [independentSets]

@[simp] theorem empty_isIndependent : IsIndependent G ∅ := by
  simp [IsIndependent]

theorem independentSets_nonempty : (independentSets G).Nonempty := by
  exact ⟨∅, by simp⟩

/-- The cardinalities attained by independent sets. -/
def independentCardinalities : Finset ℕ :=
  (independentSets G).image Finset.card

theorem independentCardinalities_nonempty :
    (independentCardinalities G).Nonempty := by
  exact Finset.image_nonempty.mpr (independentSets_nonempty G)

/-- The largest cardinality of an independent set. -/
def independenceNumber : ℕ :=
  (independentCardinalities G).max' (independentCardinalities_nonempty G)

theorem independent_card_le (s : Finset V) (hs : IsIndependent G s) :
    s.card ≤ independenceNumber G := by
  have hs' : s ∈ independentSets G := (mem_independentSets G s).2 hs
  have hcard : s.card ∈ independentCardinalities G := by
    exact Finset.mem_image.mpr ⟨s, hs', rfl⟩
  exact Finset.le_max' (independentCardinalities G) s.card hcard

/-- All (global) maximum independent sets, not merely inclusion-maximal sets. -/
def maximumIndependentSets : Finset (Finset V) := by
  classical
  exact (independentSets G).filter (fun s => s.card = independenceNumber G)

@[simp] theorem mem_maximumIndependentSets (s : Finset V) :
    s ∈ maximumIndependentSets G ↔
      IsIndependent G s ∧ s.card = independenceNumber G := by
  simp [maximumIndependentSets]

theorem maximumIndependentSets_nonempty :
    (maximumIndependentSets G).Nonempty := by
  have hmax : independenceNumber G ∈ independentCardinalities G := by
    exact Finset.max'_mem (s := independentCardinalities G)
      (H := independentCardinalities_nonempty G)
  rcases Finset.mem_image.mp hmax with ⟨s, hs, hcard⟩
  refine ⟨s, (mem_maximumIndependentSets G s).2 ⟨?_, hcard⟩⟩
  exact (mem_independentSets G s).1 hs

theorem maximumIndependentSet_count_pos :
    0 < (maximumIndependentSets G).card :=
  Finset.card_pos.mpr (maximumIndependentSets_nonempty G)

/-- A maximum-cardinality independent set is dominating. -/
theorem maximumIndependentSet_isDominating (s : Finset V)
    (hs : s ∈ maximumIndependentSets G) : IsDominating G s := by
  have hsInd : IsIndependent G s := (mem_maximumIndependentSets G s).1 hs |>.1
  have hsCard : s.card = independenceNumber G :=
    (mem_maximumIndependentSets G s).1 hs |>.2
  intro v
  by_cases hv : v ∈ s
  · exact Or.inl hv
  right
  by_contra hneighbor
  push Not at hneighbor
  have hinsert : IsIndependent G (insert v s) := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact G.irrefl hxy
      · exact hneighbor y hy (G.adj_symm hxy)
    · rcases hy with rfl | hy
      · exact hneighbor x hx hxy
      · exact hsInd x hx y hy hxy
  have hle : (insert v s).card ≤ independenceNumber G :=
    independent_card_le G (insert v s) hinsert
  rw [Finset.card_insert_of_notMem hv, hsCard] at hle
  omega

/-- All dominating labelled vertex subsets. -/
def dominatingSets : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter (IsDominating G)

@[simp] theorem mem_dominatingSets (s : Finset V) :
    s ∈ dominatingSets G ↔ IsDominating G s := by
  simp [dominatingSets]

theorem dominatingSets_nonempty : (dominatingSets G).Nonempty := by
  refine ⟨Finset.univ, (mem_dominatingSets G _).2 ?_⟩
  intro v
  exact Or.inl (Finset.mem_univ v)

/-- All independently dominating labelled vertex subsets. -/
def independentDominatingSets : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter (IsIndependentDominating G)

@[simp] theorem mem_independentDominatingSets (s : Finset V) :
    s ∈ independentDominatingSets G ↔ IsIndependentDominating G s := by
  simp [independentDominatingSets]

theorem independentDominatingSets_nonempty :
    (independentDominatingSets G).Nonempty := by
  rcases maximumIndependentSets_nonempty G with ⟨s, hs⟩
  refine ⟨s, (mem_independentDominatingSets G s).2 ⟨?_, ?_⟩⟩
  · exact (mem_maximumIndependentSets G s).1 hs |>.1
  · exact maximumIndependentSet_isDominating G s hs

/-- Cardinalities attained by dominating sets. -/
def dominatingCardinalities : Finset ℕ :=
  (dominatingSets G).image Finset.card

theorem dominatingCardinalities_nonempty :
    (dominatingCardinalities G).Nonempty :=
  Finset.image_nonempty.mpr (dominatingSets_nonempty G)

/-- Cardinalities attained by independently dominating sets. -/
def independentDominatingCardinalities : Finset ℕ :=
  (independentDominatingSets G).image Finset.card

theorem independentDominatingCardinalities_nonempty :
    (independentDominatingCardinalities G).Nonempty :=
  Finset.image_nonempty.mpr (independentDominatingSets_nonempty G)

/-- The domination number.  It is a genuine attained minimum.  For an empty
vertex type, the empty set is the unique candidate of least size, so this
implements the standard value `0` without an arbitrary default. -/
def dominationNumber : ℕ :=
  (dominatingCardinalities G).min' (dominatingCardinalities_nonempty G)

/-- The independent domination number, again a genuine attained minimum.
For the empty graph its value is `0`. -/
def independentDominationNumber : ℕ :=
  (independentDominatingCardinalities G).min'
    (independentDominatingCardinalities_nonempty G)

theorem dominationNumber_attained :
    ∃ s, IsDominating G s ∧ s.card = dominationNumber G := by
  have hmin : dominationNumber G ∈ dominatingCardinalities G := by
    exact Finset.min'_mem (s := dominatingCardinalities G)
      (H := dominatingCardinalities_nonempty G)
  rcases Finset.mem_image.mp hmin with ⟨s, hs, hcard⟩
  exact ⟨s, (mem_dominatingSets G s).1 hs, hcard⟩

theorem independentDominationNumber_attained :
    ∃ s, IsIndependentDominating G s ∧
      s.card = independentDominationNumber G := by
  have hmin : independentDominationNumber G ∈
      independentDominatingCardinalities G := by
    exact Finset.min'_mem (s := independentDominatingCardinalities G)
      (H := independentDominatingCardinalities_nonempty G)
  rcases Finset.mem_image.mp hmin with ⟨s, hs, hcard⟩
  exact ⟨s, (mem_independentDominatingSets G s).1 hs, hcard⟩

/-- Minimality half of the domination-number specification. -/
theorem dominationNumber_le_card (s : Finset V) (hs : IsDominating G s) :
    dominationNumber G ≤ s.card := by
  apply Finset.min'_le (dominatingCardinalities G) s.card
  exact Finset.mem_image.mpr ⟨s, (mem_dominatingSets G s).2 hs, rfl⟩

/-- Minimality half of the independent-domination-number specification. -/
theorem independentDominationNumber_le_card (s : Finset V)
    (hs : IsIndependentDominating G s) :
    independentDominationNumber G ≤ s.card := by
  apply Finset.min'_le (independentDominatingCardinalities G) s.card
  exact Finset.mem_image.mpr
    ⟨s, (mem_independentDominatingSets G s).2 hs, rfl⟩

/-- Requiring a dominating set to be independent cannot decrease its minimum
cardinality. -/
theorem dominationNumber_le_independentDominationNumber :
    dominationNumber G ≤ independentDominationNumber G := by
  rcases independentDominationNumber_attained G with ⟨s, hs, hcard⟩
  rw [← hcard]
  exact dominationNumber_le_card G s hs.2

/-- A maximum independent set witnesses that independent domination is no
larger than the independence number. -/
theorem independentDominationNumber_le_independenceNumber :
    independentDominationNumber G ≤ independenceNumber G := by
  rcases maximumIndependentSets_nonempty G with ⟨s, hs⟩
  have hsSpec := (mem_maximumIndependentSets G s).1 hs
  calc
    independentDominationNumber G ≤ s.card :=
      independentDominationNumber_le_card G s
        ⟨hsSpec.1, maximumIndependentSet_isDominating G s hs⟩
    _ = independenceNumber G := hsSpec.2

/-- An independent set maximal under inclusion.  This differs from a
maximum-cardinality independent set. -/
def IsMaximalIndependent (s : Finset V) : Prop :=
  IsIndependent G s ∧
    ∀ t, IsIndependent G t → s ⊆ t → t = s

/-- Every maximum-cardinality independent set is inclusion-maximal. -/
theorem maximumIndependentSet_isMaximalIndependent (s : Finset V)
    (hs : s ∈ maximumIndependentSets G) : IsMaximalIndependent G s := by
  have hsSpec := (mem_maximumIndependentSets G s).1 hs
  refine ⟨hsSpec.1, ?_⟩
  intro t ht hst
  have htCard : t.card ≤ independenceNumber G := independent_card_le G t ht
  have htCard' : t.card ≤ s.card := by simpa [hsSpec.2] using htCard
  exact (Finset.eq_of_subset_of_card_le hst htCard').symm

/-- For a finite simple graph, inclusion-maximal independent sets are exactly
independent dominating sets. -/
theorem isMaximalIndependent_iff_isIndependentDominating (s : Finset V) :
    IsMaximalIndependent G s ↔ IsIndependentDominating G s := by
  constructor
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro v
    by_cases hv : v ∈ s
    · exact Or.inl hv
    right
    by_contra hneighbor
    push Not at hneighbor
    have hinsert : IsIndependent G (insert v s) := by
      intro x hx y hy hxy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact G.irrefl hxy
        · exact hneighbor y hy (G.adj_symm hxy)
      · rcases hy with rfl | hy
        · exact hneighbor x hx hxy
        · exact hs.1 x hx y hy hxy
    have heq : insert v s = s :=
      hs.2 (insert v s) hinsert (Finset.subset_insert v s)
    have : v ∈ s := by
      rw [← heq]
      exact Finset.mem_insert_self v s
    exact hv this
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro t ht hst
    apply Finset.Subset.antisymm ?_ hst
    intro v hvt
    rcases hs.2 v with hsv | ⟨u, hu, huv⟩
    · exact hsv
    · exact (ht u (hst hu) v hvt huv).elim

end FiniteGraph

/-! ## The graph sequences in the paper -/

/-- `a_n(d)`: the number of maximum independent labelled vertex subsets. -/
def a (n d : ℕ) : ℕ :=
  (maximumIndependentSets (graph n d)).card

/-- `γ_n(d)`, the domination number of `G_n(d)`. -/
def gamma (n d : ℕ) : ℕ :=
  dominationNumber (graph n d)

/-- `i_n(d)`, the independent domination number of `G_n(d)`. -/
def independentGamma (n d : ℕ) : ℕ :=
  independentDominationNumber (graph n d)

theorem a_pos (n d : ℕ) : 0 < a n d := by
  exact maximumIndependentSet_count_pos (graph n d)

/-! ## Source assertions

The following are the four explicitly labelled conjectures and Wagon's
historical conjectural formula.  These are the only admitted results in this
file.  `Nat` division realizes the floor in Wagon's formula; under `d ≥ 14`
the subtraction in its numerator is not truncated.
-/

/-- Conjecture `conj:AH`, lines 124--133: Howroyd's formula for `a_3(d)`. -/
theorem howroyd_conjecture (d : ℕ) (hd : 9 ≤ d) :
    a 3 d = if d % 3 = 0 then 1 else 27 := by
  sorry

/-- Conjecture `conj:1`, lines 602--605: eventual uniqueness on multiples of
`n`.  The threshold is allowed to be zero, exactly as in the source. -/
theorem eventual_unique_on_multiples (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → n ∣ d → a n d = 1 := by
  sorry

/-- Conjecture `conj:period`, lines 607--610.  Period `n` is not asserted to be
the least period. -/
theorem eventual_periodicity (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → a n (d + n) = a n d := by
  sorry

/-- Conjecture `conj:igamma`, lines 741--744. -/
theorem independent_domination_eq_domination (n d : ℕ) (hn : 1 ≤ n) :
    independentGamma n d = gamma n d := by
  sorry

/-- At Wagon's stated threshold, the natural-number subtraction in the
numerator agrees with integer subtraction. -/
theorem wagon_numerator_not_truncated (d : ℕ) (hd : 14 ≤ d) :
    23 ≤ d * d + 7 * d := by
  omega

/-- Wagon's conjectural formula, reported in the prose at lines 747--749. -/
theorem wagon_gamma_three (d : ℕ) (hd : 14 ≤ d) :
    gamma 3 d = (d * d + 7 * d - 23) / 14 := by
  sorry

end MonomialGraphs

end
