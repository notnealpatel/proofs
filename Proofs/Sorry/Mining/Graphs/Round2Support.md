# Round 2 finite-graph support

## Scope

This round adds only reusable results inside `MonomialGraphs.FiniteGraph`; it does not add or alter a source conjecture.

The documentation-search executable was not invoked. Although `leandoc` is installed, the previously attempted parent command was rejected by the harness because it would invoke the `yah` binary. In accordance with the assignment, API discovery instead used the existing source and small compiler probes. In particular, a probe confirmed the signature

```lean
Finset.eq_of_subset_of_card_le
  (h : s ⊆ t) (h₂ : t.card ≤ s.card) : s = t
```

before it was used in the maximality proof.

## Added declarations

* `dominationNumber_le_independentDominationNumber`
  proves
  `dominationNumber G ≤ independentDominationNumber G`.
  It takes an attained minimum independent dominating set, forgets independence, and applies `dominationNumber_le_card`.
* `independentDominationNumber_le_independenceNumber`
  proves
  `independentDominationNumber G ≤ independenceNumber G`.
  It chooses an existing maximum independent set, uses
  `maximumIndependentSet_isDominating`, and applies
  `independentDominationNumber_le_card`.
* `IsMaximalIndependent G s` is the requested inclusion-maximality predicate:

  ```lean
  IsIndependent G s ∧
    ∀ t, IsIndependent G t → s ⊆ t → t = s
  ```

  This is intentionally distinct from the already present global,
  maximum-cardinality predicate.
* `maximumIndependentSet_isMaximalIndependent` proves that membership in
  `maximumIndependentSets G` implies `IsMaximalIndependent G s`. Given an
  independent superset `t`, `independent_card_le` bounds its cardinality by
  `independenceNumber G`; the maximum set has exactly that cardinality, so
  `Finset.eq_of_subset_of_card_le` forces equality.
* `isMaximalIndependent_iff_isIndependentDominating` proves the optional
  standard equivalence. In one direction, a vertex not dominated by a
  maximal independent set could be inserted while preserving independence.
  In the other, every vertex of an independent superset is either already in
  the dominating set or contradicts independence by being adjacent to one of
  its members.

Together, the first two declarations give the reusable chain

```text
dominationNumber G ≤ independentDominationNumber G ≤ independenceNumber G.
```

## Semantic and source-preservation checks

* `IsMaximalIndependent` means maximal **under inclusion**, whereas
  `maximumIndependentSets` means maximum **by cardinality**.
* The proofs apply to the existing finite, loopless, undirected
  `SimpleGraph` representation and the existing labelled `Finset` notions.
* No new `sorry` was introduced. The file still contains exactly the five
  source assertions admitted before this round.
* The complete source-assertion suffix, beginning at `## Source assertions`,
  has SHA-256
  `4cf50f0f0d35bd5cfc8085ddff6f64e7ff95ee86d09c3684e8c5e161d03164a9`
  both at the assigned base and after these additions.

## Lean verification

The exact full-file check was:

```sh
/usr/bin/time -p lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Graphs/MonomialGraphs.lean
```

It exited successfully. Elapsed timings were:

```text
real 5.15
user 4.12
sys 1.73
```

The only `sorry` diagnostics were the five pre-existing source assertions,
now at lines 374, 380, 386, 391, and 402. The remaining diagnostics were
unused-section-variable linter warnings, including one noting that the
maximal-independent/independent-dominating equivalence does not itself need
`Fintype V`.

Because `Proofs` is not a registered import prefix in this Lake package, the
axiom audit used an exact temporary copy of the checked file with the
following commands appended:

```lean
#print MonomialGraphs.IsMaximalIndependent
#print axioms MonomialGraphs.dominationNumber_le_independentDominationNumber
#print axioms MonomialGraphs.independentDominationNumber_le_independenceNumber
#print axioms MonomialGraphs.maximumIndependentSet_isMaximalIndependent
#print axioms MonomialGraphs.isMaximalIndependent_iff_isIndependentDominating
```

The exact audit command was:

```sh
/usr/bin/time -p lake env lean -DautoImplicit=false \
  /tmp/MonomialGraphsRound2Audit.lean
```

It exited successfully in `real 5.02` seconds (`user 4.04`, `sys 1.82`). Lean
printed the requested definition as:

```text
def MonomialGraphs.IsMaximalIndependent.{u_1} :
  {V : Type u_1} → SimpleGraph V → Finset V → Prop :=
fun {V} G s => MonomialGraphs.IsIndependent G s ∧
  ∀ (t : Finset V), MonomialGraphs.IsIndependent G t → s ⊆ t → t = s
```

The axiom audit reported:

```text
'MonomialGraphs.dominationNumber_le_independentDominationNumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MonomialGraphs.independentDominationNumber_le_independenceNumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MonomialGraphs.maximumIndependentSet_isMaximalIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'MonomialGraphs.isMaximalIndependent_iff_isIndependentDominating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Thus none of the new theorems depends on `sorryAx`; the reported dependencies
are ordinary Mathlib/Lean foundations used by the existing finite-set setup.
