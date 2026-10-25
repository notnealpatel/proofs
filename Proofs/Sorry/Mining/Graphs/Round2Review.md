# Round 2 independent source-to-Lean review

## Scope and separation of responsibility

An independent reviewer inspected the selected complete arXiv:1109.5847v2 text, the six-item source inventory, the blocking decision for the Section 3 question, and the exact `MonomialGraphs.lean` support additions. The reviewer was read-only and did not author the additions. Parent integration subsequently preserved that Lean file unchanged and ran the final all-theorem audit with `-DautoImplicit=false`. The reviewer did not claim to audit the later cumulative manifest or all literature; those evidence layers are separate.

## Verdict

**No actionable semantic or proof defects found. Accept the support changes and retain all six selected-source items as blocked/non-formalized.**

The reviewer independently counted one `question` environment and zero uses of the declared `conjecture` environment. The six items are complete: named-only historical IGC (105–108), exact-value program (123–130), bijection question (289–304), parity observation (499–504), qualitative GGR-optimality speculation (506–513), and linear-form strategy (537–543, 574–580). None of these supplies an omitted precise new conjectural proposition with complete quantifiers and hypotheses.

For Question 3.2, the reviewer confirmed the source's inclusion-maximal definition (151–155), the preceding numerical equality (232–236), and the `d=1` obstruction: four maximal/maximum singleton independent sets in `K_4` versus one matrix orbit. A point-level bijection from one maximum set would be a changed interpretation and a cardinality consequence, not the unspecified requested explicit construction. There is no source criterion of algorithmicity, naturality, equivariance, or formula to encode faithfully. The precise numerical theorem is already proved in the paper and is not an open claim.

## Lean findings

* `dominationNumber_le_independentDominationNumber` correctly forgets independence of an attained independent-dominating optimum.
* `independentDominationNumber_le_independenceNumber` correctly uses an existing maximum independent set as an independent-dominating candidate.
* `IsMaximalIndependent` expresses inclusion maximality, not global maximum cardinality.
* `maximumIndependentSet_isMaximalIndependent` has the correct cardinality comparison and equality orientation.
* `isMaximalIndependent_iff_isIndependentDominating` correctly proves both directions, including insertion of an undominated vertex and the contradiction with independence of a larger set.

No empty-domain/default-optimum defect was found: all relevant finite candidate families are proved nonempty, and the empty vertex type gives value zero consistently. The related Mathlib set-level API could have an interoperability bridge in future work; its absence is not a correctness defect and does not justify a second graph representation.

## Executed evidence

The reviewer ran:

```sh
lake env lean Proofs/Sorry/Mining/Graphs/MonomialGraphs.lean
python3 Proofs/Sorry/Mining/Graphs/audit_axioms.py
```

Both succeeded, with only unused-section-variable lints and the five unchanged admitted source assertions. The independent audit reported:

```text
AUDIT PASS: 33 named theorems; exactly five source assertions depend on sorryAx;
all 28 support theorems do not.
```

The four new support theorems use only `propext`, `Classical.choice`, and `Quot.sound`, not `sorryAx`, including transitively. The final parent audit additionally enforces `-DautoImplicit=false` on both actual Lean invocations and retains complete diagnostics in `round2-lean-check.log`.
