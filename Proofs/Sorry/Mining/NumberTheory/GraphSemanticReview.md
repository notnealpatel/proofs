# Independent semantic review: Euclid–Mullin graph batch

**Provenance:** report received from the independent `source-review` child
(`gZRLPhe`), reproduced below. The reviewer made no repository changes. The
parent's subsequent metadata reconciliation is recorded separately at the end;
it must not be mistaken for a second independent review.

## Verdict

**The final Lean statements are semantically acceptable within the documented representation boundaries.** Two substantive review findings were corrected: an incorrect seed-to-edge-coverage implication, and the omission of two precise numerical expectations from the admitted statement inventory. I found no further mandatory Lean statement correction or improperly omitted precise open assertion in the available primary text.

This is **not proof completion**: all 17 new source assertions remain admitted. Compilation and transitive axiom checking were parent-owned; I inspected the final raw output rather than independently recompiling the final module.

At final inspection, several **manifest reconciliation issues remained**, listed below. They do not change the mathematical verdict.

## 1. Exact artifacts and source

Initial review covered assigned base:

`f2a3e371bdf279f9fdaedf392fd9e625d09acdbd`

I made no repository changes.

I subsequently inspected the actual integrated files read-only under:

`/home/exedev/.yah/jj/01a17150-ed55-71aa-ab8a-e84987b5d2e7/workspaces/dispatch-SqmXker/Proofs/Sorry/Mining/NumberTheory/`

The final `GraphClaims.lean` SHA256 is:

`baec93dc5d5bf9154f8db40bbcd3fa7e918c598fb3e453a320b5ebbf8d283975`

The primary source is Booker–Irvine, *The Euclid–Mullin graph*, **arXiv:1508.03039v2**, revised 6 March 2016. I independently read all 1,758 lines of the available `emgraph.tex`, including proofs, tables, final discussion, and bibliography. Its SHA256 is:

`26419bfa6c19b964e1bf4f8f13e68121734d0708fdd63d603d482e201da25861`

External figure pixels were unavailable; this review does not rely on them. No comparison against another source version or current-literature status survey is claimed.

## 2. Mandatory findings and resolutions

### F1 — Incorrect seed-to-edge-coverage implication: corrected

**Artifact:** original `GraphSourceAudit.md`, C2 seed-scope paragraph, approximately lines 128–130.

The original paragraph claimed that seeded coverage implied graph-edge coverage from the seed-product root without excluding seed primes.

**Failure mechanism:** if a seed prime p divides the initial product S, it divides every reachable node of G_S. Consequently it cannot divide any reachable node plus one and can never label a later edge. Counting seed elements as part of sequence coverage does not make them edge labels.

**Smallest correction:** restrict the implication to primes outside the seed. All-prime edge coverage follows from a covering path only in the empty-seed case; additionally, S need not be reachable from 1.

I verified that the integrated source and Lean audits contain this correction. **No Lean type change was necessary.** Accepted C2 remains the original existential finite-seed assertion; neither an empty-seed nor universal-seed strengthening was introduced.

### F2 — Precise numerical expectations incorrectly blocked: corrected

**Source:** Table 3.1 and TeX lines 1488–1494.

The original G12 blocked the expectations of at most 1,000,000 unseen nodes through level 17 and at most 50,000 through level 16 because the partial computational dataset lacked certification.

That limitation blocks a proof, **not encoding an admitted conjectural bound**.

I independently checked the source table and arithmetic:

- Known nodes on levels 0–17: **3,357,759**.
- Known nodes on levels 0–16: **807,458**.
- The table’s `≤4` row contributes one node at each level 0–4.

I inspected the integrated correction:

```lean
theorem computed_level_count_upper_bounds :
    (Finset.range 18).sum levelCount ≤ 4357759 ∧
      (Finset.range 17).sum levelCount ≤ 857458 := by
  sorry
```

Both cutoffs and both constants are correct. This is a **source-derived restatement using the reported known counts**, not certification of the computation.

The qualitative “fewer still” coprimality clause remains separately recorded as G12q. The lower-loop expectation overlaps G03. The revised inventory is therefore **26 rows: 17 admitted, 3 duplicate/reformulation, 6 blocked**.

## 3. Per-claim source correspondence

“Accept” below concerns statement fidelity, not proof.

| ID | Source anchor | Verdict and decisive correspondence |
|---|---|---|
| I01 | 63–72 | **Accept duplicate:** fixed least-factor sequence coverage is accepted C1, not a new graph assertion. |
| G01 | 74–82; 1511–1515 | **Accept:** every prime labels some reachable edge of G_1. Quantifiers correctly allow different paths for different primes; no single covering path is asserted. |
| G02 | 84–87 | **Accept umbrella disposition:** growth questions are refined by G13–G15; no unsupported monotonicity claim. |
| G03 | 133–138 | **Accept:** unique paths strictly below level 21, including the empty root path. |
| G04 | 624–630 | **Accept:** infinitely many positive integer inputs simultaneously make all three printed polynomials prime. |
| G05 | Conjecture 2.6, 631–633 | **Accept:** infinitely many ordered distinct-prime triples of multiplicity greater than one, represented through actual path-equivalent tuples. |
| G06 | 634–642 | **Accept:** strict modulus cutoff `< X`, exponent 1/7, logarithmic cube, and a fixed positive existential constant are preserved. |
| G07 | 1387–1397 | **Accept:** the genuine largest-factor branch, fixed modulus 115908845, and precisely its canonical unit representatives. |
| G08 | 1397–1400 | **Accept consequence disposition:** four-class frequency follows from G07. Independently checked φ(115908845)=76032000, giving 4/φ=1/19008000. |
| G09 | Conjecture 2.17, 1401–1403 | **Accept:** infinitely many genuine reachable irreducible loops, not arbitrary roots or repeated common extensions. |
| G10 | Table 2.3; 1431–1434 | **Accept:** all 42 progressions under 18 moduli, with infinitely many distinct reachable node values. I checked the literal Lean table against the primary table. |
| G11 | 1438–1443 | **Accept blocked:** the rough graph-node probability lacks a specified distribution or exhaustion. |
| G12 | Table 3.1; 1488–1494 | **Accept after correction:** both precise finite bounds are now admitted in the conjunction above. |
| G12q | 1491–1500 | **Accept qualitative residual:** no exact coprime-subset bound or probability is supplied; structural lower-loop concern overlaps G03. |
| G13 | 1558–1560 | **Accept:** successive level-count ratio divided by √(2k) tends to 1. |
| G14 | 1560–1561 | **Accept:** preserves the printed additive logarithmic error, not merely leading-term equivalence. Correctly avoids asserting a generally invalid reverse implication to G13. |
| G15 | 1562–1564 | **Accept:** unbounded distinct level sizes, not merely infinitely many nodes overall. |
| G16 | 1569–1571 | **Accept:** arbitrarily long finite singleton-child chains; terminal endpoint unrestricted. |
| G17 | 1572–1583 | **Accept as documented tentative expectation:** every actual infinite root path has nonprime successors arbitrarily far out. Quantifier order correctly negates eventual perpetual prime successors. |
| G18 | 1582–1584; 1595–1598 | **Accept:** arbitrarily long prime-successor chains, separately from G16 because proper prime powers can also give singleton children. |
| G19 | 1598–1599 | **Accept blocked:** “as large as about” does not determine an equality, limsup, or precise one-sided asymptotic. |
| G20 | 1614–1623 | **Accept:** genuine plane-drawing proposition defined without asserting either polarity. |
| G21 | 1619–1621 | **Accept blocked:** polarity and normalized domain of relevant progressions are unresolved. |
| G22 | 1624–1625 | **Accept blocked:** no precise pair-count growth formula is proposed. |
| G23 | (4.2), 1626–1635 | **Accept:** counts distinct positive moduli, not pairs, with cutoff `≤ X` and exponent 5/8. |
| G24 | 1635–1638 | **Accept:** even-modulus proportion among irreducible pairs. Ordered-pair representation doubles numerator and denominator consistently. |

## 4. Meaning-bearing definitions and boundary checks

The definitions model actual arithmetic objects rather than conclusions disguised as definitions:

- `edgePath` recursively follows prime-divisor edges from positive roots; endpoints are the root times the label product.
- Levels count **distinct node values**, not paths. `mem_level_iff` connects finite levels to actual length-indexed paths.
- The accepted ordinary recurrence is reused and connected to these levels.
- `largestPrimeFactor` is genuinely `primeFactors.sup id`, not an arbitrary prime divisor. Its totalization at 0 and 1 is harmless because positivity keeps the actual branch’s successor argument greater than 1.
- Irreducible pairs exclude interior meetings; common extensions do not manufacture new loops.
- Triple counts, distinct-modulus counts, and pair counts remain separate.
- Finite enumeration bounds are mathematically sufficient; real cutoff filters retain the intended strict or non-strict inequalities.
- Infinitude assertions concern sets of distinct objects, not repeated witnesses.
- Small-input totalizations of division, logarithm, and real powers do not alter the stated limits at infinity.
- `graphIsPlanar` permits genuine continuous simple arcs; it does not silently impose straight-line drawing.

Focused API inspection and a successful local Lean probe confirmed the largest-factor definition’s relevant behavior, including empty `primeFactors` at 0 and 1 and initial largest-factor labels `[2,3,7,43,139,50207]`. This was not a substitute for final-artifact compilation.

## 5. Proof status and residual obligations

I inspected the complete final `GraphCompile.log`, SHA256:

`38092beedc9dc6193d9543b414384a50a258c54faea222c5e5b347063bd796cb`

It records:

- 17 expected `sorry` warnings;
- 30 named transitive axiom reports;
- 17 source assertions depending on `sorryAx`;
- 13 supports without `sorryAx`;
- only ordinary `propext`, `Classical.choice`, and `Quot.sound` among support axioms.

The parent reports successful final compilation. I did not duplicate that compilation.

The following remain **optional kernel-support targets**, not newly discovered statement defects:

1. Legal-path label distinctness and root-coprimality invariants.
2. Endpoint equality implying equality of path lengths.
3. CRT/congruence and positive-root-set representation equivalences.
4. Completeness of finite tuple enumerations.
5. Formal ordered/unordered counting correspondences.
6. Appropriate forward implications between growth targets.

These limitations are explicitly documented; the batch does not falsely claim their proofs.

## 6. Manifest reconciliation still pending at inspection

I notified the parent of these record issues:

- New-paper and round-outcome summaries still said **25 rows / 16 admissions**.
- A check entry mixed **17 warnings** with **16 source assertions** and a historical log.
- G12 had `lean_file: null` despite naming its Lean declaration.
- G12q had an empty declaration and a Lean file link despite being blocked.
- The new G12 `formalizes` edge was absent.

These require metadata correction, not another mathematical change. Subject to that reconciliation, the reviewed final mathematical artifact has **no remaining actionable semantic defect identified within this scope**.

---

## Parent integration addendum — metadata reconciliation

The findings in §6 describe the review-time state, not unresolved final defects.
The parent corrected the summaries to 26/17, restored the historical writer check
to 16 warnings/16 admissions and labeled it historical, set G12's actual file link,
normalized G12q to null/null, and added the G12 `formalizes` edge in both the
cumulative manifest and supplementary writer delta. The final17-admission compile
record remains separate. No reviewed mathematics changed during this reconciliation.

A provenance-prefix assertion also caught an earlier overbroad metadata replacement
that had changed the retained Round-1 Sage count from 168 to 178; the original check
was restored literally. `Round2Validate.py` now checks canonical hashes of all
Round-1 ledger prefixes as well as the unchanged accepted artifact hashes.

Final executed validation results, cleanup and continuing research targets are
recorded in `Round2Outcome.md`, with raw validation logs beside this report.
