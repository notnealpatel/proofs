# Round 3 independent source-to-code review

**Verdict: qualified semantic pass; one minor audit-provenance correction required.** No substantive source-to-statement defect found in the four admissions. This is **not proof completion**, an endorsement of current open status, or approval of an uninspected integrated revision.

## Exact artifact and primary-source confirmation

Reviewed revision **`84817fda846c96b8cf404920aa6ddae22aba4193`**, without modifying inspected artifacts.

I independently read the **complete arXiv:1107.3318v2 primary TeX: all 616 lines, 26,922 bytes**, including the footnote, proofs, final proof-side clauses, and bibliography. Verified SHA256:

```text
24e3fe38b64f08461f6925717f6e6a8d00d2603bcf335404e9624062369a24a1
```

Verified artifact SHA256 values:

| Artifact | SHA256 |
|---|---|
| `MullinSecondClaims.lean` | `eb911c7ede2c01d76c3f94dc9669a356a3a5041bfbb5bd1b91f0ba469412f9f7` |
| `GraphClaims.lean` | `baec93dc5d5bf9154f8db40bbcd3fa7e918c598fb3e453a320b5ebbf8d283975` |
| `EuclidMullin.lean` | `9db78b3a8c3b2ff01c5f57606dc0efe236c5bdc3ba8df5991eb3b46f7d4f4fe6` |

I inspected the actual imported recurrence definitions and relevant theorem types. The separate graph-proof lane and future integrated artifacts are outside this verdict.

## Findings by severity

### Minor — corpus-count provenance is incorrect at the pinned accepted base

`Round3SeedAudit.md:44–48,60–64` presents delegated corpus counts as exact accepted-base evidence. Independent immutable-revision enumeration does not reproduce those counts:

- Accepted base **`717ac364c4ec1877ea21c1cd3777f1f8dce4541e`**: **2,019 tracked files; 31,892,524 bytes** under `Proofs/` and `Palomar/`.
- Reviewed source revision **`84817fda…`**: **2,028 files; 31,957,468 bytes**, including the nine source-lane additions.
- Accepted-base extensions: 1,854 Lean, 78 Markdown, 34 JSON, 25 YAML, 9 Python, 14 log, 5 TeX.
- The sole empty file is `Proofs/AlgComplexity.lean`.

**Correction:** label the original figures as a superseded delegated report and supply these revision-pinned counts. Do not present the old candidate-hit totals as independently reproduced. This does **not** overturn the deduplication conclusion: I repeated full-tree lexical screens, excluding the nine new artifacts, and inspected decisive candidate definitions/types.

### No major or blocking semantic defects found

The explicitly disclosed unpaid CV bridges remain obligations, not newly discovered misrepresentations or proved results.

## Inventory and statement fidelity

The **20-row inventory** in `MullinSecondSourceAudit.md` and `Round3SourceAdditions.json` adequately covers the selected paper’s explicit open/historical questions and associated result clauses. Its **4 admitted / 2 duplicate-or-heuristic / 14 blocked** classification is defensible **only with the existing explanatory notes**: “blocked” must not be read as “mathematically unresolved.”

In particular:

- M01 duplicates the accepted least-factor coverage assertion.
- M02, M05, M07, M08, M10 and M19 are historical/resolved or reported results, not new open conjectures.
- M11 retains the ordered omitted-prime logarithmic bound and the proof’s quantitative estimate.
- M12 retains the GRH hypothesis and both quantitative conclusions.
- M14 correctly keeps nonrecursiveness as the hypothesis for logarithmic prime density zero and the upper-natural-density side bounds; it does not claim natural-density existence.
- M17 preserves the squarefreeness hypothesis, empty initial set and product identity.
- M18 distinguishes Odoni’s reported theorem from the qualitative expectation about the greedy variant.
- M20 retains the minus-one sequence’s initial value and Theorem 1 extension.
- M03/M04 remain genuine, polarity-free computability questions. `ComputablePred` is not replaced by classical decidability. Defining membership on all naturals is mathematically equivalent to the source’s prime-input question, since nonprimes never occur and primality is computable.
- **C2’s accepted seed ambiguity is unchanged.**

### Four admissions

| Declaration | Source correspondence |
|---|---|
| `infinitely_many_descents` | Correct infinite set of distinct descent indices, source index `n+1` corresponding to Lean index `n`. The source presents this as an open question, not an established affirmative prediction. |
| `cv_method_eventually_excludes_every_omitted_prime` | Correct quantifier order: every omitted prime has some finite-stage original-CV parity exclusion certificate. No restriction to a bounded collection of targets. |
| `largest_range_has_prime_density_zero` | Correct natural density **relative to primes**, counting distinct primes in the actual infinite range, not visits, prefix membership, integer density or logarithmic density. |
| `all_sylvester_numbers_squarefree` | Correct genuine recurrence, all indices including `s₀=2`; the proved lower bound makes natural subtraction safe, and the proved prefix-product identity matches the source. |

The largest-factor orbit is genuine: `largestPrimeFactor` is the finite prime-factor supremum, and `rightmostNode` starts at the empty product `1`. `prefix_product` connects the labels to exactly their preceding product. The construction does not substitute arbitrary sequences or build conclusions into definitions.

## CV method: mathematical equivalence and remaining obligations

Compared `MullinSecondClaims.lean:49–113` with primary TeX **193–227**.

The representation matches the source’s original parity method:

- `Fin (q+1)` supplies precisely the bound **candidate prime ≤ target q**.
- Previously occurring primes are removed from candidate columns.
- The `−4` row has product `−1`.
- Each known odd prime supplies its signed fundamental-discriminant row with product `1`.
- For odd prime `p`, the chosen discriminant is `p` when `p ≡ 1 mod 4`, otherwise `−p`.
- There is no fundamental discriminant of absolute value `2`; skipping that known-prime row is correct.
- `N ≥ 1` and the proved candidate-boundary lemmas remove denominator `2`. Candidate denominators also cannot divide a known-prime row numerator. Thus entries are signs, and Jacobi agrees with the source’s Kronecker symbol on this domain.
- Writing each sign as `(-1)^a` converts the Boolean exponent products exactly into the source’s linear equations over `𝔽₂`. Multiplicatively combined rows do not add independent constraints.
- At a hypothetical future occurrence of `q`, all factor primes are ≤q because `q` is the largest factor; known primes cannot divide one plus their containing prefix. Reducing factorization exponents modulo two therefore produces the represented assignment.

These justify the mathematical representation. **They are not all kernel-proved.** The audit correctly discloses unpaid character/discriminant identities, the formal `𝔽₂` equivalence, finite computability, exclusion soundness, and the implication from termination to recursive membership. Booker's later generalized modulo-`Pᵢ` procedure has not been substituted for the original CV system.

## Deduplication and actual OEIS evidence

Independently checked the retained canonical A000946 JSON and b-file, and verified all four endpoint hashes recorded in `Round3SeedAudit.md`. The JSON has revision 143, offset `1,1`, the stated largest-factor recurrence and 12 displayed terms; the b-file has 14 terms.

**A000946 is a mathematical duplicate of the accepted rightmost-node orbit. No fresh mathematical seed is justified or claimed.**

The decisive near hits are genuinely different:

- `A229989Refutation`: moving-interval prime counts, not Mullin descents.
- `A231817MultiplicativeDigitalRoot`, `GroupPerfect`, Collatz stopping-time density: unrelated objects and densities.
- `A054656PrimesOccurPartition`: prime partitions, not orbit range.
- `SylvesterSchur`: binomial/consecutive-integer prime divisors, not Sylvester numbers.
- `LandauClassNumber`: informal Sylvester-sequence bound only.
- `A069187PositiveSatisfyCore`: isolated squarefreeness of `s²+1`, not universal squarefreeness along this recurrence.
- Accepted G07: prefix-node residues modulo a fixed modulus, not prime-label density.

No equivalent four-claim encoding was found through these full-tree screens and targeted inspections, including `Palomar/`. This is bounded semantic nonduplication evidence, **not an exhaustive renamed-theorem equivalence decision**.

## Independent compile and axiom verification

I freshly rebuilt the exact `EuclidMullin`, `GraphClaims` and `MullinSecondClaims` sources into `/tmp/round3-final-review-84817/`, then ran `MullinSecondProbe.lean`, using **Lean 4.33.0-rc1** and explicit `-DautoImplicit=false`.

All commands succeeded. Fresh Claims/probe output is **byte-for-byte identical** to the committed logs:

- **12 printed axiom records**.
- **8 support proofs transitively exclude `sorryAx`**.
- **4 admissions include `sorryAx`**, matching exactly four intentional warnings.
- No enlarged trust mechanism appeared in those support dependency reports.
- Exact `leandoc` diagnostics confirmed `jacobiSym` and `ComputablePred`; compiler probes confirmed elaborated definitions and binders.

The retained Sage script/log supports only the stated finite experiments. I inspected that evidence; I did not rerun Sage or infer universal results from it.

## Final disposition

**Qualified pass for source inventory and semantic fidelity at the exact reviewed revision**, subject to correcting the corpus-count provenance. The four conjectural propositions remain admitted; no conjecture proof is claimed. CV certificate bridges, the conditional all-factor/Sylvester bridge, and the other explicitly untranslated source results remain unpaid. Current-literature status, cited-primary verification, and the parent’s eventual integrated revision are not certified by this review.

---

## Parent reconciliation (not part of the independent review)

The report above was delivered by child `round3-source-review` / `IQTfZSd` and is preserved as received, with the harness output-revision metadata omitted. Its minor finding is resolved in `Round3SeedAudit.md`: the original delegated figures and hit totals are retained as superseded/unreproduced reports, alongside the independently checked revision-pinned counts. No reviewed Lean mathematics was edited. Parent integrated compilation and local integrity checks are distinct evidence layers documented in `Round3Outcome.md` and their logs; the reviewer did not review the integrated batch.
