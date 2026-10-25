# ROUND4 independent source-to-code review

Reviewer: independent child `r4-independent-review` / GAoQBuo, model gpt-6.1-sol,
not either writer. Returned report is retained here in condensed form; exact
compiler outputs are copied into `Round4Independent{WooleyClaims,SylvesterSupport,WooleyProbe,SylvesterSupportProbe}.log`.

**Verdict: no actionable semantic defect found within the assigned scope.**
No critical, high, medium or low finding. Six Wooley statements faithfully
translate **resolved source results**, not six new open conjectures and not six
completed proofs. The Sylvester additions prove the intended conditional bridge
without using admitted global squarefreeness. No reviewed files or configuration
were modified by the reviewer.

## Exact artifacts and source identity

- Wooley revision reviewed: `86de1a1a5ada37645811b5cb6d3cbbec25e06624`.
- Sylvester revision reviewed: `a34ef61d7ce0888bc57c6f56ec6fcd3c6ce14e1c`,
  read via exact `jj --ignore-working-copy file show -r` exports.
- Parent byte comparisons against the following reported hashes pass:

| Artifact | SHA256 |
|---|---|
| WooleyClaims.lean | a659d007f4b06590f59e4eacb76d86c9fbe444ba9a8e9fbafcd78af768fd7abf |
| WooleyProbe.lean | 6fd1a7b7f097864f30029159f64448c76e799d3653debd22d4435fab1644d744 |
| SylvesterSupport.lean | e7a923ebee2bd0c40c82e6306d6a31e1eaf757681c0fa1e78e83352a2a9e0239 |
| SylvesterSupportProbe.lean | bf68420e2059402e37c851160232d74bf7ffa0c2e21960b825f137cfbb147d94 |
| imported EuclidMullin.lean | 9db78b3a8c3b2ff01c5f57606dc0efe236c5bdc3ba8df5991eb3b46f7d4f4fe6 |
| imported A137328Refutation.lean | 44aa2c301a91085f0c50316ad22e14ffc1b74a164bd6ce1ccb2f5f10c2794002 |
| imported MullinSecondClaims.lean | eb911c7ede2c01d76c3f94dc9669a356a3a5041bfbb5bd1b91f0ba469412f9f7 |

Reviewer read the entire pinned Wooley primary, 280 lines /11893 bytes,
SHA256 `9161728d1e027bd5af518f8ab4ba37e12b86db3fa71085508baa6083613b84b3`.
Also read actual Booker M17 context, arXiv:1107.3318v2 TeX145–163,
full retained-source SHA256
`24e3fe38b64f08461f6925717f6e6a8d00d2603bcf335404e9624062369a24a1`.
No new source discovery or journal-version comparison was performed.

## Complete Wooley inventory and duplicate boundaries

All11 rows are accounted for. W01 is historical Euclid; W02 is the **sole
explicit open conjecture**, identical to accepted ordinary deterministic C1.
W03/W04 are reported Pomerance coverage/order, already accepted M19. W05 is
Booker's existential complementary-divisor choice-path result, not every path
and not deterministic Chua. W06–W11 are resolved assertions. Abstract repeats
W06; W07 proof intermediates are inventoried in the audit, not manufactured
as additional open questions. Computational-value/zero-knowledge rhetoric
introduces no missed precise assertion.

| Source assertion | Code lines | Independent fidelity assessment |
|---|---|---|
| W06, TeX210–213 | WooleyClaims105–107 | Full prime order, source p_(k+1) = Lean index k; genuine seed2/prefix recursion. |
| W07, TeX222–234 |111–114| Every n>1; no added squarefree/primorial hypothesis; minimum over all absent primes, with primality/nondivisibility. |
| W08, TeX236–239 |118–120| Same actual recurrence/full order; literal real-log natural ceiling in definition27–28, no unproved Nat.clog substitution. |
| W09, TeX240–242 |125–129| ALL interval primes, lower nonstrict/upper strict, imported actual primorialFirst, correct next-prime index. No converse factor restriction. |
| W10, TeX249–253 |133–138| N>1, strict exceeding N, triple right-associated tower, minimum over ALL divisors d>1. |
| W11, TeX253–256 |143–147| All naturals N, distinct smaller factorial exponent. No silent N>1 restriction. |

Definitions32–39 are genuine deterministic objects, not conclusions disguised
as sequences. Prefix-product support exposes exactly k+1 actual labels.
Imported primorialFirst is literally the product of Nat.nth Prime i for i<k,
not primes bounded by k. All tower parentheses are correct. Minimum predicates
retain universal competitors and intended domains. minFac0=2/minFac1=1 are
explicitly distinguished; the all-divisor bridge excludes argument1. At N0/1,
the factorial-refinement integer is0 and its least divisor>1 is2, independently
proved rather than using the empty Nat.divisors0 finset. Including0 is a
transparent valid boundary extension if source naturals start at1. No
vacuity/indexing/totalization defect was found.

## Full M17 conditional, not a squarefreeness proof

Booker147–157 explicitly gives S0 empty, insertion of **all** prime factors,
and s0=2. SylvesterSupport27–31 matches. Imported Sylvester recurrence and its
proved prefix bridge match the explicit source indexing. Lines64–86 prove
the stronger local-prefix theorem assuming squarefreeness exactly at i<n;
lines91–95 supply the literal source-wide conditional with explicit global
hypothesis; lines100–119 prove the generated-prime clause with witness i<n.
Empty-stage products are1. Freshness comes from consecutive-number coprimality.
Squarefreeness is used precisely to identify distinct-factor product with the
new term. No invocation of admitted all_sylvester_numbers_squarefree occurs.
The introductory source indexing inconsistency is documented, not concealed.

## Independent execution and transitive axioms

Reviewer exported exact files under `/tmp/round4-independent-review-01a17150/`,
compiled local dependency chain, both modules and both retained probes with
Lean4.33.0-rc1, commit62eed1db4d67327ec8120be05f1a1b0847d74561,
`-DautoImplicit=false`, using a temporary LEAN_PATH overlay. All commands exit0;
workspace was not mutated. Parent retains the four full returned compile/probe
logs and separately performed canonical Lake targets and integrated audits.

Fresh and retained full axiom output agrees: **8 Wooley +6 Sylvester supports
exclude sorryAx; all6 Wooley source-result translations include sorryAx**.
Supports use at most propext/Classical.choice/Quot.sound; no enlarged trust.
Fresh probes confirm API binders, imported primorial, boundaries and Sylvester
stages0–5: paired products1,2,6,42,1806,3263442, with both13 and139 at stage5.
These finite checks verify conventions, not universal results.

## Remaining gate boundary

Six resolved Wooley proofs remain admitted. Global Sylvester squarefreeness is
still unproved; its new bridge is conditional and independent of the admission.
Canonical Lake targets, final integrated bytes, schema/ledger and broader
history audits are parent responsibilities. This review is semantic approval
within scope and independent focused compiler evidence, not proof completion
or blanket permission to integrate.
