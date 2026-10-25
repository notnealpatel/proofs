# Independent semantic review

**Verdict: qualified pass; no actionable meaning defect found.**

An independent read-only reviewer read the complete 337-line primary TeX of
Booker, *A variant of the Euclid–Mullin sequence containing every prime*,
arXiv:1605.08929v1, and compared the five declarations in
`EuclidMullin.lean` against the primary text rather than only the writer's
summary. The review preceded two proof-only rewrite corrections; definitions
and theorem types were unchanged by those corrections. Compilation and
axiom validation were performed separately in the integrated workspace.

## Inventory

The reviewer confirmed exactly five explicit open/conjectural claims:
C1 ordinary deterministic coverage; C2 existence of an ordinary covering
path; C3 Chua coverage; C4 Alekseyev's least quadratic-residue prime; C5 full
`S_q` unit coverage. The main generalized-existence theorem, known
second-sequence/Pomerance results, the weaker `S_q` cardinality lemma, and
vague “very thin” prose are correctly not counted as new open claims.

## Declaration-by-declaration assessment

- **C1:** the actual zero-based empty-seed least-factor orbit is used, with
  empty product one. Universal prime coverage is exact.
- **C2:** the ordinary `1 + seed-product * earlier-product` recurrence,
  injectivity, prime terms, and seed avoidance define a genuine distinct
  stream. Coverage correctly includes both the finite seed and the path.
  **Qualification:** the text first defines arbitrary finite seeds, but its
  local question might conventionally mean the empty seed. The artifact
  uses literal existential `∃ P, a`, not universal seed coverage and not a
  silently imposed empty seed. Equivalence of these readings is not claimed.
- **C3:** the actual deterministic global least-factor divisor-product
  recurrence is faithful. On reachable squarefree prefixes, divisors and
  subsets correspond, with complement product `N/d`. Repeated complementary
  factors do not change the least prime factor. Prefix squarefreeness and
  this correspondence are mathematically valid invariants but not yet
  additional Lean lemmas in this batch.
- **C4:** nonzero-square solvability is exactly the odd-prime Legendre
  symbol-one condition; candidate membership and minimality are both
  present. **Qualification:** source “always” meets an undefined ordinary
  Legendre symbol at the initial denominator two. The Lean conjunction
  states the forced initial term two and uses the residue condition from
  `n≥1`. It does not assert literal Legendre notation is defined at two.
  A Kronecker extension at the initial stage belongs to the OEIS convention,
  not an unqualified identity with the paper's wording.
- **C5:** the product is over primes strictly below `q`. Positive divisors
  of that squarefree product are coprime to prime `q`; canonical natural
  representatives `0<a<q` therefore express precisely all units. The
  exclusions five and seven are not themselves claims of failure.

## Nonvacuity

C1/C3 concern genuine deterministic sequences and all prime values. C2's
finite seed cannot itself contain all primes; its infinite stream is
constrained, not an arbitrary surrogate. C4 includes a satisfying candidate
as well as minimality and has an inhabited stage range. C5 admits, for
example, `q=2,a=1`. No dummy predicate, repeated-witness infinitude, or
conclusion true solely by encoding was identified.

All five source claims remain intentionally admitted. This review is a
semantic assessment, not a proof of the conjectures or a claim that the two
source ambiguities have been historically resolved. The explicit choices
above must remain attached to the declarations in later reuse.
