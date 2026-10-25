# Source audit: Booker, *A variant of the Euclid--Mullin sequence containing every prime*

## Source, version, and coverage

- **Primary text read:** the complete supplied file
  `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1605-08929/paper.tex`
  (337 lines, 14,866 bytes), from `\documentclass` through `\end{document}`. I read the
  abstract, all of §1 (including acknowledgements), all of §2 and its proofs, and the
  complete bibliography in order. There are no appendices, numbered remarks, or concluding
  section after the proof.
- **Identity/version:** Andrew R. Booker, *A variant of the Euclid--Mullin sequence
  containing every prime*, arXiv:1605.08929 [math.NT]. The supplied TeX has no `\date`,
  arXiv version stamp, or journal metadata. The arXiv abstract-page metadata retrieved for
  this audit says that there is only **v1**, submitted 28 May 2016 at 19:49:03 UTC, and gives
  the journal reference *Journal of Integer Sequences* 19 (2016), Article 16.6.4. Thus the
  artifact is naturally identified with arXiv:1605.08929v1, although that suffix is not
  encoded in the artifact itself.
- **Supplementary retrieval:** supplied OEIS text snapshots for A000945 and A167604 were
  inspected only to clarify deterministic recurrences. They are living records (the supplied
  snapshots carry 2026 edit stamps), not evidence for what Booker's 2016 source said. Any
  facts below attributed to Booker come from `paper.tex`.
- **Full-text limitations:** none within the supplied primary artifact: it is syntactically
  complete and includes the references. The cited works were not audited, so this is a
  paper-wide inventory, not a literature-wide status check. Unnumbered TeX line ranges below
  are supplementary locators; the quoted paragraph openings are the durable anchors.

## Definition and meaning map

### D1. Ordinary Euclid sequence (Introduction ¶1, “Given a finite set ...”; lines 33–42)

For a finite **set** of primes `P = {p₁,…,pₖ}`, choose a prime divisor

\[
p_{k+1}\mid 1+\prod_{i=1}^k p_i.
\]

The new prime is distinct from all old primes. Repeating gives an infinite sequence of
pairwise distinct primes. A sequence obtained this way is an **Euclid sequence with seed
`P`**. The displayed indexing is an enumeration of the seed, but the transition depends only
on its product, hence only on the set.

- Empty seed convention: `∏ ∅ = 1`, so the first transition factors `2` and is forced to
  choose `2`.
- The **Euclid--Mullin sequence** A000945 is deterministic: start with the empty seed and at
  every transition choose the least prime factor. In 1-based notation,
  `p₁ = 2` and `pₖ₊₁ = minFac(1 + ∏_{i≤k} pᵢ)`.
- A general Euclid sequence is branching: choosing an arbitrary prime factor is part of the
  data. It must not be conflated with the deterministic least-factor sequence.
- Restricting the generalized construction below to `I = ∅` gives this ordinary transition.

### D2. Second Euclid--Mullin sequence (Introduction ¶2, parenthesis; lines 49–53)

Start empty and choose the **largest** prime factor of `1 + ∏ pᵢ` at every step. The source
states as known that this deterministic sequence omits infinitely many primes. This is a
negative result about one sequence, not evidence against the existential ordinary-Euclid
question C2 below.

### D3. Generalized Euclid sequence (Introduction ¶3–4, “Precisely ...”; lines 60–77)

At a state `P = {p₁,…,pₖ}`, choose both a subset `I ⊆ {1,…,k}` and a prime divisor of

\[
N_I=\prod_{i\in I}p_i+
    \prod_{i\in\{1,\ldots,k\}\setminus I}p_i. \tag{GE}
\]

Append that divisor. Each old prime divides exactly one of the two complementary products
and not the other, so `N_I` is coprime to `∏ P`; consequently the appended prime is new.
The process is therefore infinite and has distinct terms. A sequence arising from these
choices is a **generalized Euclid sequence with seed `P`**.

Equivalent state formulation (recommended for formalization): if `n = ∏ P`, choosing `I`
is choosing a divisor `d = ∏_{i∈I}pᵢ`, and (GE) is `d + n/d`. This equivalence uses that
`P` consists of distinct primes, so `n` is squarefree and every positive divisor corresponds
to a subset. The source sometimes uses subsets and later uses divisors; that dependency must
be retained.

Important quantifiers: Booker's theorem is existential in the entire future path. It does
**not** say every generalized Euclid sequence covers the primes, and it does not produce one
seed-independent deterministic rule.

### D4. Chua's sequence A167604 (Introduction ¶5, “One particular ...”; lines 78–92)

Start from the empty seed and choose `pₖ₊₁` “as small as possible” at each generalized
transition. This means the least prime globally available over all subset choices, not merely
the least factor after an independently chosen subset. If `n = p₁⋯pₖ`, the source gives the
equivalent deterministic rule

\[
p_{k+1}=\operatorname{minFac}\!\left(\prod_{d\mid n}(d+n/d)\right). \tag{Chua}
\]

The empty case has `n=1`, one divisor `d=1`, and product `2`, so the first term is `2` without
an exceptional initialization. (The supplied current OEIS snapshot states the same and lists
initial terms `2,3,5,11,37,13,7,…`; these values are supplementary, not printed in Booker.)
Complementary divisors duplicate factors in the product, but multiplicity does not change its
least prime factor.

For some divisor `d | n`, the selected prime divides `d+n/d`, hence

\[
d^2+n\equiv0\pmod {p_{k+1}},\qquad
\left(\frac{-n}{p_{k+1}}\right)=1. \tag{Q}
\]

For the Legendre-symbol conclusion, `d` is invertible modulo the new prime. The first step
has `p₁=2`, for which the ordinary Legendre symbol is not defined; (Q) should therefore be
formalized only for later (odd) terms, or with an explicitly chosen extension such as the
Kronecker symbol. The source does not spell out this edge case.

### D5. The residue set `S_q` (Proof §2 opening; lines 109–126)

For a prime `q`,

\[
S_q=\{d+q\mathbb Z: d>0,\ d\mid\prod_{p<q}p\}
    \subseteq(\mathbb Z/q\mathbb Z)^\times. \tag{Sq}
\]

Thus `d` is a squarefree positive integer all of whose prime factors are `< q` (the source
calls these “squarefree, `(q−1)`-smooth” integers). `S_q` is a **set of residue classes**, so
collisions are discarded. It is not the set of integers and not a multiset. Lemma `l:Sq`
proves only `#S_q > (q−1)/2`; it does not prove C5's proposed equality.

### D6. Pomerance's variant (Introduction final paragraph; lines 94–104)

At a state `P`, choose a prime `p` not already in `P` for which there exists a positive divisor
`d | ∏ P` with `p | d+1`. Starting empty and globally minimizing the next prime gives a
specific deterministic sequence. Booker reports as known that it contains every prime and,
more strongly, that its 1-based term `pₖ` is the `k`th smallest prime for every `k ≥ 5`.
Unlike (GE), the raw `d+1` rule needs the explicit `p ∉ P` condition; it does not automatically
produce a new prime.

## Complete inventory of explicit questions and conjectural/open claims

### C1. Mullin's question: does the Euclid--Mullin sequence contain every prime?

- **Anchor:** Introduction ¶2, “One of the central questions ...”; lines 44–49.
- **Source wording/status:** posed by Mullin in 1963; “Does the Euclid--Mullin sequence
  contain every prime number?” Booker says Shanks gave a compelling heuristic argument that
  the answer is yes. The paragraph treats it as open.
- **Exact mathematical content:** for the unique least-factor sequence from D1,
  `∀ q, Nat.Prime q → ∃ k, pₖ = q`.
- **Do not weaken to:** infinitely many distinct primes (already automatic), arbitrarily large
  primes, or a generalized/branching sequence containing all primes.
- **Suggested declaration shape (conjecture, not theorem):**
  `∀ q : ℕ, Nat.Prime q → q ∈ Set.range euclidMullin`.
  The recurrence and empty product should be part of `euclidMullin`, not hypotheses left to
  an unconstrained sequence parameter.

### C2. Broader ordinary-Euclid existence question

- **Anchor:** same paragraph, lines 47–49: “even the broader question of whether there is
  *any* Euclid sequence containing every prime number remains open.”
- **Source wording/status:** explicitly open in the paper. This is distinct from C1 because
  arbitrary prime-factor choices are allowed, but it remains the **ordinary** `1+product`
  construction, not Booker's generalized construction.
- **Exact content:** existential over a complete branching path, followed by universal over
  primes: `∃ a, IsEuclidSequence a ∧ ∀ q, Prime q → q ∈ range a`.
- **Seed scope is under-specified in this sentence:** “Euclid sequence” was defined in ¶1
  with an arbitrary finite seed, whereas the immediately preceding Euclid--Mullin example
  starts at `k=0`. A literal expansion of the defined term is
  `∃ P a, seedOK P ∧ IsEuclidPathFrom P a ∧ coversAllPrimes (P,a)`; a conventional
  empty-seed reading specializes to `P=∅`. These are not formally equivalent on the basis of
  this paper. A downstream declaration should either retain an existential seed or document
  that it is choosing the empty-seed interpretation; it must not strengthen the source to
  “for every seed.”

### C3. Chua coverage question

- **Anchor:** Introduction ¶5, lines 78–83: “A natural question, analogous to Mullin's, is
  whether Chua's sequence itself contains every prime.”
- **Source wording/status:** the answer “seems very likely, but difficult to prove.” Thus it
  is an open question/author expectation, not a result of Theorem `t:main`.
- **Exact content:** `∀ q, Prime q → ∃ k, chua k = q`, where `chua` is the deterministic
  global-minimum recurrence (Chua), including its dependency on all earlier terms.
- **Key distinction:** Theorem `t:main` proves that *some* choice path from each seed covers
  every prime. It does not establish coverage for the greedy Chua path.

### C4. Alekseyev's least-quadratic-residue conjecture

- **Anchor:** Introduction ¶5 parenthesis, lines 84–90, especially “Alekseyev has conjectured
  that `p_{k+1}` is always the smallest prime satisfying this constraint.” Attribution is to
  Alekseyev via OEIS A167604.
- **Constraint referred to:** exactly (Q), namely
  `Legendre(-n, r) = 1` for `n = p₁⋯pₖ`, not merely that `r` is absent, and not merely that
  some subset sum is divisible by `r`.
- **Exact content:** at every applicable Chua stage, `pₖ₊₁` equals the least prime `r` for
  which `(-n/r)=1`. The proven implication in the source gives only that Chua's next term is
  **a** prime satisfying the constraint, hence is at least the least such prime; the reverse
  realizability by a divisor `d | n` is conjectural.
- **Suggested declaration shape:** for `k ≥ 1` (so the next prime is odd),
  `chua (k+1) = Nat.find (fun r => Nat.Prime r ∧ legendreSym (-n k) r = 1)`.
  With 0/1-based indices adjusted, `n k` must be the product of exactly the preceding terms.
  To include the initial `2`, first define a symbol at denominator `2`; do not silently call
  it a Legendre symbol.

### C5. Proposed equality for `S_q`

- **Anchor:** Proof §2 opening paragraph, lines 116–123: “From computation for small `q`, it
  seems likely that `S_q=(Z/qZ)^×` for all `q∉{5,7}`. We are not aware of a proof.”
- **Source wording/status:** explicit author conjectural expectation based on small
  computation; no external attribution. It is not labeled “Conjecture,” but is plainly an
  open universal claim in the text.
- **Exact content:** for every prime `q` other than `5` and `7`, **every nonzero residue modulo
  `q`** is represented by a positive divisor of the primorial `∏_{p<q}p`.
- **Suggested declaration shape (conjecture):**
  `∀ q, Nat.Prime q → q ≠ 5 → q ≠ 7 → Sq q = Set.univ`, where `Sq q` is a finset/set inside
  `(ZMod q)ˣ`. The exceptions are exclusions, not claims that equality fails there.

These five are all the explicit questions or conjectural/open mathematical claims in the
complete text. There are no further open-problem statements in the remainder of §2 or after
its proof.

## Answered or contextual claims that must not be catalogued as current open problems

1. **Booker's generalized existence result, Theorem `t:main`** (lines 70–77):
   for **every finite set `P` of primes**, there **exists** a generalized Euclid sequence with
   seed `P` containing **every prime**. This is the paper's affirmative answer for the
   generalized branching construction. A faithful state-based type is:

   ```text
   ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
     ∃ A : ℕ → Finset ℕ,
       A 0 = P ∧
       (∀ t, ∃ p, generalizedStep (A t) p ∧ A (t+1) = insert p (A t)) ∧
       (∀ q, Nat.Prime q → ∃ t, q ∈ A t).
   ```

   A sequence-valued type is also possible, but must represent the finite seed, future terms,
   and transition witnesses. The proof reduces this theorem to the proposition at lines
   186–191: if `q` is the least prime absent from `P`, some finite generalized continuation
   from `P` contains `q`. Iterating and concatenating those finite continuations is an
   additional formal construction hidden by “follows by induction.”

2. **Second Euclid--Mullin sequence** (lines 49–53): known to omit infinitely many primes.
   This is a negative solved result, cited to Booker and Pollack--Treviño.
3. **Generalized sequences are infinite and pairwise distinct** (lines 62–68): proved
   immediately by coprimality, not posed as open.
4. **Pomerance variant** (lines 94–104): the greedy sequence contains every prime and has
   `pₖ` equal to the `k`th smallest prime for `k≥5`; reported as known, not conjectured here.
5. **The weak `S_q` bound**, Lemma `l:Sq` (lines 124–131): `#S_q>(q−1)/2` for every prime
   `q`; this is the proved substitute for C5.
6. The paragraph at lines 54–58 says that proving much about any particular Euclid--Mullin
   graph “remains an elusive goal.” It names no property or quantified question, so it is
   research-context prose, not a formalizable sixth open problem.
7. The statement at lines 90–92 that the author “cannot rule out the possibility that Chua's
   sequence is very thin” is a caution, not a defined conjecture: “very thin” has no stated
   density or counting-function meaning. It should remain attached to C3 as motivation and
   must not be promoted to a theorem type.
8. The noted difficulty of bounds for gaps between sign changes of a quadratic character is
   likewise methodological context, not a precise question in this paper.

## Recommended core formal definitions/theorem interfaces

A set-state interface most faithfully handles unordered seeds and avoids arbitrary seed
enumerations:

```text
seedOK (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
prodP  (P : Finset ℕ) := ∏ p in P, p

generalizedStep (P : Finset ℕ) (p : ℕ) :=
  Nat.Prime p ∧ p ∉ P ∧
  ∃ I : Finset ℕ, I ⊆ P ∧
    p ∣ (∏ x in I, x) + (∏ x in P \ I, x)

ordinaryStep (P : Finset ℕ) (p : ℕ) :=
  Nat.Prime p ∧ p ∣ (1 + prodP P)
```

The explicit `p ∉ P` in `generalizedStep` is mathematically redundant under `seedOK`, but is
useful as a contract; prove redundancy from coprimality rather than assume it. For an ordinary
step it is also derivable. Define paths either as increasing states or as a stream plus a
running-state recurrence. Coverage should always be `∀ q, Prime q → ...`, not equality with
all naturals.

Suggested separate interfaces:

- `isEuclidMullin`: ordinary recurrence plus least prime factor at every step.
- `isEuclidPathFrom P`: arbitrary ordinary factors, used for C2.
- `isGeneralizedPathFrom P`: arbitrary subset/factor witnesses, used for `t:main`.
- `isChua`: generalized admissibility plus global least next prime, preferably implemented by
  the divisor-product recurrence (Chua) after proving its equivalence to subset minimization.
- `Sq q : Finset (ZMod q)ˣ`: image of divisors of the primorial below `q`; prove units using
  the absence of `q` among those factors.

The source's main proposition is worth exposing separately:

```text
leastMissing P q := Nat.Prime q ∧ q ∉ P ∧ ∀ r < q, Nat.Prime r → r ∈ P

-- finite reachability, not necessarily a one-step transition
∀ P q, seedOK P → leastMissing P q →
  ∃ P', GenReachable P P' ∧ q ∈ P'
```

Here `GenReachable` must retain a finite list of legal transitions; using only `P ⊆ P'` would
lose the construction.

## Fidelity risks and formalization blockers

1. **Apparent denominator typo in the primary source.** In the proof of the proposition,
   lines 205–211 choose `p` with `(p/q)=-1`, put `n'=pn`, and then print
   `(-n'/p)=1`. Since `p | n'`, the Legendre symbol with denominator `p` is `0`, not `1`.
   The argument needed for “follow this by `q`, as above” is evidently
   `(-n'/q)=(-n/q)(p/q)=1`. A formalization must record the printed statement and repair it
   only as an explicit erratum; it must not silently transcribe `/p` as `/q`.
2. **Index origin and the symbol at 2.** The prose uses `p₁,…,pₖ`; Lean sequences commonly
   start at 0. Empty products must yield the forced first term `2`. Legendre-symbol claims
   need an odd-denominator guard and do not literally cover that first term.
3. **Set versus sequence.** Seeds and proof states are finite sets; construction outputs are
   ordered sequences. The same prime never recurs, but this must be proved before identifying
   a sequence prefix with a finset product. “Contains every prime” includes primes already in
   the seed.
4. **Branching versus deterministic rules.** Ordinary/generalized Euclid paths quantify over
   choices. Euclid--Mullin, second Euclid--Mullin, Chua, and greedy Pomerance rules are
   deterministic only after specifying a minimum/maximum over all admissible choices.
5. **Existence of extrema.** `minFac` needs a number greater than 1; largest factors need
   finiteness/nonemptiness; Chua's global minimum needs the nonempty finite family of subsets.
   These obligations are easy but cannot be hidden in a partial definition.
6. **Subset/divisor equivalence.** Replacing `I` by `d | n` relies on squarefreeness of the
   product of distinct primes. Natural-number division `n/d` is exact only under the divisor
   hypothesis. Complementary subsets/divisors cause duplicates if represented as a multiset,
   though they do not affect least prime factor.
7. **Residues and cardinalities.** `S_q` is an image set in the unit group. Formalization must
   manage coercions among naturals, `ZMod q`, and `(ZMod q)ˣ`, and image deduplication. The
   phrase `(q−1)`-smooth is descriptive; definition (Sq), not a generic smoothness predicate,
   controls the object.
8. **Least missing prime.** Its existence uses finiteness of `P` and infinitude/unboundedness
   of primes. In the `q=2` case, “`n+1` is even” also uses that absence of 2 means every prime
   in `P` is odd.
9. **Finite stabilization argument.** Lines 216–228 repeatedly enlarge `S` until `q` is
   available or `S` stabilizes. A proof assistant needs a finite-state/cardinality termination
   argument and must carry the changing `P`, `n`, `T`, and `S`; `T` is state-dependent.
10. **One-step residue update.** The equality represented in prose by replacing `S` with
    `S ∪ pS` depends on `p` being a new prime and on divisors of `pn` splitting uniquely into
    old divisors and `p` times old divisors.
11. **Nonconstructive/large dependencies.** A full proof would need the cited Rogers
    squarefree-density estimate, Hasse bound for an elliptic curve, Weil bound for a genus-2
    curve, cyclic subgroup facts for finite fields, and explicit finite checks in Lemma
    `l:hyp` (`q∈{3,5,11,17}` as applicable) and at the end (`q∈{7,13}`). The paper says
    “check/verify directly” but supplies no tables or certificates.
12. **Do not formalize vague prose.** “Significant chance,” “very thin,” “compelling
    heuristic,” and “elusive goal” have no numerical definitions here.

## Bottom line

The paper contains five open/conjectural items: Mullin coverage (C1), existence of any
covering ordinary Euclid path (C2), Chua coverage (C3), Alekseyev's least-Legendre-prime rule
(C4), and full coverage by `S_q` outside `{5,7}` (C5). Its proved centerpiece is instead the
existential covering theorem for the more permissive generalized branching construction.
Those modalities and the dependencies in D1–D6 must remain separate in any downstream Lean
statement.
