# Source inventory: Roy, *Log-concavity And The Multiplicative Properties of Restricted Partition Functions*

## Scope, version, and coverage

This is a statement-fidelity inventory of the selected source `paper.tex` for arXiv:2404.03153. I read the complete 868-line file in order, including the introduction, definitions, proofs, final remarks, commented/disabled passages, and bibliography. The inspected bytes have:

- size: 62,890 bytes;
- SHA-256: `350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e`.

The current arXiv record identifies v4, submitted 10 May 2025, and names Arindam Roy. The source likewise has Roy as the active author at lines 29–32; Brennan Benfield is commented out at lines 25–28. The TeX file itself has no embedded version declaration, so the association of these exact bytes with v4 rests on their retrieval as the current source plus that metadata/author agreement, not on an internal version marker. Line numbers below refer only to the hash above.

I found **three active `conjecture` environments and two active `question` environments**. There is also an explicit prose question about least log-concavity cutoffs and several less formal research directions. Commented-out formulas are recorded as textual evidence where they explain an ambiguity, but are not promoted to source claims. Disabled theorem drafts at lines 397–441 are likewise not active statements.

## Definition and quantifier map

These dependencies must be fixed before faithful formalization.

### Partitions into powers

At lines 445–446, `p^k(n)` is the number of partitions of `n` into positive perfect `k`th powers. The natural precise reading is

`p^k(n) = [q^n] ∏_{j≥1} (1-q^(j^k))⁻¹`,

so parts may repeat and order is irrelevant. The product formula is an explanatory reformulation, not printed there. The conventional value `p^k(0)=1` is needed for cutoff statements at small indices but is not restated in this subsection. The superscript belongs to the function name; it is not `(p(n))^k`.

### m-ary partitions

At lines 542–543, for an integer base `m>1`, `b^m(n)` counts partitions of `n` into powers of `m`, including `m^0=1`. Thus the intended generating function is

`∑_{n≥0} b^m(n)q^n = ∏_{j≥0}(1-q^(m^j))⁻¹`.

Again, repetitions are unrestricted and order is ignored. The table uses positive `α,β`; the function naturally also has `b^m(0)=1`.

### Log-concavity and log-convexity

The paper's definitions at lines 47–50 are **eventual**, not global. For a sequence `x=(x_n)`, log-concavity means that some cutoff `n₀` satisfies

`x_n² ≥ x_(n-1)x_(n+1)` for every `n≥n₀`,

and log-convexity reverses the inequality. Consequently, “neither log-concave nor log-convex,” read against the paper's definitions, means there is no tail on which either weak inequality always holds. It is stronger than merely having one early counterexample to each global property. Index origin and the requirement `n≥1` for `n-1` need to be made explicit.

### Abundance and deficiency

Lines 55–58 call a sequence abundant when `x_m x_n ≥ x_(m+n)` and deficient when `x_m x_n ≤ x_(m+n)`, with `n≥m≥n₀` and finitely many exceptions mentioned in the surrounding definition. The grammar does not cleanly say whether `n₀` and the finite-exception allowance apply identically to both terms. Later tables call sequences “abundant” while listing failures, which only makes sense for an eventual/finite-exception notion. A formal statement should choose one of these, rather than silently alternate:

1. an eventual quadrant: `∃n₀, ∀n≥m≥n₀, ...`; or
2. a fixed domain with a finite exceptional set of ordered pairs.

They are related but not literally the same definition without hypotheses on the domain.

### Conditions 1 and 2

For positive real sequences, Condition 1 is printed at lines 69–72 in the theorem on eventual log-concavity:

`∃k≥0, x_(N+k)^(N+k+1) ≥ x_(N+k+1)^(N+k)`, with `N≥0`.

Condition 2 is printed at lines 204–207 for eventual log-convexity:

`∃k≥0, x_(N+k)^(N+k+1) ≤ x_(N+k+1)^(N+k)`, with that theorem taking `N>0`.

For `t=N+k>0`, these compare adjacent normalized roots, `x_t^(1/t)` and `x_(t+1)^(1/(t+1))`. At `t=0`, however, they reduce respectively to `x_0≥1` and `x_0≤1`; the normalized-root reformulation is unavailable. Line 89 appears to mistype the negation of Condition 1 with `≥` again; the negation of its existential weak inequality is a universal strict `<`, as the following argument itself uses.

The final questions reuse “Condition 1/2” for sequences assumed to have neither eventual log property, but do not supply a qualifying cutoff `N` or say how `N` is quantified. Under a detached reading in which each condition merely means that its displayed inequality holds at some adjacent pair, every positive pair satisfies at least one of the two weak comparisons (and equality satisfies both). The questions therefore need semantic clarification before translation.

## Active conjectures

### C1. Square-partition multiplicativity classification

- **Source:** lines 466–484, active label `p^k(n)_conj`; likely rendered as Conjecture 3.2. The source calls its array “Table 2” at line 467.
- **Domain stated:** positive integers `n≥m`; here the function is `p²`.
- **Main relation:** `p²(m)p²(n) ≥ p²(m+n)`.
- **Claim shape:** the displayed equality and failure cases are intended to be exhaustive; all remaining admissible pairs have strict `>`.

The equality cases are exactly:

- `m=1`, `n∈{1,2,4,5,6,9,10,13,14,18,22}`;
- `m=2`, `n∈{4,5,9,13}`;
- `m=3`, `n=4`;
- `m=4`, `n∈{5,6,7}`;
- `m=5`, `n∈{5,6,8,11,15}`;
- `m=6`, `n∈{8,10,12,14}`;
- `m=7`, `n∈{8,9,12,13,19}`.

The failure cases, meaning strict `<`, are exactly:

- `m=1`, every `n` outside `{1,2,4,5,6,9,10,13,14,18,22}`;
- `m=2`, every `n` outside `{1,4,5,9,13}` (after imposing `n≥m`, the listed `1` is unreachable);
- `m=3`, every `n` outside `{1,2,4}` (after imposing `n≥m`, `1,2` are unreachable);
- `m=4`, none;
- `m=5`, `n=7`;
- `m=6`, `n∈{6,7,11,15}`;
- `m=7`, `n∈{7,10,11,14,15}`.

No equality or failure rows are given for `m≥8`; exhaustiveness therefore makes all such pairs strict `>`. Notice that the failures for `m=1,2,3` are infinite families, not a finite global exception list. The opening words say the sequence “satisfies the inequality ... with instances of equality and failures”; literally an inequality cannot both hold and fail. The faithful reading is a three-way sign classification, not a universal inequality followed by exceptions.

### C2. Least eventual log-concavity cutoffs for power partitions

- **Source:** lines 486–499, the unlabeled conjecture immediately after C1; likely rendered as Conjecture 3.3.
- **Relation:** `(p^k(n))² ≥ p^k(n-1)p^k(n+1)`.
- **Quantifiers:** for each displayed `k`, `N_k` is intended to be the least cutoff such that the relation holds for every integer `n>N_k`.

The complete displayed data are:

| `k` | conjectured `N_k` |
|---:|---:|
| 2 | 1,041 |
| 3 | 15,655 |
| 4 | 637,854 |
| 5 | 2,507,860 |
| 6 | 35,577,568 |

The source associates this sequence with OEIS A346160. Leastness is essential: this is not merely a claim that each listed number is a valid upper cutoff. In the likely intended reading, `N_k` is the last failing index, so failure at `N_k` plus validity at every larger index establishes leastness.

There are two wording hazards. First, line 486 asks for the “smallest index for which log-concavity fails,” but the displayed definition makes `N_k` a **least tail cutoff / last possible failing index**, not the first failure. Second, it says “for `k≤6`,” while the table supplies only `k=2,...,6`. The ordinary partition case `k=1` is discussed separately in the introduction (eventual threshold 25), but it is not a row of this conjecture; `k=0` is not defined. A writer should not silently extend the displayed conjecture.

### C3. Multiplicativity of m-ary partition numbers

- **Source:** lines 558–602, active label `m-ary partition`; likely rendered as Conjecture 5.1. The table is labeled `mary_table` at line 598.
- **Stated table domain:** integer base `m∈{2,3,4,5}` and positive integers `β≥α`.
- **Relation:** `b^m(α)b^m(β) ≥ b^m(α+β)`.
- **Claim shape:** equality and failure (`<`) instances are purportedly listed in full, leaving strict `>` otherwise.

The following is a literal inventory of every active table row. Congruences are on `β`.

#### Base 2

Equality:

- `α=1`, `β≡0 (mod 2)`;
- `α=2`, `β∈{2,3}`;
- `α=3`, `β=9`.

Failure:

- `α=3`, `β∈{3,5,7}`.

#### Base 3

Equality:

- `α=1`, `β≡0 or 1 (mod 3)`;
- `α=2`, `β≡0 (mod 3)`;
- `α=8`, `β∈{7,8}`.

Failure:

- `α=1`, `β≡2 (mod 3)`;
- `α=2`, `β≡1 or 2 (mod 3)`;
- `α=4`, `β=8`;
- `α=5`, `β∈{4,5,7,8}`.

#### Base 4

Equality:

- `α=1`, `β≡0,1, or 2 (mod 4)`;
- `α=2`, `β≡0 or 1 (mod 4)`;
- `α=3`, `β≡0 (mod 4)`;
- `α=5`, `β∈{7,11,15}`;
- `α=6`, `β∈{6,7,10,11,14,15}`;
- `α=7`, `β∈{7,9,10,11,13,14,15}`.

Failure:

- `α=1`, `β≡3 (mod 4)`;
- `α=2`, `β≡2 or 3 (mod 4)`;
- `α=3`, `β≡1,2, or 3 (mod 4)`.

#### Base 5

Equality:

- `α=1`, `β≡0,1,2, or 3 (mod 5)`;
- `α=2`, `β≡0,1, or 2 (mod 5)`;
- `α=3`, `β≡0 or 1 (mod 5)`;
- `α=4`, `β≡0 (mod 5)`;
- the rectangle `7≤α≤9` and `6≤β≤9`.

Failure:

- `α=1`, `β≡4 (mod 5)`;
- `α=2`, `β≡3 or 4 (mod 5)`;
- `α=3`, `β≡2,3, or 4 (mod 5)`;
- `α=4`, `β≡1,2,3, or 4 (mod 5)`.

#### Internal inconsistencies and likely errors in C3

These should be preserved as source defects, not silently repaired.

1. The header requires `β≥α`, but the base-3 rows contain `(α,β)=(8,7)` and `(5,4)`. Since the relation is symmetric, sorting these gives the likely intended pairs `(7,8)` and `(4,5)`, but that is an editorial repair rather than the printed statement.
2. The base-2 row omits failures at `α=1` and odd `β`. For example, directly from the definition, `b²(1)b²(1)=1<2=b²(2)`, and `b²(1)b²(3)=2<4=b²(4)`. Thus the active table cannot be an exhaustive classification as printed.
3. The active base-5 rectangle is false under either the literal orientation or the table's `β≥α` restriction. For example, it includes `(7,7)`, but `b⁵(7)b⁵(7)=4>3=b⁵(14)`, so this is strict, not equality. It also misses the genuine equality `(6,9)`, where both sides are 4.
4. Source comments at lines 603–609 give the base-5 exceptional equalities as `(7,8),(8,8),(6,9),(7,9),(8,9),(9,9)`, which agree with the two elementary checks above, but those lines are commented out and cannot replace the active conjecture. Other comments at lines 587–601 propose formulas for `m≥6` and even a different base-5 range; they are evidence of drafting instability, not part of the rendered claim.
5. As in C1, the prose says the inequality is satisfied while the table lists failures. The intended mathematical object is a sign classification with exceptional pairs.

## Active questions

### Q1. Condition 1 plus deficiency without eventual log shape

- **Source:** Question 1, lines 617–619.
- **Verbatim mathematical content:** Does there exist a sequence which is neither log-concave nor log-convex, satisfies Condition 1, and is deficient?

### Q2. Condition 2 plus abundance without eventual log shape

- **Source:** Question 2, lines 622–624.
- **Verbatim mathematical content:** Does there exist a sequence which is neither log-concave nor log-convex, satisfies Condition 2, and is abundant?

Both are genuinely posed questions, but neither is ready to become a theorem type. The source does not say here whether the sequence is positive real-valued, where it is indexed, how the cutoff `N` in the named condition is obtained, or whether abundance/deficiency is global, eventual, or up to finitely many pair exceptions. Because the paper defines log-concavity/convexity eventually, there is no canonical `N` arising from either property for the sequences in question. Moreover, literal existential readings of Conditions 1 and 2 are very weak and can both hold (at different positions, or simultaneously at equality). A faithful formalization must first state an editorial interpretation and keep it distinct from the source question.

## Explicit prose-level open material

These passages are current-source research prompts, but are less theorem-shaped than C1–C3 and Q1–Q2.

### P1. Determine least eventual-log-concavity cutoffs

Lines 442–445 say that every sequence in the following three subsections is known to be eventually log-concave, but its smallest `N` for which log-concavity holds for all `n≥N` is either unknown or only conjectured. The subsections are:

1. `p^k(n)`, partitions into perfect `k`th powers (lines 445–499); C2 gives concrete conjectured data only for `k=2,...,6` and uses `n>N_k`, an off-by-one convention relative to this prose;
2. the fractional partition coefficients `p_α(n)` defined at lines 502–505 by `∑p_α(n)q^n=(q;q)_∞^α`;
3. the multiset partition function `p_A(n,k)` at lines 511–518.

This is an explicit cutoff-determination problem, but it does not provide candidate values for the latter two families. Its parameter domains are not clean enough to turn into one uniform conjecture. In particular, the source says the fractional result holds for any real `α`, while the printed positive power `(q;q)_∞^α` can have signed coefficients and the later multiplicativity theorem assumes `α>0`. The multiset result imports unspecified “same conditions” from Gajdzica's Theorem 1.1; those hypotheses must be retrieved before any formal statement.

### P2. General m-ary pattern

Lines 554–557 say that for every base `m`, the m-ary sequence “appears to be abundant,” with equality or failure governed by congruence classes when `α<m`, only finitely many equalities and no failures when `α≥m`, and a regular pattern for `m≥6`. This is conjectural prose, not a quantified formula. It is also problematic as written: C3 itself displays base-2 and base-3 failures whose smaller coordinate is at least the base, and “abundant” conflicts with the admitted failures unless eventual abundance is intended. The candidate congruence and exceptional-range formulas at lines 587–601 are TeX comments, so they cannot be represented as an active all-base conjecture.

### P3. Classification of the seventh sequence type

Line 626 says that sequences which are neither eventually log-concave nor eventually log-convex, satisfy neither Condition 1 nor Condition 2, and are neither abundant nor deficient certainly exist, but “more investigation is required to categorize exactly” which sequences have all those properties. This is an open-ended classification direction, not an existence question (existence is asserted) and not a statement with a specified classification invariant.

## Historical or answered questions/conjectures

These are not current open claims of this source.

1. **Ordinary partition log-concavity.** Lines 48–51 attribute to Chen the conjecture that `p(n)` is log-concave for `n>25` and to DeSalvo–Pak its proof; the next paragraph notes earlier eventual log-concavity by Nicolas (spelled “Nicholas” in the prose, cited as Nicolas). This is historical and resolved.
2. **k-colored partitions.** Lines 260–263 say that Chern–Fu–Tang conjectured log-concavity of the k-colored partition function and Bringmann–Kane–Rolen–Tripp proved it. The passage does not state a precise threshold or full hypotheses, so it should not be reconstructed from this paper alone.
3. **Plane partitions.** Lines 263–264 say Heim–Neuhauser–Tröger conjectured plane-partition log-concavity and Ono–Pujahari–Rolen proved it later in 2022. Again, no exact threshold is stated here.
4. **Are the sufficient conditions necessary?** The rhetorical questions at lines 226 and 243 ask whether the log-shape plus Condition 1/2 hypotheses are necessary for abundance/deficiency. The immediately following periodic and Fibonacci examples answer “no”; these are answered motivations, not open questions.
5. **Restricted-partition abundance.** Lines 265–268 describe power, fractional, and multiset partition functions as having established log-concavity but previously unproved abundance, then explicitly say the present paper proves abundance. Theorems at lines 460–464, 506–508, and 516–518 are the claimed answers, not conjectures.
6. The bibliography title “Fractional partitions and conjectures of Chern-Fu-Tang and Heim-Neuhauser” is only a cited title. No additional conjecture may be inferred from it.

## Fidelity risks and formalization blockers

1. **Index sets:** the paper uses `ℕ` without consistently fixing whether zero is included. Partition counts naturally require a value at zero; C1 and C3 restrict table coordinates to positive integers. Log-concavity requires `n-1` to exist.
2. **Strict versus weak and cutoff convention:** P1 uses `n≥N`; C2 uses `n>N_k`. A least `N` under one convention differs by one from the other. Equality is allowed in log-concavity.
3. **Leastness:** C2 must encode a minimum cutoff, not just validity beyond a supplied bound. This generally requires both the universal tail assertion and evidence that every smaller candidate fails (or, in this finite positive setting, failure at the listed cutoff if the convention is fixed).
4. **Table exhaustiveness:** C1 and C3 are written as complete equality/failure classifications. A formalization must include the residual strict-inequality clause; proving only the listed equalities is a substantial weakening. Conversely, C3 is demonstrably incorrect/incomplete as printed and should not be silently corrected.
5. **Coordinate symmetry and orientation:** multiplicativity is symmetric in the two coordinates, but the tables choose the representative `second≥first`. The base-3 C3 rows violate that convention. Either preserve literal ordered pairs or state and justify a normalization map before sorting.
6. **Finite exceptions versus eventual quadrants:** the source's definition and usage of abundance/deficiency are grammatically inconsistent. A future theorem should name the selected notion explicitly rather than rely on the overloaded adjective.
7. **Conditions 1/2:** they depend on `N`, positivity, exponentiation, and an existential `k`. Q1/Q2 omit the provenance and quantification of `N`. Their intended normalized-root interpretation excludes index zero and is not equivalent there.
8. **Example-based motivation is unreliable:** the period-4 sequence at lines 228–241 is abundant, while its reciprocal is deficient; final prose at lines 611–614 describes the direction oppositely and misreferences example labels. The Fibonacci sequence starts with `F₀=0`, outside the main theorems' positive-real hypothesis, and its reciprocal is undefined at index zero. These examples cannot resolve Q1/Q2 without an explicit index restriction.
9. **Fractional coefficients:** the printed generating function uses `(q;q)_∞^α`, not its reciprocal. This sign convention, the “any real `α`” assertion, and later positivity-dependent arguments require reconciliation from the cited primary paper before defining a Lean object or theorem.
10. **Multisets:** `A={a_i}` is a nondecreasing sequence and the first `k` entries form a multiset, so repeated denominations represent colors/copies in a way that must be specified. The external hypotheses referenced as Gajdzica's Theorem 1.1 are absent here.
11. **Attribution/numbering:** likely rendered conjecture numbers above are inferred from active section counters, not from a compiled PDF. Stable TeX labels and line anchors should be preferred. The source's reference to the `k=1` case after C1 concerns the analogous ordinary-partition result, not the square-partition conjecture itself.

## Inventory conclusion

Within the fully inspected source, the current explicit inventory is exactly:

- three active conjectures: C1, C2, C3;
- two active questions: Q1, Q2;
- one explicit prose cutoff problem spanning three restricted-partition subsections (P1);
- two informal research directions (P2, P3).

The historical/answered items above are excluded from the current-open count. Commented and disabled text is not counted as an active claim. This is paper-wide coverage of the selected source version only; it is not a literature-wide claim that no later paper has answered these questions.
