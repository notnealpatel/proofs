# Lean audit: Booker’s Euclid–Mullin and Chua claims

## Artifact and source

- **Lean artifact:** `Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean`
- **Namespace:** `EuclidMullinClaims`
- **Primary source:** Andrew R. Booker, *A variant of the Euclid–Mullin sequence containing every prime*, arXiv:1605.08929v1 (2016), complete supplied `paper.tex`.
- **Lean environment:** the project’s current Mathlib environment, with `import Mathlib` and `set_option autoImplicit false` in the artifact.
- **Status convention:** the five open source claims have transparent theorem statements and `by sorry` proof bodies. Definitions do not hide admissions. The eleven supporting theorems have ordinary proof bodies and are audited separately below.

Lean sequences are zero-indexed. Thus Lean term `0` is the source’s `p₁`, while `ordinaryProduct n` and `chuaProduct n` contain exactly the terms at indices in `Finset.range n`, i.e. the source terms preceding `pₙ₊₁`.

## Meaning-bearing definitions

### Ordinary deterministic orbit

```lean
def ordinaryProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 => ordinaryProduct n * Nat.minFac (ordinaryProduct n + 1)

def euclidMullin (n : ℕ) : ℕ :=
  Nat.minFac (ordinaryProduct n + 1)
```

This is the source’s empty-seed least-prime-factor construction, not an arbitrary sequence satisfying a coverage property. The empty product is genuinely `1`; each successor is generated from the preceding state.

### Branching ordinary Euclid paths

```lean
def ordinaryEuclidFrom (P : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p) ∧
    Function.Injective a ∧
    (∀ n, a n ∉ P) ∧
    ∀ n, Nat.Prime (a n) ∧
      a n ∣ 1 + P.prod id * (Finset.range n).prod a

def coversSeedAndPath (P : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ∈ P ∨ ∃ n : ℕ, a n = q
```

`P` is a finite set rather than a list, matching the source’s finite prime seed. The clauses state, respectively: every seed element is prime; subsequent terms are distinct; no subsequent term repeats a seed prime; and each subsequent term is a prime divisor of one plus the seed product times all earlier path terms. Coverage counts a prime appearing either in the seed or later path. Freshness is explicit rather than inferred silently.

### Chua orbit

```lean
def factorProduct (N : ℕ) : ℕ :=
  N.divisors.prod (fun d => d + N / d)

def chuaProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 => chuaProduct n * Nat.minFac (factorProduct (chuaProduct n))

def chua (n : ℕ) : ℕ :=
  Nat.minFac (factorProduct (chuaProduct n))
```

This uses Booker's displayed deterministic formulation
`minFac (∏ d ∣ N, (d + N/d))`. It therefore selects the least prime globally available across the generalized subset choices, rather than first making an arbitrary choice and then minimizing within it. `Nat.divisors` and natural division are used only on the positive recursive orbit; the support lemmas establish this positivity. For a squarefree prefix product, the divisor formulation corresponds to choosing a subset of earlier distinct primes, with the complementary product equal to `N / d`.

### Quadratic residue predicate and Booker’s lower-prime product

```lean
def NegIsNonzeroSquareModPrime (N p : ℕ) : Prop :=
  Nat.Prime p ∧
    ∃ x : ZMod p, x ≠ 0 ∧ x ^ 2 = -(N : ZMod p)

def lowerPrimeProduct (q : ℕ) : ℕ :=
  ((Finset.range q).filter Nat.Prime).prod id
```

For odd prime `p`, the first predicate is exactly that `-N` has Legendre symbol `1`: it requires a nonzero square root, not merely an arbitrary square. It is also meaningful at `p = 2`; the formal claim separates the initial term instead of attributing this extension to Booker's literal Legendre-symbol assertion. `lowerPrimeProduct q` is the product of precisely the natural primes `< q`; divisors of it are precisely the positive squarefree integers supported on those primes.

## Complete source-to-Lean clause map for the five admissions

### C1 — Mullin’s deterministic coverage question

**Source location:** Introduction paragraph beginning “One of the central questions…”, `paper.tex` lines 44–49.

```lean
theorem euclidMullin_covers_every_prime :
    ∀ q : ℕ, Nat.Prime q → ∃ n : ℕ, euclidMullin n = q := by
  sorry
```

Clause map:

- source prime `q` → `q : ℕ` with hypothesis `Nat.Prime q`;
- “every prime” → outer `∀ q` followed by the primality hypothesis;
- “Euclid–Mullin sequence” → the fixed recursive `euclidMullin`, not a sequence variable;
- “contains” → `∃ n : ℕ, euclidMullin n = q`;
- source 1-based term number → Lean zero-based witness `n`.

No seed or recurrence is supplied as a hypothesis because both are fixed by the genuine recursive definition.

### C2 — existence of an ordinary Euclid path covering every prime

**Source location:** same Introduction paragraph, lines 47–49: “whether there is any Euclid sequence containing every prime number”. The preceding definition permits a finite seed.

```lean
theorem exists_ordinaryEuclid_path_covering_every_prime :
    ∃ (P : Finset ℕ) (a : ℕ → ℕ),
      ordinaryEuclidFrom P a ∧ coversSeedAndPath P a := by
  sorry
```

Clause map and quantifier order:

- “there is any” → existential `∃ P a` over one seed and one complete infinite future path;
- finite seed of primes → `P : Finset ℕ` plus `(∀ p ∈ P, Nat.Prime p)` inside `ordinaryEuclidFrom`;
- subsequent sequence → `a : ℕ → ℕ`;
- source construction’s distinct new primes → `Function.Injective a` and `∀ n, a n ∉ P`;
- prime choice at stage `n` → `Nat.Prime (a n)`;
- divisor condition → `a n ∣ 1 + P.prod id * (Finset.range n).prod a`;
- “containing every prime” → after choosing `P,a`, `∀ q, Nat.Prime q → q ∈ P ∨ ∃ n, a n = q`.

The source sentence is ambiguous between an empty seed and an existential seed because “Euclid sequence” was defined with a finite seed. This declaration preserves the literal existential-seed expansion. It does **not** strengthen the claim to every seed, and it does not confuse the ordinary `1 + product` construction with Booker's proved generalized construction.

### C3 — Chua’s deterministic coverage question

**Source location:** Introduction paragraph beginning “One particular generalized Euclid sequence…”, lines 78–83.

```lean
theorem chua_covers_every_prime :
    ∀ q : ℕ, Nat.Prime q → ∃ n : ℕ, chua n = q := by
  sorry
```

Clause map:

- source prime `q` → `q : ℕ` with `Nat.Prime q`;
- every prime → `∀ q`;
- “Chua’s sequence itself” → fixed recursive function `chua`;
- contains → `∃ n, chua n = q`.

This is not Booker's proved theorem that some generalized path exists from every finite seed. It asserts coverage for the unique greedy orbit.

### C4 — Alekseyev’s least-prime quadratic-residue constraint

**Source location:** Introduction lines 84–90, especially “Alekseyev has conjectured that `p_{k+1}` is always the smallest prime satisfying this constraint”.

```lean
theorem alekseyev_least_quadratic_residue_prime :
    chua 0 = 2 ∧
      ∀ n : ℕ, 1 ≤ n →
        NegIsNonzeroSquareModPrime (chuaProduct n) (chua n) ∧
          ∀ p : ℕ, NegIsNonzeroSquareModPrime (chuaProduct n) p → chua n ≤ p := by
  sorry
```

Clause map:

- source prefix `p₁⋯pₖ` → `chuaProduct n`, containing exactly Lean indices `< n`;
- source next term `pₖ₊₁` → `chua n`;
- first source term → separate boundary clause `chua 0 = 2`;
- stages at which the ordinary Legendre-symbol reading applies → `∀ n, 1 ≤ n → ...`, excluding only the initial denominator `2`;
- “prime satisfying the constraint” → `NegIsNonzeroSquareModPrime`, which includes `Nat.Prime p` and a nonzero `x : ZMod p` with `x² = -chuaProduct n`;
- actual next prime satisfies it → first conjunct after the stage hypothesis;
- “smallest” → for every natural `p` satisfying the same prime-and-residue predicate, `chua n ≤ p`.

The conjunction gives both membership in the candidate class and minimality, rather than only a lower-bound statement. The formalization does not silently call a Legendre symbol at denominator two.

### C5 — proposed equality `S_q = (ℤ/qℤ)ˣ`

**Source location:** opening of §2, lines 109–123, especially the computational expectation at lines 120–122.

```lean
theorem booker_Sq_covers_all_units :
    ∀ q : ℕ, Nat.Prime q → q ≠ 5 → q ≠ 7 →
      ∀ a : ℕ, 0 < a → a < q →
        ∃ d : ℕ, 0 < d ∧ d ∣ lowerPrimeProduct q ∧ d % q = a := by
  sorry
```

Clause map and exceptions:

- source modulus `q` → `q : ℕ` with `Nat.Prime q`;
- `q ∉ {5,7}` → separate hypotheses `q ≠ 5` and `q ≠ 7`;
- every unit residue modulo prime `q` → canonical natural representative `a` with `0 < a` and `a < q`;
- source positive integer `d` → `d : ℕ` with `0 < d`;
- squarefree `(q-1)`-smooth condition → `d ∣ lowerPrimeProduct q`, where the latter is the squarefree product of all primes `< q`;
- residue-class equality `d + qℤ = a + qℤ` → `d % q = a`, valid because `a < q`;
- equality with the whole unit group → existence of such `d` for every canonical nonzero representative `a`.

The exclusions do not assert that equality fails for `5` or `7`. No cardinality-only weakening is substituted for the source’s proposed set equality.

## Eleven proved support declarations

The artifact runs `#print axioms` on each of the following eleven theorems:

1. `ordinaryProduct_pos` — every ordinary prefix product is positive.
2. `euclidMullin_prime` — every deterministic ordinary term is prime.
3. `ordinaryProduct_succ` — recursive successor equation.
4. `ordinaryProduct_eq_prod_range` — prefix state equals the product of exactly the earlier terms.
5. `euclidMullin_dvd` — selected term divides one plus the preceding product.
6. `euclidMullin_le_prime_dvd` — selected least factor is no larger than any prime divisor.
7. `euclidMullin_zero` — the forced initial term is `2`.
8. `one_lt_factorProduct` — the divisor-product is nontrivial for positive input.
9. `chuaProduct_pos` — every Chua prefix state is positive.
10. `chua_prime` — every Chua term is prime.
11. `chuaProduct_eq_prod_range` — Chua prefix state equals the product of exactly the earlier terms.

The artifact also runs `#print axioms` on all five admitted claims, in the same order as C1–C5.

## Compilation and axiom audit

Exact command:

```text
lake env lean -DautoImplicit=false Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean
```

Final status: **passed with exit status 0**. The only compiler warnings are the five intentional `sorry` declarations. There are no elaboration errors.

Exact compiler and `#print axioms` output:

```text
Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean:77:8: warning: declaration uses `sorry`
Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean:104:8: warning: declaration uses `sorry`
Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean:169:8: warning: declaration uses `sorry`
Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean:186:8: warning: declaration uses `sorry`
Proofs/Sorry/Mining/NumberTheory/EuclidMullin.lean:204:8: warning: declaration uses `sorry`
'EuclidMullinClaims.ordinaryProduct_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.euclidMullin_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.ordinaryProduct_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.ordinaryProduct_eq_prod_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.euclidMullin_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.euclidMullin_le_prime_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.euclidMullin_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.one_lt_factorProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.chuaProduct_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.chua_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.chuaProduct_eq_prod_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidMullinClaims.euclidMullin_covers_every_prime' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'EuclidMullinClaims.exists_ordinaryEuclid_path_covering_every_prime' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'EuclidMullinClaims.chua_covers_every_prime' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'EuclidMullinClaims.alekseyev_least_quadratic_residue_prime' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'EuclidMullinClaims.booker_Sq_covers_all_units' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

Audit conclusion:

- All **eleven** support theorems are transitively free of `sorryAx`.
- All **five** source claims, and only those five audited declarations, report `sorryAx` as intended.
- The remaining reported axioms (`propext`, `Classical.choice`, and `Quot.sound`) are ordinary Mathlib/Lean foundational dependencies, not new axioms introduced by this artifact.
- No `native_decide`, code generation, or other enlarged evaluation trust mechanism is used.
