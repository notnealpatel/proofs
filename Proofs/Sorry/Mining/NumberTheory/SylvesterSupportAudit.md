# M17 Sylvester all-factor support audit

## Primary-source map and index correspondence

This support lane implements only M17 from the already selected primary source,
Booker, *On Mullin's second sequence of primes*, arXiv:1107.3318v2, TeX lines
145--163 (SHA256 recorded in `MullinSecondSourceAudit.md`).  The decisive source
text says:

- `S₀ = ∅` (lines 147--148);
- `S_(n+1) = S_n ∪ {p : p prime and p ∣ (1 + ∏_{s∈S_n}s)}`
  (lines 149--153);
- despite an introductory display indexed from one, the explicit Sylvester
  recurrence is `s₀ = 2`, `s_(n+1) = 1 + s_n(s_n-1)` (lines 154--157);
- conditional on the Sylvester numbers being squarefree,
  `∏_{p∈S_n}p = ∏_{i=0}^{n-1}s_i` (lines 158--162);
- every prime constructed this way therefore divides some Sylvester number
  (line 163).

| Source object/clause | Lean object/theorem | Exact correspondence |
|---|---|---|
| `s_n`, explicit `s₀=2` recurrence | reused `MullinSecondClaims.sylvester n` | Lean index `n` is source index `n`; no shift |
| displayed prefix formula for `s_n` | reused proved `sylvester_eq_one_add_prod` | range `n` is exactly `i=0,…,n-1`, including empty product at `n=0` |
| `S₀=∅`, all-factor update | `sylvesterPrimeSet` | Lean `sylvesterPrimeSet n` is source `S_n`; successor unions `Nat.primeFactors (product+1)` |
| every member of `S_n` prime | `prime_of_mem_sylvesterPrimeSet` | unconditional invariant of the actual recurrence |
| no repeated old factors in next insertion | `sylvesterPrimeSet_disjoint_next` | follows from coprimality of `P` and `P+1`; no squarefreeness conjecture |
| finite conditional product identity | `sylvesterPrimeSet_prod_eq_sylvester_prefix` | assumes exactly `∀ i<n, Squarefree (sylvester i)` |
| literal source-wide conditional | `sylvesterPrimeSet_prod_eq_of_all_squarefree` | takes global squarefreeness as a hypothesis and specializes the finite theorem |
| constructed-prime support consequence | `mem_sylvesterPrimeSet_imp_dvd_sylvester` | under the same relevant prefix hypothesis, membership gives `∃ i<n, p ∣ sylvester i` |

`Nat.primeFactors` is the genuine finite set of all prime factors.  The object is
not an arbitrary sequence satisfying the desired identity, and it does not select
one factor.  In particular the executed stage-five check contains both factors
13 and 139 of `s₄=1807`.

## Conditional types and proof boundary

The strongest finite theorem elaborates as:

```lean
MullinSecondClaims.sylvesterPrimeSet_prod_eq_sylvester_prefix (n : ℕ)
  (hsquarefree : ∀ i < n, Squarefree (sylvester i)) :
  (sylvesterPrimeSet n).prod id = (Finset.range n).prod sylvester
```

The direct source-shaped specialization elaborates as:

```lean
MullinSecondClaims.sylvesterPrimeSet_prod_eq_of_all_squarefree
  (hsquarefree : ∀ i : ℕ, Squarefree (sylvester i)) (n : ℕ) :
  (sylvesterPrimeSet n).prod id = (Finset.range n).prod sylvester
```

The hypothesis is a binder, not a use of the admitted theorem
`all_sylvester_numbers_squarefree`.  The proof uses only the proved imported
`sylvester_eq_one_add_prod`, primality of members, consecutive-number
coprimality, disjoint-union products, and
`Nat.prod_primeFactors_of_squarefree`.  The local hypothesis is load-bearing
only when replacing the product of the new distinct prime-factor set by the
new Sylvester term.  The source consequence is also completed:

```lean
(n p : ℕ) → (∀ i<n, Squarefree (sylvester i)) →
  p ∈ sylvesterPrimeSet n → ∃ i<n, p ∣ sylvester i
```

There are **six new support theorems**, all with proof bodies and no admissions.
The `#print axioms` records in `SylvesterSupportCompile.log` show each depends at
most on `propext`, `Classical.choice`, and `Quot.sound`; none contains `sorryAx`.
No `native_decide`, new axiom, global squarefreeness admission, or enlarged trust
mechanism is used.

## Compiler, probes, and finite convention check

Lean version and API-tool evidence are retained completely in
`SylvesterSupportTools.log`.  `leandoc` was available at
`/home/exedev/go/bin/leandoc`; exact queries verified
`Nat.prod_primeFactors_of_squarefree` and
`Nat.Coprime.disjoint_primeFactors`.  Their names and complete signatures were
then independently checked in the intended Lean environment by
`SylvesterSupportProbe.lean`.  Sage/sagedoc availability was established because
the diagnostic was run: Sage 10.9 via `/opt/sage-10.9/bin/python`, arithmetic
proof flag true, and `SAGEDOC_PYTHON` explicitly set for an exact `factor` hit.
No substantive Sage experiment or universal evidence is claimed; the exact
finite convention test was instead executed by Lean.

After building the three imported local modules into `/tmp/sylvester-support-lib`,
the final checks were:

```sh
lake env bash -c 'LEAN_PATH=/tmp/sylvester-support-lib:$LEAN_PATH lean \
  -DautoImplicit=false -o \
  /tmp/sylvester-support-lib/Sorry/Mining/NumberTheory/SylvesterSupport.olean \
  Proofs/Sorry/Mining/NumberTheory/SylvesterSupport.lean' \
  > Proofs/Sorry/Mining/NumberTheory/SylvesterSupportCompile.log 2>&1

lake env bash -c 'LEAN_PATH=/tmp/sylvester-support-lib:$LEAN_PATH lean \
  -DautoImplicit=false \
  Proofs/Sorry/Mining/NumberTheory/SylvesterSupportProbe.lean' \
  > Proofs/Sorry/Mining/NumberTheory/SylvesterSupportProbe.log 2>&1
```

Both final commands exited 0 under Lean 4.33.0-rc1.  The complete logs are
retained.  The probe printed every decisive API and theorem signature and
executed stages `n=0,…,5`.  The two products were respectively
`1,2,6,42,1806,3263442` on both sides.  Candidate-membership flags show `S₀`
empty, `S₁` containing 2, and `S₅` containing both 13 and 139.  This bounded
execution validates indexing and branching conventions only; the universal
result is supplied by the kernel-checked conditional proof.

Development diagnostics: compiling the support file before creating local
`.olean` dependencies failed with unknown module prefix `Sorry`; the audited
three-step dependency build resolved the environment rather than treating the
failure as API absence.  Two subsequent proof attempts exposed (and repaired)
an over-broad reverse rewrite in the disjointness lemma and a missing use of the
induction equality.  A first finite probe used noncomputable `Finset.toList` and
was replaced with computable candidate-membership flags.  Only the successful
final outputs are the evidence claimed above.
