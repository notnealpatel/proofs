import Init

/-!
# A400000: strict-record budgets and conditional telescoping

## Status, scope, and unchanged objective

This is a RESEARCH DOCUMENTATION module. All mathematics below is a prose
argument, not a Lean proof. Importing or compiling this file checks its Lean
syntax, NOT the mathematical assertions in the comment. There are no theorem
or obligation declarations here, no admissions, and no new axioms.

The original target is `EventualThreeEpsilon` in `A400000Asymptotic.lean`:
for every real epsilon > 0 there exists N0 such that, for every N >= N0,

  P_N = sum_{0 <= n < N} x_n <= (3 + epsilon) N.

This does not assert convergence of the mean, or that its value is 3.
Here x_n is the production canonical `term n` (OEIS label n+1), x_0 = 0.
Visibility is weak: equality counts, and ALL original intermediate indices
are retained. The next value is the least nonnegative fixed point of the
full-history visibility count. Production `nextHeight` equivalently uses
the first crossing F(h) <= h. The prescribed seed below is not required to
satisfy the empty-history rule.

Source vocabulary: `A400000GreedyVisibility.lean`,
`A400000ResearchInterface.lean`, `A400000SeededBudget.lean`, and
`A400000HullBank.lean`. They are references, not imported assumptions.
The minimal import is intentional: no mathematical certification is claimed.

Evidence status: the exact decomposition and exact-contraction implication
received an independent symbolic audit. The parent independently checked the
weaker o(H) implication in section 4, including its unfinished boundary and
packing constants. Neither audit proves the unpaid hypotheses. The finite
observations in section 5 are separate from these general prose arguments.
No new investigation, trajectory generation, or numerical tuning accompanies
this retention. The canonical computation ceiling remains 4045 terms; no
larger or excluded evidence is used.

## 1. Leastness, repeated maxima, and stopped seeded excursions

For a fixed past, write F(h) for the number of visible sources at height h.
It is nondecreasing and bounded by the number of sources. If the least fixed
point is M >= 1, then F(M-1) = F(M) = M. Indeed, F(M-1) <= M-1 would make
iteration of F from 0 nondecreasing and bounded by M-1, yielding a smaller
fixed point. Monotonicity then forces the claimed equality. As the visible
sets are nested, these two equal counts also mean equal visible sets.

A positive maximum M occurs at most twice in any interval whose values are
all <= M. Otherwise, let p < q < t be three occurrences of M. At t, p is
visible at trial M, since every intermediate value is <= M. At trial M-1,
the occurrence at q strictly blocks p. This contradicts the equal visible
sets just established. The first occurrence may be an externally prescribed
seed; only the recurrence at the third occurrence is used.

All positive-time terms are positive, by visibility of the adjacent source.
Splitting an interval at its at most two maxima and inducting on M gives
length <= 3^M - 1 for any positive interval bounded by M: the recurrence is
L(0) = 0 and L(M) <= 2 + 3 L(M-1). In particular the canonical sequence is
unbounded, and its strictly increasing record heights tend to infinity.

For an integer H >= 1, let b_0 = H and let b_t, t >= 1, follow the same
least-choice rule on that seeded history. Define

  tau(H) = min { t >= 1 : b_t >= H },
  I(H)   = sum_{t=1}^{tau(H)-1} b_t,
  A(H)   = 3 tau(H) - I(H),
  Q(H)   = max_{0 <= L < tau(H)} (sum_{t=1}^L b_t - 3L).

The finite-interval bound shows tau(H) <= 3^(H-1). The maximum Q exists and
is nonnegative because L = 0 is included. All sums here EXCLUDE the seed;
Q also EXCLUDES the ceiling endpoint. A and all excesses are signed integers,
not truncated natural subtraction. Ratios and limits below use real casts.

## 2. Exact record-block decomposition

A weak record (r,H) has x_r = H and x_i <= H for every i < r. At a later
trial h < H, the point r screens every earlier source i < r: its visibility
slack would have to be nonnegative, but equals

  (n-r)(x_i-H) + (r-i)(h-H) < 0.

Induction on t therefore identifies every trial below H with the translated
seeded trial while t < tau(H), and gives x_{r+t} = b_t there. At tau(H),
all smaller trials are still excluded; thus the canonical first return to
height AT LEAST H is exactly tau(H). This does NOT identify the canonical
ceiling height with b_tau. Older sources may matter at heights >= H.

At a STRICT record, old sources have x_i < H and are screened even at trial
H. Thus the first ceiling is a tie precisely when b_tau = H; otherwise it
is already the next strict record. After a tie, restarting at that weak
record gives the identical stopped interior and the identical return time.
A second tie would give three occurrences of the maximum H with nothing
higher between them, which is impossible. More precisely, at that second
ceiling the trial-H count is exactly H+1: H sources from the seeded suffix
and the original strict root H. Older lower sources are screened by the
tied root. This destroys the H fixed point but supplies no bound on the
subsequent terminal amplification.

Enumerate the positive canonical strict records as (r_i,H_i), i >= 0, so
r_0 = 1 and H_0 = 1. Consecutive records (r,H), (s,B), with B > H, satisfy

  s-r = m tau(H),       m in {1,2}.

When m = 2 there is exactly one tied root, at r+tau(H), and two identical
stopped interiors. When m = 1 there is just one such interior. No compressed
terrain or replacement of the original weak-visibility predicate is used.

We will also use record spacing. At elapsed time t < H from a weak record,
trial H-1 screens all old sources and has at most t suffix sources. Hence
F(H-1) <= t <= H-1, and the least first crossing is below H. A weak return
therefore takes at least H steps. In particular,

  H_i <= r_{i+1}-r_i,
  sum_{j <= i < k} H_i <= r_k-r_j.

Also x_n <= n, since there are only n available sources and F(n) <= n.
Thus H_k <= r_k. None of these facts asserts H_k = o(r_k).

## 3. Exact mass identity and the unfinished boundary

For the strict block (r_i,r_{i+1}], put

  E_i = sum_{r_i < n <= r_{i+1}} (x_n-3).

With H = H_i, B = H_{i+1}, m = m_i, and A = A(H), direct counting gives

  E_i = B + (m-1)H - mA.                         (identity)

Indeed, the block has m copies of the stopped interior, m-1 ties of height
H, and its final strict terminal B.

For 0 <= L < tau, put p(L) = sum_{t=1}^L b_t - 3L. Its maximum is Q(H).
An unfinished block, measured AFTER its root and BEFORE its next strict
root, has excess p(L) when m = 1. When m = 2 its excess is either p(L) or
H-A+p(L); L = 0 in the second expression includes the tied root itself.
Consequently its maximum is exactly

  Q(H)                           if m = 1,
  Q(H) + max(0,H-A(H))            if m = 2.

This is a uniform partial-prefix estimate. The strict terminal B is accounted
for only in a completed block, not included in Q or spent before it occurs.

## 4. Conditional telescoping, including sublinear defects

Define, along the ACTUAL canonical strict-record succession,

  D_i = E_i + H_{i+1} - H_i
      = 2H_{i+1} + (m_i-2)H_i - m_i A(H_i),
  d_i = max(D_i,0),
  q_i = max(Q(H_i)-H_i,0).

The following two hypotheses are OPEN, not consequences of the decomposition:

  d_i / H_i --> 0,              q_i / H_i --> 0       as i --> infinity.

Each means: for every eta > 0, eventually the corresponding nonnegative
numerator is <= eta H_i. The first concerns the actual next canonical
strict height; a seed-only terminal estimate is not a substitute.

Conditional conclusion: these two hypotheses imply EventualThreeEpsilon.

Proof. Completed blocks satisfy E_i <= H_i-H_{i+1}+d_i. Furthermore,

  m_i A(H_i) = m_i H_i + 2(H_{i+1}-H_i) - D_i,

so [H_i-A(H_i)]_+ <= d_i/m_i. Section 3 therefore bounds every unfinished
block by H_i+q_i+d_i/m_i, for both possible values of m_i.

Let T(N) = P_N-3N. Fix eta > 0 and choose j so that d_i,q_i <= eta H_i
for every i >= j. For N >= r_j+1, choose the unique k >= j with

  r_k < N <= r_{k+1}.

The prefix includes r_k and excludes r_{k+1}. Decomposing at strict roots,

  T(N) = T(r_j+1) + sum_{j <= i < k} E_i
                     + sum_{r_k < n < N} (x_n-3)
       <= T(r_j+1) + H_j-H_k + sum_{j <= i < k} d_i
                     + H_k+q_k+d_k/m_k
       = C_j + sum_{j <= i < k} d_i + q_k+d_k/m_k,

where C_j = T(r_j+1)+H_j is fixed after j is chosen. Record spacing pays
sum_{j <= i < k} H_i <= N, and H_k <= r_k < N pays the boundary. Since
m_k >= 1, we obtain

  T(N) <= C_j + 3 eta N.

For a given epsilon > 0 choose eta = epsilon/6, then take N large enough
to absorb max(C_j,0) into epsilon N/2. This gives T(N) <= epsilon N.
When N = r_{k+1}+1 one instead uses index k+1; the terminal is not lost or
counted twice. Thus every sufficiently large prefix is covered. No estimate
H_k=o(N), sublinear sum of record heights, or existence of a mean was used.

The stronger exact pair Q(H_i) <= H_i and D_i <= 0 eventually would yield
P_N <= 3N + constant by the same cancellation. It too is unproved. The
weaker o(H) statement above is the retained sufficient obligation, not a
claim that finitely many tests establish eventual exact contraction.

## 5. Small counterexample and bounded evidence status

The universal exact-contraction candidate D_i <= 0 is already FALSE on the
canonical trajectory. The following literal prefix suffices to replay it
from the canonical empty history, with indices 0 through 15:

  [0,1,1,2,1,2,1,3,1,2,1,3,1,2,1,10].

Here r = 7, H = 3, s = 15, B = 10, and the sole tie is at index 11.
The stopped interior is [1,2,1], tau = 4, m = 2, I = 4, A = 8, Q = 0.
The block (7,15] is [1,2,1,3,1,2,1,10], whose sum is 21. Hence

  E = 21 - 3*8 = -3,
  D = E + 10 - 3 = 4 > 0.

This refutes universal exact contraction, not an eventual statement and
not the original asymptotic objective. The parent independently checked
this small example by hand.

The earlier bounded arithmetic audit used only `canonical_prefix_4045` in
`Programs/Combinatorics/A400000EvidenceData.json`: length 4045, sum 11693,
maximum 165. It checked all ten completed strict blocks by slicing and
signed sums; it did NOT independently recertify canonicality of that entire
fixture. The only positive D was the 3-to-10 example above. For later blocks,
(H,B,m,tau,A,Q,E,D) was respectively

  (21,111,2,312,113,0,-94,-4),
  (111,148,1,1475,265,8,-117,-80),
  (148,165,1,1263,202,20,-37,-20).

At the last strict root, index 3983 and height 165, only 61 following terms
were available. Their observed maximal partial surplus was 15. This is NOT
Q(165), a first-ceiling computation, or evidence of its next record.
These finite values establish neither little-o hypothesis.

For the seed-only obstruction, reuse the EXISTING literal
`SeededBudget.h15C4Word` in `A400000SeededBudget.lean`, rather than duplicate
its word or add another generic validator. Its stopped quantities are
H = 15, tau = 39, J = b_tau = 24, A = 28, Q = 0, giving

  2J-H-A = 5 > 0.

Thus even Q = 0 does not imply exact one-excursion terminal contraction for
arbitrary exact seeds. This is NOT a canonical/prehistory embedding, and
one finite seed does not refute an asymptotic seed statement. No historical
larger witness or minimality claim from that file is used here. No fresh
large certification is performed. If executable rechecking is needed, reuse
the all-original-intermediate, all-lower-trial `analyze_word` checker in
`Programs/Combinatorics/A400000Words.py` on this existing 40-entry literal;
this module adds neither duplicate predicates nor a duplicate fixture.

## 6. Credit equivalence and the first unpaid implication

For a strict-record chord define the signed credit

  U(r,s) = 3(s-r)-1-sum_{r<n<=s} x_n-B+H.

Since E = sum_{r<n<=s} x_n-3(s-r), we have exactly

  U = H-B-1-E,                  D = -U-1.

Therefore the first unpaid hypothesis is equivalently

  max(-U(r_i,r_{i+1})-1,0) / H_i --> 0.

This is still a historical negative-credit estimate. Replacing it by the
notation A(H) does not create funding. The second unpaid hypothesis is
max(Q(H_i)-H_i,0)/H_i --> 0; record packing proves neither one.

`CanonicalC4` in `A400000HullBank.lean` asserts nonnegative `hullCredit`
only for CURRENT STRICT-HULL GAPS. Consecutive strict-record endpoints do
not automatically form such a gap: the earlier root can have been popped
when the rising incoming slope removes it. Screening at sub-H trials does
not imply hull survival. Thus even a proof of that current-gap C4 statement
would need a separate domain/transfer argument before it controlled these
record chords. Moreover CanonicalC4 itself remains open.

The useful retained result is the exact one-or-two-excursion decomposition
and the boundary-cancelling conditional implication. The canonical terminal
response estimate and the stopped-prefix estimate remain the first unpaid
steps. No claim here resolves EventualThreeEpsilon, P_N = O(N), or
MaximumSublinear, and no further scan or numerical tuning is proposed.
-/

set_option autoImplicit false
