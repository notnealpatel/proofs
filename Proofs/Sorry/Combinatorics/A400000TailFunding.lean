/-!
# A400000: conditional high-tail absorption and a refuted sparse latency proposal

This is a research note only: no theorem, axiom, or admission is declared here.
The analytic manipulation below is a general prose proof CONDITIONAL on an
explicitly unproved aggregate dense-charge hypothesis. It is not a proof of
that hypothesis, a Lean certification of the manipulation, or a proof of the
original asymptotic target. The retained Python computation is separate.

## Original object and objective

All indices are zero based. The canonical root is x_0 = 0. At endpoint n,
F_n(h) counts sources i < n satisfying, for EVERY original intermediate
index i < k < n,

  (n-i) x_k <= (n-k) x_i + (k-i) h.

Weak equality counts as visibility. The canonical x_n is the least nonnegative
integer fixed point: F_n(x_n) = x_n and F_n(h) > h for every 0 <= h < x_n.
Selected equality alone is not full historical leastness. Put
P_N = sum_{i<N} x_i. The original goal is eventual P_N <= (3+epsilon)N
for every epsilon > 0, equivalently limsup P_N/N <= 3. Neither equality with
3 nor convergence is required.

## Conditional dense transport: finite argument with endpoint boundary

Fix a finite prefix of nonnegative integer heights. Define

  H_B = sum_{i<N, x_i >= B} x_i,   M = max_{i<N} x_i,
  m_T = number of indices i<N with x_i >= T.

Take M = 0 for the empty prefix. In the increasing subsequence of T-high
indices, let Q_T count consecutive gaps d with 4d <= T and let S_T count
consecutive gaps with 4d > T. When m_T > 0 the exact identity is

  m_T = 1 + Q_T + S_T.

The following is an UNPROVED DENSE-CHARGE HYPOTHESIS in this note, reported in
prior frontier work, NOT a theorem imported or established here:

  For every integer T >= 32,
  Q_T <= a_T H_{E_T},
  a_T = (1 + 3 ceil(log_2 T)) / (T floor(T/8)),
  E_T = 2 * 3^(floor(T/8)).                                 (DC)

This aggregate statement is stronger than the established close-pair contract
3^(floor(B/2)-(n-i)) <= n for B-high i<n with 4(n-i)<=B. One must NOT silently
identify the latter theorem with (DC), or regard successful elaboration of this
comment-only module as verification of (DC).

Here is the finite implication from (DC). If M < B, then H_B = 0. Otherwise
let T_k = 2^k B and K = floor(log_2(M/B)); then m_{T_{K+1}} = 0. Put
u_k = min(2T_k-1,M), w_0 = u_0, w_k = u_k-u_{k-1} for k >= 1. Integer bins
[T_k,2T_k) give

  H_B <= sum_{k=0}^K u_k (m_{T_k}-m_{T_{k+1}})
       = sum_{k=0}^K w_k m_{T_k}.

The weights satisfy sum w_k = M, w_0 <= 2B, and w_k <= T_k for k >= 1.
Thus the first high endpoint at each scale has TOTAL charge M, not zero:

  H_B <= M + sum_k w_k S_{T_k} + sum_k w_k Q_{T_k}.          (1)

For B >= 32, E_{T_k} >= T_k >= B, so H_{E_{T_k}} <= H_B. Consequently (DC)
and (1) give

  H_B <= M + sum_k w_k S_{T_k} + delta_B H_B,
  delta_B = sum_{k=0}^K w_k a_{T_k}.

In particular the dense transport feeds back into the SAME high tail, not the
whole P_N. For dyadic B = 2^b >= 32 the denominators satisfy floor(T_k/8) =
T_k/8 exactly and ceil(log_2 T_k) = b+k. Extending the positive upper bounds
to infinite geometric sums gives

  delta_B <= 16(1+3b)/B + 8(7+3b)/B = 72(b+1)/B.

Write D_B = 72(b+1)/B; D_B < 1 for dyadic B >= 1024. Since w_k <= 2T_k,
we have the conditional finite conclusion

  (1-D_B) H_B <= M + 2 W_B,
  W_B = sum_{k>=0} T_k S_{T_k}.                             (2)

Only finitely many levels are nonempty. No assumption P_N = O(N) or M=o(N)
was used for absorption. A cruder bin argument gives 4M in place of M, but
Abel summation above shows the boundary charge can be exactly M.

Naming W_B is NOT a new funding theorem. It is comparable to high mass up to
the first endpoints and dense terms; an unexplained small W_B estimate is
still the original missing sparse funding, not evidence for its own premise.
If one actually proved W_B <= C N/B^alpha + C M with fixed C and alpha > 0,
then (2) would imply

  (1-D_B) H_B <= (1+2C)M + 2C N/B^alpha.

The canonical elementary bound M <= N would already yield P_N = O(N) by
fixing one sufficiently large B. Such a sparse budget is NOT proved here.
Uniform integrability, lim_{B->infty} limsup_N H_B/N = 0, would still need
M_N=o(N) or a genuinely sublinear endpoint charge. Indeed H_B >= M whenever
M >= B, so this remaining obstruction is not just an overestimate. Even with
uniform integrability a separate low-height mean accounting is needed for
coefficient 3; the bound for the low part here is only B N.

For logic only, NOT as a canonical counterexample, the noncanonical sequence
x_{2^j}=2^j and x_i=0 otherwise satisfies x_i<=i, P_N=O(N), Q_T=0, and a
budget W_B<=4M, but M/N tends to 1 along N=2^J+1. Its high tails are not
uniformly integrable. In fact its limsup P_N/N is 2, so uniform integrability
is stronger than the original coefficient-three objective; it must not
silently replace that objective.

## A genuine stronger candidate and its bounded refutation

The tested candidate QS16 was the universal statement:

  For every integer B >= 2 and consecutive canonical B-high indices i<j,
  if 4(j-i)>B, then 16(j-i)>=(B-1)^2.

This would be a genuine quadratic sparse latency improvement, not harmonic
spacing or a relabelled deficit. Its relevance is explicit: disjoint sparse
gaps at threshold T would give S_T (T-1)^2 <= 16N. Summing dyadic scales would
yield W_B <= 32 N B/(B-1)^2. With (DC) this would make the nonboundary part
in (2) summable in height. This is a conditional implication, not evidence
for QS16.

QS16 is FALSE on the existing canonical fixture:

  B = 148, i = 2720, j = 3983,
  x_i = 148, x_j = 165, d = 1263,
  4d > B, 16d = 20208 < 21609 = (B-1)^2.

All intervening heights are below 148. The witness is canonical, not an
arbitrary seeded word or a terrain satisfying selected equality alone.

The reusable exact checker is

  python3 Programs/Combinatorics/A400000SparseLatency.py

It reads the existing A400000EvidenceData.json next to the script. Its fixed
scope is the first 3984 terms of canonical_prefix_4045. It generates no new
sequence, performs no threshold screen, and does no constant tuning. It first
smoke-tests root/empty/weak-tie/blocker cases and rejects selected-but-nonleast
[0,1,2]; the primitive rational-slope fan also agrees with literal all-
intermediate geometry on five tiny terrains.

The historical checker verifies every trial h=0,...,x_n at every n=0,...,3983:
15479 trials and 31379056 exact integer source comparisons. It checks selected
equality and exclusion of every smaller trial, with root zero. Independently,
at endpoints 2720 and 3983 it computes each source threshold

  theta_i = max(0, max_{i<k<n}
    ceil(((n-i)x_k-(n-k)x_i)/(k-i))).

Then visibility is exactly h >= theta_i. This second representation evaluates
3697840 and 7930153 original intermediate inequalities, respectively, and
compares FULL source sets with the slope scanner at all 149+166 endpoint
trials. No floating-point arithmetic or geometric deletion is used. The
fixture SHA256 is
972742c1071e93595d5cb8fca6708a26d37c16ba4493f2c88ec43aaec52d983c.
These are finite Python integer checks, NOT Lean/kernel certificates. Compiling
this note checks only its comment syntax; it cannot certify the fixture or
any asymptotic claim.

The literal QS16 estimate is retired. A finite failure does NOT refute a
quadratic estimate with an unspecified other constant, a statement restricted
to sufficiently large B, or the original limsup objective. No larger screen
or rescued constant is warranted without a mathematical history mechanism.
The first unpaid work remains sparse historical unit funding and the
unfinished endpoint charge, followed by separate coefficient-three low-height
accounting. Weighted reciprocal-slope budgets cannot be converted into
unit resources without a separate overlap or capacity argument.
-/
