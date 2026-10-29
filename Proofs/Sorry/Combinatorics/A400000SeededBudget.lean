import Sorry.Combinatorics.A400000ResearchInterface

/-!
# Seeded least-choice budget: retained research, not proved assertions

Zero-based seed convention: b(0)=H; L counts positions 1,...,L and excludes
H from the sum. Canonical `term n = a (n+1)`; OEIS labels used in the reset
comments are explicitly one based. All geometry uses production weak `Visible`.
Every `...Obligation`, `...Candidate`, and `...Refuted` below is a proposition
DEFINITION, not a theorem, axiom, or proof. No result in this file closes the
seeded budget or original asymptotic conjecture.

Coverage/provenance ledger (session 01a175cf-eeff-7de7-92c0-2b67c70a3fe2):
* original budget: OPEN; PLAN 6.3; audited ATGcqKf seq101 section6;
* maximal strict-record replay: reviewed prose, BXkSDTA item1, EzsCWSU 31/37;
* dangerous-trial minimum seed: UNREVIEWED prose candidate, main424/L425,
  comparison uhsSFQM candidate2, GAedfKm item2;
* binary intervals: prose + symbolic finite checks, KYvTApG 15/51/55;
* bounded-seed noncrossing: prose ceiling + finite exact certificates H1..15;
* exchanges/cuts/descending peaks: reviewed prose, GAedfKm items5,6,8;
* certificate crossing/weighted ladders/layers: prose, items7,9; no global
  unweighted conversion. Corrected repeat capacity is FALSE, not unpaid;
* root-return spectra/reset/queue: reviewed prose + complete H2 finite check,
  sugcWFI 29/30,50/51,52/53; bfInaty49/50; zVkOnfs42/43;
* H15 C4 and relaxed-class failures: certified finite counterexamples only.
Historical checker coverage is stated separately from present Lean elaboration.

Audit inputs: /tmp/a400000_audit_lane_handoffs_01a175cf.txt (early item1,
 middle items1--10, late item5), /tmp/yah/proofs/A400000_PLAN.md, and ATGcqKf
seq101. Exact artifact locators supplement, not replace, the mathematics here.
-/

set_option autoImplicit false

namespace Candidates.A400000Research
open Candidates.A400000GreedyVisibility

/-- Original open finite seeded conjecture. L=0 has empty sum. -/
def SeededGlobalBudget : Prop := ∀ H L : ℕ, seededSum H L ≤ 3 * L + H

namespace SeededBudget

/-- Production count on an arbitrary prefix. -/
noncomputable def trial (x : ℕ → ℕ) (t h : ℕ) : ℕ :=
  count ((List.range t).map x) h

/-- Positive-time sum; all signed arithmetic casts BEFORE subtraction. -/
noncomputable def mass (x : ℕ → ℕ) (L : ℕ) : ℤ :=
  ∑ t ∈ Finset.Icc 1 L, (x t : ℤ)

noncomputable def excess (x : ℕ → ℕ) (L : ℕ) : ℤ :=
  mass x L - 3 * (L : ℤ) - (x 0 : ℤ)

/-- Finite underchoice includes positivity explicitly: vacuous zero choices
must not be confused with the positive underchoice words in the evidence. -/
def UnderThrough (x : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ L → 0 < x t ∧ ∀ h < x t, h < trial x t h

def ExactThrough (x : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ L → x t = nextHeight ((List.range t).map x)

def PlateauThrough (x : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ L → 0 < x t ∧
    trial x t (x t - 1) = x t ∧ trial x t (x t) = x t

/-- Signed last-lower defect. Natural predecessor is safe only because the
retained witness hypotheses explicitly impose positive chosen heights. -/
noncomputable def lowerDefect (x : ℕ → ℕ) (L : ℕ) : ℤ :=
  ∑ t ∈ Finset.Icc 1 L, ((trial x t (x t - 1) : ℤ) - (x t : ℤ))

noncomputable def selectedDefect (x : ℕ → ℕ) (L : ℕ) : ℤ :=
  ∑ t ∈ Finset.Icc 1 L, ((trial x t (x t) : ℤ) - (x t : ℤ))

/-- A finite literal word is used only through its recorded last index. -/
def wordTerrain (w : List ℕ) : ℕ → ℕ := fun t => w.getD t 0

/-! ## Sharp maximal strict-record reset (reviewed prose, not the minimum seed)
Use one-based production `a`: a positive strict record at label r has H=a r.
For L>=3, replay through L iff H>=1+max_{2<=t<L}(t+1)a_t.
Proof: prior sources below the record are screened at ALL replay trials.
At every smaller positive trial the anchor is visible and internal visibility
is translated canonical visibility. For necessity choose a weighted-prefix
maximizer t; it forces canonical F_{t+1}(0)=1. If its anchor bound fails,
trial1 is already fixed. This is stronger than sufficient `highRoot_replay`.
First failure uses ell=min{t>=2:(t+1)a_t>=H}; replay through ell, then1.
No minimum is silently assumed to exist: the first-failure obligation below
specifies an actual first crossing ell.

Small decisive data: record (r,H)=(16,10), ell=4. At label21 trial1 sees
{20}, trial2 sees {16,20}; trial0 also sees only {20} by monotonicity
and adjacency. Both heights1,2 are fixed, only1 is least. Record (48,11)
has ell=6; the obstruction is NONRECORD a_6=2, requiring anchor15.
Source: EzsCWSU31,37; UoYQXrL104/main117; city_sharp_reset_eeff.py.
-/
def PositiveStrictRecord (r : ℕ) : Prop :=
  1 < r ∧ 0 < a r ∧ ∀ j, 1 ≤ j → j < r → a j < a r

def strictRecord_replay_iff_Obligation : Prop :=
  ∀ r L, PositiveStrictRecord r → 3 ≤ L →
    ((∀ i, 1 ≤ i → i ≤ L → a (r + i) = a i + 1) ↔
      ∀ t, 2 ≤ t → t < L → 1 + (t + 1) * a t ≤ a r)

def first_replay_failure_eq_one_Obligation : Prop :=
  ∀ r ell, PositiveStrictRecord r → 2 ≤ ell →
    a r ≤ (ell + 1) * a ell →
    (∀ t, 2 ≤ t → t < ell → (t + 1) * a t < a r) →
    (∀ i, 1 ≤ i → i ≤ ell → a (r + i) = a i + 1) ∧
      a (r + ell + 1) = 1

/-! ## Dangerous-trial minimum seed: UNREVIEWED candidate, not sharp record reset
Write c_n=term n (zero based). d_n=min{x>=0:v_n(x)=x+1}; the plateau
argument predicts d_n<=c_n-1. For L>=2,
 T_n(x)=1+max_{0<=j<n} ((n+1)c_j-(j+1)x)/(n-j),
 M_L=max(0,ceil max_{1<=n<L} T_n(d_n)).
At shifted trial x+1 nonseed count is v_n(x). A premature fixed point can
occur only if v_n(x)=x+1 and the seed is invisible. Root visibility is
monotone in x; visibility at FIRST dangerous trial excludes all premature
fixed points and supplies the intended extra source. This is the historical
anonymous argument, reconstructed by GAedfKm, NOT independently reviewed.
For the minimal replay seed, a budget violation is equivalent to
sum_{n=1}^{L-1} c_n > 2L+M_L. No numerical violation or impossibility proof
was supplied. Empty maxima below are clipped at0; L>=2 avoids ambiguity.
-/
noncomputable def dangerousTrial (n : ℕ) : ℕ :=
  sInf {h : ℕ | trial term n h = h + 1}

noncomputable def dangerousSeedBound (L : ℕ) : ℕ :=
  (((Finset.Ico 1 L).toList.map fun n =>
    (((Finset.range n).toList.map fun j =>
      1 + (((n : ℚ) + 1) * (term j : ℚ) -
        ((j : ℚ) + 1) * (dangerousTrial n : ℚ)) /
          ((n : ℚ) - (j : ℚ))).foldl max 0)).foldl max 0).ceil.toNat

def minimumSeedReplay_UnreviewedCandidate : Prop :=
  ∀ H L, 2 ≤ L →
    ((∀ t, 1 ≤ t → t ≤ L → seededTerm H t = term (t - 1) + 1) ↔
      dangerousSeedBound L ≤ H)

/-! ## Binary seed recursion and exhaustive symbolic contract
For fixed positive prefix at t>=2 exclude source0 from G. Let
r=min{h:G(h)<=h}, s=min{h:G(h)<h}. Then G(r)=r, G(s)=s-1, r<s.
Root is visible at r iff H>=T, where
T=ceil max_{1<=k<t}(t*x_k-k*r)/(t-k). The next height is r below T,
s at/above T. Lower trials below r are excluded by G alone, and r<=h<s
by G(h)+1>h when root active. t1 is ALWAYS1 for every H>=0.

State = positive word, exact rational source-slope records, feasible seed
integer interval [P,Q] (Q may be infinity), cumulative sum. Split by T-1,T;
clip to parent interval, discard empty children. At an upper branch fresh
seed credit is max(0,T-P), NOT T or an unclipped T-P. Threshold T<=P can
create an avalanche with NO fresh seed budget. Terminal strict chord [0,t]
additionally requires H>=max(0,1+max floor((t*x_k-k*x_t)/(t-k))).
Stopping certificate: all nonempty children through requested horizon and
all endpoint objective checks; coverage must prove the union of intervals
is ALL nonnegative seeds without overlap or missing branch. Fixed-point
jumps require proof of exclusion on every skipped integer trial.

Historical seed_global_symbolic_512.json: all H through512, 142947 reported
branch-prefix states,565 final intervals. Direct validation cap24:469 cases.
Separate allbranch64 JSON:2318 states,3577 endpoint cases, validation cap64.
Parent exact_seed_parent_audit: through24,334 nodes,26 terminal intervals,
1183 selected edges; checks BOTH finite interval endpoints and lower endpoint
of infinite interval against literal all-source/all-intermediate lower trials.
These different validation scopes MUST NOT be conflated. None proves all L.
-/
noncomputable def nonrootTrial (x : ℕ → ℕ) (t h : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico 1 t).filter fun j => Visible ((List.range t).map x) h j).card

noncomputable def rootBound (x : ℕ → ℕ) (t h : ℕ) : ℤ :=
  (((Finset.Ico 1 t).toList.map fun k =>
    ((t : ℚ) * (x k : ℚ) - (k : ℚ) * (h : ℚ)) /
      ((t : ℚ) - (k : ℚ))).foldl max 0).ceil

def binarySeedRecursion_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) t r s, 2 ≤ t →
    (∀ k, 1 ≤ k → k < t → 0 < x k) →
    nonrootTrial x t r = r →
    (∀ h, h < r → h < nonrootTrial x t h) →
    nonrootTrial x t s + 1 = s → r < s →
    (∀ h, r ≤ h → h < s → h < nonrootTrial x t h + 1) →
    nextHeight ((List.range t).map x) =
      if (x 0 : ℤ) < rootBound x t r then r else s

/-- Finite horizon property is explicitly not an all-length theorem. -/
def SeedPartitionBudgetThrough (N : ℕ) : Prop :=
  ∀ H L, L ≤ N → seededSum H L ≤ 3 * L + H

/-! ## Full-word ceiling and all-length small-seed NONCROSSING C4
In ANY contiguous positive-time segment of an exact word, maximum occurs
at most twice: first maximum sees third horizontally through middle maximum,
contradicting strict selected clearance. Splitting at at most two maxima
gives length<=3^M-1 for words in {1,...,M}. Thus first b_t>=H occurs by
3^(H-1), H>=1. If strict terminal hull is [0,L] with b_L<=H then every
interior is <H; after the first height reaching H no such chord is possible.
A direct-predicate certificate through FIRST ceiling for each H=1..15
therefore gives ALL-LENGTH noncrossing C4, NOT all seeded C4. Ceiling times:
H=1..15: [1,2,4,5,10,13,13,13,13,16,32,21,46,46,39].
Artifact c4_noncross_smallH_certificate_01a175cf.{py,json}, JSON list15;
KYvTApG36,38--44. No new finite execution is claimed in this Lean file.
-/
def StrictTerminalChord (x : ℕ → ℕ) (L : ℕ) : Prop :=
  0 < L ∧ ∀ k, 0 < k → k < L →
    (L : ℤ) * (x k : ℤ) <
      ((L : ℤ) - (k : ℤ)) * (x 0 : ℤ) + (k : ℤ) * (x L : ℤ)

noncomputable def gapCredit (x : ℕ → ℕ) (r s : ℕ) : ℤ :=
  3 * ((s : ℤ) - (r : ℤ)) - 1 -
    (∑ t ∈ Finset.Ioc r s, (x t : ℤ)) - (x s : ℤ) + (x r : ℤ)

def fullWordMaximumTwice_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) p q i j k M,
    ExactHistory x → 0 < p → p ≤ i → i < j → j < k → k ≤ q →
    (∀ t, p ≤ t → t ≤ q → x t ≤ M) →
    x i = M → x j = M → x k = M → False

def boundedPositiveWordLength_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) p q M, ExactHistory x → 0 < p → p ≤ q →
    (∀ t, p ≤ t → t ≤ q → 0 < x t ∧ x t ≤ M) →
    q - p + 1 ≤ 3 ^ M - 1

def smallSeedNoncrossingC4_Obligation : Prop :=
  ∀ H L, 1 ≤ H → H ≤ 15 →
    StrictTerminalChord (seededTerm H) L → seededTerm H L ≤ H →
    0 ≤ gapCredit (seededTerm H) 0 L

/-! ## Autonomous exchanges (reviewed prose, UNDERCHOICE only)
Local sources survive adding arbitrary earlier prehistory: blockers before
source cannot affect its edge. Therefore autonomous underchoice suffixes
embed, but selected equality need not survive. A global affine support
through junction s supplies autonomy: for every LOWER trial h<b_t the
junction screens every j<s. No support condition on TRANSFORMED prefix is
needed. For 1<=a<s<=L, replace b_a,...,b_s by b_s, retaining later suffix,
provided b_s<=R_a of original prefix. New length L-(s-a), same root.
E(new)-E(old)=3(s-a)-sum_{a<=t<s}b_t. Minimal-length underchoice badwords
must have mass>3(s-a) on every eligible cut. This necessary condition does
NOT prove budget: relaxed budget itself is false (L109 below).

Replace [a,s] by ANY autonomous underchoice block with same seed b_a,
length s-a and terminal b_s, when original suffix at s autonomous; prefix
and future constraints are protected by local-source arguments. At a
fixed-(H,L) sum maximizer every autonomous junction is saturated b_s=R_s:
raising earliest suffix source helps its edges, changes no later-source
edge. Does not imply all coordinates saturated/canonicalization.
For descending consecutive global hull side width d, endpoints A>=B,
removed mass <= ((d+1)A+(d-1)B-d+gcd(d,abs(A-B)))/2 (integer chord sum).
Provenance lrrwAPR25,50,57; ZbpXFtm54; DnuGGqA178,185,202;
global_exchange_handoff/checkpoint_01a175cf.txt.
-/
def AutonomousUnder (x : ℕ → ℕ) (s L : ℕ) : Prop :=
  UnderThrough (fun t => x (s + t)) (L - s)

def cutSplice (x : ℕ → ℕ) (a s : ℕ) : ℕ → ℕ :=
  fun t => if t < a then x t else x (s + (t - a))

def autonomousCut_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) L a s, UnderThrough x L → 1 ≤ a → a < s → s ≤ L →
    AutonomousUnder x s L → x s ≤ nextHeight ((List.range a).map x) →
    UnderThrough (cutSplice x a s) (L - (s - a)) ∧
      excess (cutSplice x a s) (L - (s - a)) - excess x L =
        3 * ((s : ℤ) - (a : ℤ)) -
          ∑ t ∈ Finset.Ico a s, (x t : ℤ)

def blockReplace (x z : ℕ → ℕ) (a s : ℕ) : ℕ → ℕ :=
  fun t => if t ≤ a then x t else if t ≤ s then z (t - a) else x t

def autonomousBlockReplacement_Obligation : Prop :=
  ∀ (x z : ℕ → ℕ) L a s, UnderThrough x L → a < s → s ≤ L →
    AutonomousUnder x s L → z 0 = x a → z (s - a) = x s →
    UnderThrough z (s - a) → UnderThrough (blockReplace x z a s) L

/-! ## Descending peaks and cut defects: positive lemmas do not repair budget
For n>=1 root0,2n initial ones, concatenate [M,1,2^(M-3)] for
M=2n,2n-2,...,4; finish2. Then L=n^2+2n,S=3n^2+1,#ones=3n-1.
Underchoice proof: initial peak sees all initial ones at every trial>=1.
After peak M each two at offset q in [2,M-2] sees the old peak at trial1,
last relevant chord height 1+(M-1)/q>2. At next peak M-2, trial1 chord
height is EXACTLY2: weak tie essential. Trials 2<=h<M-2 see M-3 twos
plus old peak, hence >=M-2>h. Neighbor excludes trial0. This family has
mean tending3 but is NOT exact seeded/canonical. Successive peak slopes
-2/(M-1) strictly decrease; peaks are global upper-hull vertices. Deleting
one [M,1,2^(M-3)] removes d=M-1 positions,mass3d-2, raising excess by2.

For n5 literal word is [0;1^10,10,1,2^7,8,1,2^5,6,1,2^3,4,1,2,2].
L35,S76,r14 ones,m21 retained nonones. Delete ones and lower retained
values by1 (seed0), giving c=[9,1,1,1,1,1,1,1,7,1,1,1,1,1,5,1,1,1,3,1,1].
Greedy downward repair changes ONLY first9->1: loss P8>2r-m=7>0.
Thus proposed projection compensation fails even r>=m/2,r>=L/3 and
positive budget. Identity E(old)-E(repaired)=P+m-2r+H'-H is valid;
compensation P<=2r-m+H-H' is FALSE. Artifact ones_projection_K10_certificate.

RETAINED-LEFT cut (different from cutSplice): in an exact seeded word, for
a>=1,s consecutive descending global hull vertices,A=b_a>=B=b_s, delete
(a,s] keeping A. Local canonical suffix at s becomes underchoice after
raising its seed B to A. New D equals number of newly selected tail edges;
E(q)-E(b)=3(s-a)-sum_{a<t<=s}b_t. Equal-height case needs strict selected
clearance, not weak support alone. Finite audit: seeds0,1,2,4,8,16 through60,
550 eligible nonnegative-budget cuts,236 nonterminal,15 positive D all1;
selected AND all-lower checks. No universal D compensation follows.
Simpler LOWERED junction compensation already fails at
b=[0,1,1,2,1,2,1,3,1],a7,s8,q=[0,1,1,2,1,2,1,1]:
removed mass3 is zero excess-budget, but D(q)=F_7(1)-1=1.
DnuGGqA221,232,255,259--261,287; canonical_cut_selected_defect_checkpoint.
-/
def descendingPeakWord (n : ℕ) : List ℕ :=
  [0] ++ List.replicate (2 * n) 1 ++
    ((List.range (n - 1)).flatMap fun k =>
      let M := 2 * (n - k)
      [M, 1] ++ List.replicate (M - 3) 2) ++ [2]

def descendingPeaks_Obligation : Prop :=
  ∀ n, 1 ≤ n →
    let w := descendingPeakWord n
    w.length = n ^ 2 + 2 * n + 1 ∧
      mass (wordTerrain w) (n ^ 2 + 2 * n) = 3 * (n : ℤ) ^ 2 + 1 ∧
      UnderThrough (wordTerrain w) (n ^ 2 + 2 * n)

def retainedLeftCut (x : ℕ → ℕ) (a s : ℕ) : ℕ → ℕ :=
  fun t => if t ≤ a then x t else x (s + (t - a))

def retainedLeftCut_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) L a s, ExactThrough x L → 1 ≤ a → a < s → s ≤ L →
    AutonomousUnder x s L → x s ≤ x a →
    UnderThrough (retainedLeftCut x a s) (L - (s - a)) ∧
      excess (retainedLeftCut x a s) (L - (s - a)) - excess x L =
        3 * ((s : ℤ) - (a : ℤ)) -
          ∑ t ∈ Finset.Ioc a s, (x t : ℤ)

/-! ## Sourcewise certificate ladders: weighted capacity ONLY
At time t greedily assign trial h=0,...,b_t-1 to least-index UNUSED source
visible at that trial. Underchoice guarantees availability. Core=min source.
This certificate minimizes source-index sum. E subset V^- subset V;
|E|=S, |V^-\E|=D^-, |V\E|=D. Crossing kernel: i<j<t<u,
i sees actual (t,b_t),j sees trial(u,g) implies i sees(u,g). Consequences
are certificate outer-edge closure and noncrossing CORES, not planar graph.
For one source i assigned at times t_l to levels h_l, let
x_l=(h_l-b_i)/(t_l-i). Then x_{l+1}>=x_l+1/(t_l-i); hence
sum_{l<r}1/(t_l-i) <= (b_{t_r}-1-b_i)/(t_r-i)+b_i/(t_1-i).
The unit comes from integer actual b_{t_l}>=h_l+1 and next visibility.
Unweighted repeat conversion R<=L+H+D^- is REFUTED below, not open.
puQoaZd45,51; DnuGGqA262,276,283; corrected_underchoice_analytic_handoff.
-/
def certificateCrossing_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) i j t u g, i < j → j < t → t < u →
    Visible ((List.range t).map x) (x t) i →
    Visible ((List.range u).map x) g j →
    Visible ((List.range u).map x) g i

def sourcewiseLadder_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) i t u h g, i < t → t < u → h < x t →
    Visible ((List.range t).map x) h i →
    Visible ((List.range u).map x) g i →
    ((h : ℚ) - (x i : ℚ)) / ((t : ℚ) - (i : ℚ)) +
      1 / ((t : ℚ) - (i : ℚ)) ≤
        ((g : ℚ) - (x i : ℚ)) / ((u : ℚ) - (i : ℚ))

/-- Telescoped inverse-distance resource. It deliberately does not count repeats. -/
def sourcewiseWeightedCapacity_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) i n (ts hs : ℕ → ℕ), 0 < n →
    (∀ k, k < n → i < ts k ∧ hs k < x (ts k) ∧
      Visible ((List.range (ts k)).map x) (hs k) i) →
    (∀ k, k + 1 < n → ts k < ts (k + 1)) →
    (∑ k ∈ Finset.range (n - 1), (1 : ℚ) / ((ts k : ℚ) - (i : ℚ))) ≤
      ((x (ts (n - 1)) : ℚ) - 1 - (x i : ℚ)) /
        ((ts (n - 1) : ℚ) - (i : ℚ)) +
      (x i : ℚ) / ((ts 0 : ℚ) - (i : ℚ))

/-! ## Layer observation reduction (reviewed prose; zero-based translation)
For root-zero underchoice terrain fix h>=0 and list EXACTLY the positive
times t_0<...<t_{m-1} through L having b_t>h; beta_i=b_{t_i}-h>0.
At baseline trial h, deleting low terrain preserves HIGH-source visibility
exactly: high-source chord is strictly above h at every intermediate time.
This does NOT make the filtered word autonomous. If E_i is set of earlier
high sources visible at (t_i,h), then for i>=1,d_i=t_i-t_{i-1},
d_i+|E_i|>=h+2: low sources at/before last high are screened, at most d_i-1
low sources remain. Previous high always visible. First high t_0>=h+1.
Thus (h+1)m<=L+Q_h, Q_h=sum_{i>=1}(|E_i|-1).
For nonadjacent high source j<i-1,
beta_{i-1}/beta_j <= d_i/(t_i-t_j)
 <= log((t_i-t_j)/(t_{i-1}-t_j)).
Disjoint integration intervals telescope SOURCEWISE; summing over events
bounds weighted incidences by sum_j log((t_last-t_j)/(t_{j+1}-t_j)).
High sources are strict right-to-left height records; beta_j=1 has no such
event. Unweighted source-j count can be bounded by that log divided by
log(beta_j/(beta_j-1)) for beta_j>=2, but this weakens for large beta_j.
Cross-height deweighting to coefficient3 is unpaid. Historical layer-only
relaxation S100=522 is not canonical. Earlier lane2 optimism about universal
underchoice was superseded by L109. Tail constant2 fails canonical L31,
h8,m2:72>62; even proposed constant3 fails L47,h8,m3:144>141.
A constant3 tail bound would sum to 4L+max b, NOT3L+max b.
Source qIkHmmw27,32,40,64,71,75; lane2_cross_time_handoff_01a175cf.txt.
-/
def LayerTimes (x : ℕ → ℕ) (h L : ℕ) (ts : List ℕ) : Prop :=
  ts.Pairwise (· < ·) ∧ ∀ t, t ∈ ts ↔ 1 ≤ t ∧ t ≤ L ∧ h < x t

noncomputable def layerExtras (x : ℕ → ℕ) (h : ℕ) (ts : List ℕ) : ℕ := by
  classical
  exact (ts.drop 1).foldl (fun acc t => acc +
    ((ts.filter fun j => j < t ∧ Visible ((List.range t).map x) h j).length - 1)) 0

def layerCounting_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) h L ts, x 0 = 0 → UnderThrough x L → LayerTimes x h L ts →
    (h + 1) * ts.length ≤ L + layerExtras x h ts

def layerWeightedRatio_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) h j p t, j < p → p < t → h < x p → h < x j →
    Visible ((List.range t).map x) h j →
    ((x p : ℝ) - (h : ℝ)) / ((x j : ℝ) - (h : ℝ)) ≤
      ((t : ℝ) - (p : ℝ)) / ((t : ℝ) - (j : ℝ)) ∧
    ((t : ℝ) - (p : ℝ)) / ((t : ℝ) - (j : ℝ)) ≤
      Real.log (((t : ℝ) - (j : ℝ)) / ((p : ℝ) - (j : ℝ)))

/-! ## Root-return geometry: exact interior, not endpoint autonomy
Root returns are positive selected times with edge0->t. For consecutive
a<t, alpha=(b_a-H)/a, ell(v)=H+alpha*v. Prefix is below ell, strictly
except0,a; hidden interior b_v<ell(v). At EVERY h<ell(v), anchor a screens
all j<a, so full and local counts agree. Thus interior is exact autonomous
seed-b_a trajectory. At endpoint local next c>=ceil ell(t), actual B>=c+1.
Strict selected clearance improves successive root slope by at least1/t;
therefore sum_{root returns t>=2}1/t<=H. This is WEIGHTED, not a bound on
number/cost of endpoints. Small exact seed5 word [5,1,2,2,3] has endpoint
G(0..4)=[1,1,2,2,3], autonomous choice1; F(0..3)=[1,2,3,3], actual3:
one old source causes surcharge2. uUvvnqP38,58,77,80,83,86.
-/
def ConsecutiveReturns (x : ℕ → ℕ) (a t : ℕ) : Prop :=
  0 < a ∧ a < t ∧ edgeOf x 0 a ∧ edgeOf x 0 t ∧
    ∀ v, a < v → v < t → ¬ edgeOf x 0 v

noncomputable def rootLine (x : ℕ → ℕ) (a v : ℕ) : ℚ :=
  (x 0 : ℚ) + ((x a : ℚ) - (x 0 : ℚ)) / (a : ℚ) * (v : ℚ)

def rootReturnInterior_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) a t, ExactHistory x → ConsecutiveReturns x a t →
    (∀ v, a < v → v < t →
      x v = seededTerm (x a) (v - a) ∧ (x v : ℚ) < rootLine x a v) ∧
    (rootLine x a t).ceil ≤ (seededTerm (x a) (t - a) : ℤ) ∧
      seededTerm (x a) (t - a) + 1 ≤ x t

def rootReturnWeighted_Obligation : Prop := by
  classical
  exact ∀ H L, (∑ t ∈ Finset.Icc 2 L,
    if edgeOf (seededTerm H) 0 t then (1 : ℚ) / (t : ℚ) else 0) ≤ (H : ℚ)

/-! ## Screened weak-record / two-peak renewal (prose, not a global budget)
Use the exact seeded orbit b_0=H, b_t=seededTerm H t. Fix a>0 with
m=b_a=max_{1<=j<=a} b_j<H. At a later observer t>a, every old positive
source 0<j<a is blocked by peak a at EVERY trial h<m: its chord at a lies
strictly below m. Thus subceiling counts depend only on root (0,H), peak
(a,m), and the actual suffix. This does not discard root or suffix history.
Root visibility has the exact rational threshold
  h >= max_{a<=k<t} (t*b_k-(t-k)*H)/k.
The denominators are positive; equality is visible. Let C_t(h) count visible
sources a<=j<t with the root omitted, using that actual suffix. Put
  r=min{h>=0 : C_t(h)<=h}, s=min{h>=0 : C_t(h)<h}.
For these exact counts, C_t(r)=r, C_t(s)=s-1 and 1<=r<s. Within the
subceiling case s<m, the chosen height is s exactly when the root is visible
at r, and r otherwise; equivalently the upper branch occurs when
  H >= ceil max_{a<=k<t} (t*b_k-k*r)/(t-k).
In the genuine upper branch delta=s-r>0,
  1 <= delta <= floor((H-m)*(t-a)/a)-1.
Consequently no subceiling upper-branch surcharge occurs before
(t-a)>=2*a/(H-m). This is NOT a statement excluding earlier exits: s>=m
is a separate ceiling-exit case to be funded independently.

Status: reviewed local screening/branch argument, retained in prose; the
cumulative renewal estimate is OPEN. The exact block cost splits as
sum(b_t-3)=sum(r_t-3)+sum_upper(s_t-r_t), but after earlier perturbations r_t
is NOT an independent autonomous orbit. The floor bound alone gives only
quadratic-in-block-length control, not coefficient-three amortization. No
reachable-state potential paying the plateau jumps and first exit is proved.

Failed endpoint charge (exact seeded finite witness, not a failure of the
original surcharge-H budget): H=15, consecutive root-visible a=10,c=12,
b_a=3,b_11=1,b_c=4. Interior-plus-endpoint mass is 1+4=5, whereas the proposed
per-return allowance 3*(c-a)-1+b_a-b_c is 6-1+3-4=4. Hence 5>4 refutes that
charge even in the noncrossing case. Dropping the -1 also fails at the earlier
root-visible a=3,c=4, heights2,3: mass3 plus height increment1 is4>3.
An initial-root reserve cannot be silently discarded.
Provenance: consolidated audit GAedfKm section14, lines978--1009;
KYvTApG L35/seq34 and c4_noncross_handoff_01a175cf.txt (screening, branch
threshold, unpaid amortization and rejected mechanisms). These inline
statements retain the mathematics without requiring those scratch files.
-/

/-! ## Complete frozen spectrum, reset and queue (reviewed prose)
For EACH old j<a retain M_j=max_{j<k<=a}(b_k-b_j)/(k-j),
beta_j=M_j-alpha,e_j=b_j+(a-j)M_j-b_a. Then beta,e>=0;
root both0; positive old beta>0. Interior cannot increase M_j, since its
slope <alpha+(ell(j)-b_j)/(k-j)<=M_j. At EVERY trial through endpoint,
q_j(v)=max(0,ceil(ell(v)+e_j+(v-a)beta_j)). Keep hidden observers too.
At return t,B, n=t-a,x=B-ell(t)>0,delta=x/t:
M'_j=max(M_j,(B-b_j)/(t-j)), e'_j=max(0,e_j+n*beta_j-x),
beta'_j=max(beta_j-delta,(ell(j)-b_j+j*delta)/(t-j)).
All NEW a<=j<t must enter the next spectrum using slopes through t. Closure
is exact, but is not bounded-dimensional or a funded invariant.

Queue: let c be autonomous next choice. Jobs WITH MULTIPLICITY are
max(0,q_j-c) for ALL j<a, and q_j-c for suffix j>=a with q_j>c.
There are t-c jobs; A(r)=#jobs<=r. For every r>=0,
F_t(c+r)-(c+r)=A(r)-r. m=B-c is FIRST r with A(r)<=r, where equality
holds. Start workload O(c); accept sorted positive offsets<=workload,
increment once per accepted source; stop first unaccepted. Process entire
equality batch before testing. Future arrivals cannot retroactively extend
least choice. W_R=sum_jobs max(0,R+1-d)=sum_{r=0}^R A(r).
STRICT W_R<(R+1)(R+2)/2 implies m<=R; equality gives NO certificate.
Independent finite K can use minimum of N=t-c and all strict-ramp R<N.
-/
noncomputable def slopeMaximum (x : ℕ → ℕ) (j a : ℕ) : ℚ :=
  (((Finset.Icc (j + 1) a).toList.map fun k =>
    ((x k : ℚ) - (x j : ℚ)) / ((k : ℚ) - (j : ℚ))).foldl max
      (((x a : ℚ) - (x j : ℚ)) / ((a : ℚ) - (j : ℚ))))

noncomputable def oldBeta (x : ℕ → ℕ) (a j : ℕ) : ℚ :=
  slopeMaximum x j a - ((x a : ℚ) - (x 0 : ℚ)) / (a : ℚ)

noncomputable def oldExcess (x : ℕ → ℕ) (a j : ℕ) : ℚ :=
  (x j : ℚ) + ((a : ℚ) - (j : ℚ)) * slopeMaximum x j a - (x a : ℚ)

/-- Adjacent source threshold is0. Include0 in maximum to clip negatives. -/
noncomputable def activation (x : ℕ → ℕ) (j t : ℕ) : ℕ :=
  ((((Finset.Ioo j t).toList.map fun k =>
    (((t : ℚ) - (j : ℚ)) * (x k : ℚ) -
      ((t : ℚ) - (k : ℚ)) * (x j : ℚ)) /
      ((k : ℚ) - (j : ℚ))).foldl max 0).ceil).toNat

def frozenSpectrum_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) a t j v, ExactHistory x → ConsecutiveReturns x a t →
    j < a → a < v → v ≤ t →
    activation x j v =
      (rootLine x a v + oldExcess x a j +
        ((v : ℚ) - (a : ℚ)) * oldBeta x a j).ceil.toNat

def spectrumReset_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) a t j, ExactHistory x → ConsecutiveReturns x a t → j < a →
    let delta := ((x t : ℚ) - rootLine x a t) / (t : ℚ)
    oldExcess x t j = max 0 (oldExcess x a j +
      ((t : ℚ) - (a : ℚ)) * oldBeta x a j - ((x t : ℚ) - rootLine x a t)) ∧
    oldBeta x t j = max (oldBeta x a j - delta)
      ((rootLine x a j - (x j : ℚ) + (j : ℚ) * delta) /
        ((t : ℚ) - (j : ℚ)))

noncomputable def endpointJobs (x : ℕ → ℕ) (a t c : ℕ) : List ℕ :=
  ((List.range a).map fun j => activation x j t - c) ++
    (((Finset.Ico a t).toList.filter fun j => c < activation x j t).map
      fun j => activation x j t - c)

def arrivals (jobs : List ℕ) (r : ℕ) : ℕ :=
  (jobs.filter fun d => d ≤ r).length

def ramp (jobs : List ℕ) (R : ℕ) : ℕ :=
  (jobs.map fun d => R + 1 - d).sum

def endpointQueue_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) a t, ExactHistory x → ConsecutiveReturns x a t →
    let c := seededTerm (x a) (t - a)
    let jobs := endpointJobs x a t c
    jobs.length = t - c ∧
    (∀ r, (trial x t (c + r) : ℤ) - (c + r : ℕ) =
      (arrivals jobs r : ℤ) - (r : ℤ)) ∧
    arrivals jobs (x t - c) = x t - c ∧
    (∀ r, r < x t - c → r < arrivals jobs r)

def strictRampCapacity_Obligation : Prop :=
  ∀ (x : ℕ → ℕ) a t R, ExactHistory x → ConsecutiveReturns x a t →
    let c := seededTerm (x a) (t - a)
    2 * ramp (endpointJobs x a t c) R < (R + 1) * (R + 2) → x t ≤ c + R

/-! ## Reachable H2 cascade: COMPLETE decisive spectra
Exact single-seed word (NOT canonical zero-seed orbit):
[2,1,2,1,3,1,2,1,3,1,2,1,9]. Root-visible times [1,2,4,12]; a4,t12.
Source-indexed endpoint thresholds j0..11:
q=[5,12,7,19,3,8,5,11,1,4,0,0]. COMPLETE counts h0..12:
F=[2,3,3,4,5,7,7,8,9,9,9,10,11],
G=[2,3,3,4,5,6,6,6,7,7,7,8,8],
O=[0,0,0,0,0,1,1,2,2,2,2,2,3].
These rows plus q determine all h>=0, not just selected h. c6,B9, O(c)=1,
O(B)=2. G6=6,G7=6, and G(h)<=8<=h for h>=8, so ENTIRE positive surplus
area sum_{h>=c}max(G(h)-h,0)=0. Thus surcharge<=O(B)+positive-area is
FALSE:3>2+0 (even weaker initial-workload payment fails3>1).
Old frozen M=(1/4,1,1/2,2), beta=(0,3/4,1/4,7/4),e=(0,1,0,0);
alpha1/4,ell12=5, old thresholds 5+e+8beta=(5,12,7,19).
Jobs D=[0,1,2,5,6,13], W0..3=[1,3,6,9], triangular=[1,3,6,10].
Only STRICT at R3 certifies m<=3; equality at R2 does NOT certify m<=2.
Root initial job, old j2 offset1,suffix j5 offset2 bridge equality-density
gaps; first unaccepted offset5. Reset alpha'=7/12,
e'_old=(0,3,0,10),beta'_old=(0,5/12,7/60,17/12).
Hidden-prefix excesses n1..7=(-2,-3,-5,-5,-7,-8,-10); eight-step mass20
(interior11+c6+surcharge3) <24. No global-budget counterexample here.
Historical frozen_spectrum_root_certificate_01a175cf.py checks EVERY source
at h0..v for EVERY v<=12, all lower exclusions/selected equalities; checks
threshold equivalence through19, all interior least choices, exact rational
transport/reset and ramp. Separate parent exact_seed_parent_audit agrees.
Recursive endpoint audit reconstructs queue algebra, not another execution.
-/
def h2CascadeWord : List ℕ := [2,1,2,1,3,1,2,1,3,1,2,1,9]

def h2EndpointThresholds : List ℕ := [5,12,7,19,3,8,5,11,1,4,0,0]

def h2EndpointFullCounts : List ℕ := [2,3,3,4,5,7,7,8,9,9,9,10,11]

def h2EndpointSuffixCounts : List ℕ := [2,3,3,4,5,6,6,6,7,7,7,8,8]

def h2EndpointOldCounts : List ℕ := [0,0,0,0,0,1,1,2,2,2,2,2,3]

/-- Refuted even on exact reachable root-return geometry. Finite sum includes
all possible positive surplus: suffix has t-a sources and h>=t-a gives0. -/
def positiveSuffixAreaPayment_Refuted : Prop :=
  ∀ (x : ℕ → ℕ) a t, ExactHistory x → ConsecutiveReturns x a t →
    let c := seededTerm (x a) (t - a)
    let G := fun h => trial (fun u => x (a + u)) (t - a) h
    (x t : ℤ) - (c : ℤ) ≤
      ((trial x t (x t) : ℤ) - (G (x t) : ℤ)) +
        ∑ h ∈ Finset.Icc c (t - a), max 0 ((G h : ℤ) - (h : ℤ))

/-! ## Root-to-root global reserve: exact unpaid obligation, including terminal
Seek independently defined nonnegative P(actual full state) and unfinished
reserve R, NOT slack defined by desired conclusion. Initialize anchor1:
P1<=H+2. For EVERY hidden prefix n (even if no future return),
sum_{r=1}^n b_{a+r}-3n+R(a,n)<=P(a). For every complete return t=a+n,
sum_{a<v<t}b_v+c+K(D)-3n+P(t)<=P(a), where K is independently computed
strict-ramp bound or exact queue m. Then induction maintains
S_a+P(a)<=3a+H; nonnegative terminal reserves give budget at EVERY L.
Neither old-source count nor harmonic slope nor positive-area supplies P.
Exact hidden debit identity with Omega=sum_{r=1}^n(ell(a+r)-b_{a+r})>0:
sum b_{a+r}-3n = n(b_a-3)+alpha*n(n+1)/2-Omega.
No lower bound strong enough to fund this expression is established.
-/
def RootReserveConditions (H : ℕ) (P : ℕ → ℤ) (R : ℕ → ℕ → ℤ) : Prop :=
  let x := seededTerm H
  (∀ a, 0 ≤ P a) ∧ (∀ a n, 0 ≤ R a n) ∧ P 1 ≤ (H : ℤ) + 2 ∧
  (∀ a n, 0 < a → edgeOf x 0 a →
    (∀ v, a < v → v ≤ a + n → ¬ edgeOf x 0 v) →
    (∑ v ∈ Finset.Ioc a (a + n), (x v : ℤ)) - 3 * (n : ℤ) + R a n ≤ P a) ∧
  (∀ a t, ConsecutiveReturns x a t →
    (∑ v ∈ Finset.Ioc a t, (x v : ℤ)) -
      3 * ((t : ℤ) - (a : ℤ)) + P t ≤ P a)

/-- Conditional telescope only; constructing a NONCIRCULAR funded P,R is open. -/
def rootReserveSuffices_Obligation : Prop :=
  ∀ H P R, RootReserveConditions H P R → ∀ L, seededSum H L ≤ 3 * L + H

/-! ## H15 C4: complete word, failure, and exact scope
L39,S113,B24; terminal strict hull [0,39], U=117-1-113-24+15=-6.
Previous hull [0,31,37,38]; all interior chord determinants >=501.
Historical exhaustive checking: shortest failing LENGTH39 over ALL seeds,
unique failing seed15 at that length. For L<=39, b_t<=t gives the C4
DEFICIT S+b_L-3L+1-H <=703-H, excluding seeds>702. This is not the
seeded excess `S-3L-H`. Does NOT prove globally smallest failing SEED.
This is exact seeded but not a canonical/prehistory embedding. Prepending
indices -5..-1 heights[14,0,0,0,0] agrees through38; at39 trial24 sees old
source and actual choice becomes25. Recent exact continuation is not exact
prehistory. Full root survival transfer belongs to HullBank, not assumed.
At L2117 same seed hull [0,39,2117], gap credits[-6,-44], negative total50>15:
nonroot seeded nonnegative-gap and seed-funded negative-credit bounds FALSE.
H15,L39 does NOT contradict the noncrossing b_L<=H restriction above (24>15).
WtXhnmi20,55/main368; seedH_C4_01a175cf_{lex_first,globalshort,shortest,prehistory}.
-/
def h15C4Word : List ℕ :=
  [15,1,2,2,3,2,3,2,4,1,3,1,4,1,2,5,1,2,2,5,1,2,2,6,
   1,2,2,3,1,3,1,6,1,2,2,3,1,3,1,24]

def universalSeededTerminalC4_Refuted : Prop :=
  ∀ H L, StrictTerminalChord (seededTerm H) L →
    0 ≤ gapCredit (seededTerm H) 0 L

/-! ## Supersession ledger: FALSE relaxed bridges, not unpaid exact theorem
1 Plateau equality/lowering without leastness: H0,L39,S121>117. Every t has
F_t(b_t-1)=F_t(b_t)=b_t; FIRST nonleast is t14 chosen4 although F14(1)=1.
2 Underchoice alone: H0,L109,S328>327;328 required lower trials, minimum
surplus1; D^-=29,D=95. All steps positive, every lower trial excluded.
3 Corrected lower-defect budget: H0,L241,S731,D^-=7, so731>723+7=730;
731 lower trials; sum F(b-1)=738,sum F(b)=890 (D159).
4 Corrected selected-defect budget: H0,L564,S1748,D55,so1748>1692+55=1747;
1748 lower trials;sum F(b)=1803,D^-=15;49 strict underchoices.
5 Deterministic certificate repeat capacity: H0,L38,S98,D^-=0,D4,N21,R39;
S=L+N+R. Bound R<=L+H+D^-=38 FAILS. This does NOT refute either corrected
SUM inequality at this particular word. Corrected repeat bridge is FALSE,
superseding DnuGGqA287's unpaid status. See exact word and convention below.

Certificates: at each endpoint trials0..b_t-1, assign LEAST-INDEX unused
visible source; core=min assigned source. Noncore is new iff absent from
ALL EARLIER endpoint certificates, repeat otherwise; update global usage
ONLY AFTER classifying whole endpoint. Not a count of arbitrary selected
edges, and not a count relative only to the immediately preceding endpoint.

Durable companion contract coordinated with evidence owner:
Programs/Combinatorics/A400000Words.json holds exact literal larger words
and certificates; A400000Words.py/A400000WordsTest.py provide checks.
A400000SelectedPositiveL564.json retains byte-identical original L564 data.
Do not infer other coverage from A400000EvidenceData.json or a wildcard.
For each word checker must recompute original <= cross-products for every
endpoint, EVERY required lower trial, and EVERY source. A visible source
requires every intermediate inequality; an invisible source may stop only at
a genuine blocking inequality. The bundled Words checker uses that exact
early-exit policy and reports its actual comparison count separately from
the conservative all-intermediates bound. Separately recompute selected and
last-lower counts and signed defects.
A word hash or selected-only screen is not this certificate. Historical
artifacts: lowered_budget_witness; underchoice_L109_standalone_certificate;
corrected_main_L241_standalone_certificate; selected_positive_L564_standalone_certificate;
corrected_repeat_standalone_certificate (all _01a175cf.json).
Provenance DnuGGqA29--41; fZXMRAZ47,55--56,117,119,122,136,206--214;
main450,459,543,574,582,587. No global-shortest claims, no canonical failures.
-/
def plateauFailureWord : List ℕ :=
  [0,1,1,2,1,2,1,3,1,2,1,3,1,2,4,1,2,2,1,4,1,2,2,1,
   7,1,2,2,3,1,3,1,4,1,2,2,1,9,15,26]

def repeatFailureWord : List ℕ :=
  [0,1,1,2,1,2,1,3,1,2,1,3,1,2,1,4,1,2,2,1,4,1,2,2,1,
   5,1,2,2,3,1,2,1,4,1,2,2,1,29]

def plateauBudget_Refuted : Prop :=
  ∀ (x : ℕ → ℕ) L, PlateauThrough x L → excess x L ≤ 0

def underchoiceBudget_Refuted : Prop :=
  ∀ (x : ℕ → ℕ) L, UnderThrough x L → excess x L ≤ 0

def lowerDefectBudget_Refuted : Prop :=
  ∀ (x : ℕ → ℕ) L, UnderThrough x L → excess x L ≤ lowerDefect x L

def selectedDefectBudget_Refuted : Prop :=
  ∀ (x : ℕ → ℕ) L, UnderThrough x L → excess x L ≤ selectedDefect x L

/-- Actual least-index-unused trial assignment, not an arbitrary injection. -/
def GreedyCertificate (x : ℕ → ℕ) (L : ℕ) (C : ℕ → List ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ L → (C t).length = x t ∧ ∀ h, h < x t →
    let j := (C t).getD h 0
    j < t ∧ Visible ((List.range t).map x) h j ∧
      j ∉ (C t).take h ∧
      ∀ i, i < t → Visible ((List.range t).map x) h i →
        i ∉ (C t).take h → j ≤ i

noncomputable def repeatCount (C : ℕ → List ℕ) (L : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.Icc 1 L,
    ((C t).filter fun j => (∃ i ∈ C t, i < j) ∧
      ∃ u, 1 ≤ u ∧ u < t ∧ j ∈ C u).length

/-- FALSE, including the D-minus correction: L38 above has39>38. -/
def correctedRepeatCapacity_Refuted : Prop :=
  ∀ (x : ℕ → ℕ) L C, UnderThrough x L → GreedyCertificate x L C →
    (repeatCount C L : ℤ) ≤ (L : ℤ) + (x 0 : ℤ) + lowerDefect x L

/-! ## Exact seeded coupling failures (distinct from relaxed classes)
Adjacent-seed cumulative1-Lipschitz FALSE: H4 word[4,1,2,2,1], S4=6;
H5 word[5,1,2,2,3], S4=8. Seed increment1 costs mass2.
Dominance S_H-H<=S_0 FALSE: H3,L8 word[3,1,2,1,3,1,2,1,6],sum17;
H0,L8 word[0,1,1,2,1,2,1,3,1],sum12;17-3>12.
No-surcharge ceiling budget FALSE: exact H441,L511,sum1654>1533,positive
maximum59 at511 (all positive heights below seed). This lane's H441 evidence
is reverse-slope regeneration, NOT independent literal full-j/k/h audit.
Half-seed surcharge FALSE: H1535,L8092,sum25053, excess777>1535/2.
None refutes original surcharge H; no coupling potential is constructed.
Full source state and feasible seed interval need independently funded P:
P>=0,P(initial)<=2,P(child)<=P(parent)+3-h+(A_child-A_parent).
This would telescope S_L+P<=3L+A_L<=3L+H. Merely defining P as remaining
budget slack is circular. Same noncircularity requirement applies to root
reserves above. Symbolic finite success is not such a potential.
-/
def adjacentSeedLipschitz_Refuted : Prop :=
  ∀ H L, (seededSum (H + 1) L : ℤ) - (seededSum H L : ℤ) ≤ 1

def zeroSeedDominance_Refuted : Prop :=
  ∀ H L, (seededSum H L : ℤ) - (H : ℤ) ≤ (seededSum 0 L : ℤ)

/-!
Retention boundaries: this module deliberately adds no production theorem,
no axioms and no `sorry`. All-length statements await formalization (and
some explicitly labeled candidates may be false). Finite witnesses are
retained as data/checker contracts; source presence and elaboration are NOT
execution of those checks. Remaining dependencies: shared interface import,
companion literal words/checker package, and canonical embedding/support
interface in HullBank. Production high-root replay supplies finite sufficient
replay only, not a transfer of seeded C4 counterexamples into canonical orbit.
-/

end SeededBudget
end Candidates.A400000Research
