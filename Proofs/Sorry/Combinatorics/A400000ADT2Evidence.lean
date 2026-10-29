import Sorry.Combinatorics.A400000ResearchInterface

/-!
# ADT2: retained finite evidence and refuted mechanisms

This is a research ledger, NOT a proof of canonical Hall or the mean bound.
`def ... : Prop` names a mathematical verification obligation; elaborating it
proves nothing. Numerical records below are data, not kernel certificates.
No new axiom or unfinished theorem is used. Nothing in production imports this
file. The definitions of the orbit and weak visibility come from production.

## Index contract and coverage ledger

Production indices are zero based: `term i = a_(i+1)`. The small lists named
`...Labels` and documentary fan lists deliberately retain the ONE-BASED labels
of the original handoffs. `indices` subtracts one explicitly. A horizon `N`
is a prefix LENGTH, including root index zero, not a last zero-based index.
Physical slot numbers are zero based even in one-based assignment files.
Seeded length `L` excludes its seed, hence is canonical prefix length `L+1`
only at seed zero. No arbitrary underchoice word is an exact seeded orbit.

Item / declaration / evidence / provenance / companion / remaining gap:
* E16/E24: `SmallSupportEvidence`, full lists below; finite literal geometry,
  analytic §§9A,13; small checker; not an interval/laminar universal theorem.
* source15/18: `SourceReuseEvidence`; finite fans plus reviewed terminality
  proof below, analytic §8; small checker; repeated eligibility is not load.
* terrain deletion: `DeletionLeastnessFailure`; explicit original-coordinate
  count row, analytic §6; small checker; not a valid recurrence restriction.
* seven-event core: `PrivatePeelingEvidence`, complete prefix/support lists;
  analytic §§6,10, literal JSON; all 128 subsets, not all canonical families.
* direct/high-relay/window: `DirectOnlyFailure`, `RestrictedRelayFailure`,
  `PreviousHigherWindowFailure`; refute ONLY those eligibility restrictions;
  experiment final addendum / discovery final correction, not full ADT2.
* N61898: `Finite61898MinimumSlack`; exact fixed-history min-slack computation,
  audit/cut handoffs; lower ALL-anchor +8 and upper singleton are separate;
  no kernel proof and no classification of nonsingleton minimizers.
* N827410: `Finite827410Allocation`, checkpoint and validation records below;
  extension handoff; used-path checking, complete incidence, and trajectory
  provenance have distinct horizons. No assignment past 827410.

Sources read: five `/tmp/adt2_*_handoff_01a175cf.txt`, the consolidated
`a400000_audit_lane_handoffs_01a175cf.txt`, PLAN and ATGcqKf final seq101.
These audit locators supplement the inline mathematics, not replace it.
The checker package is `Programs/Combinatorics/A400000Evidence.py`,
`A400000EvidenceData.json`, `A400000EvidenceTest.py`, and the byte-identical
`A400000ADT2PrivatePeeling.json`. `A400000LargeEvidence.json` records unbundled
large identities, schemas, historical run layers and reproducible `A400000Large*`
source commands; `A400000Words.json` retains the five complete relaxed-class
words, and `A400000SelectedPositiveL564.json` preserves its original certificate.
This module neither executes any checker nor treats its output as a Lean proof.
Historical large executions below were
NOT repeated while authoring this ledger; fresh elaboration is a separate check.
-/

set_option autoImplicit false

namespace Candidates.A400000Research.ADT2Evidence

open Candidates.A400000GreedyVisibility

/-- Convert the retained one-based mathematical labels to production indices. -/
def indices (labels : List ℕ) : Finset ℕ :=
  (labels.map (fun n => n - 1)).toFinset

/-- Finite data agrees with the prescribed orbit, not merely selected selfcounts. -/
def CanonicalPrefix (word : List ℕ) : Prop :=
  ∀ i < word.length, term i = word.getD i 0

/-- Full historical fan, including absence of all unlisted sources. -/
def CompleteFan (observer : ℕ) (labels : List ℕ) : Prop :=
  ∀ j, selectedEdge j (observer - 1) ↔ j ∈ indices labels

/-- Self-contained leastness contract for a finite word at EVERY historical step.
The seed is separately required to be zero, not tested as a nonempty endpoint. -/
def LiteralCanonicalHistory (word : List ℕ) : Prop :=
  word.getD 0 0 = 0 ∧ ∀ i, 0 < i → i < word.length →
    count (word.take i) (word.getD i 0) = word.getD i 0 ∧
      ∀ h < word.getD i 0, h < count (word.take i) h

/-- Full canonical history through 112, retaining the small core's prehistory. -/
def prefix112 : List ℕ :=
  [0,1,1,2,1,2,1,3,1,2,1,3,1,2,1,10,
   1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,10,
   1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,11,
   1,2,2,3,2,3,1,4,1,2,4,1,2,2,1,10,
   1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,11,
   1,2,2,3,2,3,1,4,1,2,4,1,2,2,1,10,
   1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,19]

def support16Labels : List ℕ := [2,3,4,5,6,7,9,10,11,13,14,15]
def support24Labels : List ℕ := [2,4,6,9,10,13,14,15,18,19,21,23]
def fan16Labels : List ℕ := [2,4,6,8,9,10,12,13,14,15]
def fan24Labels : List ℕ := [16,20,22,23]
def fan27Labels : List ℕ := [16,24,25,26]
def fan32Labels : List ℕ := [16,18,20,22,24,27,28,29,30,31]

/-!
The prefix through 24 is `prefix112.take 24`. There are just two spikes,
16 of height 10/demand 7 and 24 of height 4/demand 1. Full supports above give
intersection {2,4,6,9,10,13,14,15}, E16-only {3,5,7,11}, E24-only
{18,19,21,23}. Thus all three regions are nonempty. E24's low-resource holes
between its extrema are EXACTLY {3,5,7,11,17}. The order witness 2<3<4 has
eligible endpoints and an ineligible low middle point. Even the complete
component {16,24} omits resource17 between eligible15 and18. Replacing a
support or a connected-component union by its interval hull overcounts capacity.

Actual packets also fail: B(16,previous2,end4)={3,4}, whereas
B(24,previous1,end16)={2,4,6,9,10,13,14,15}; they cross and the latter has a
hole at3. Literal index gaps cross too: (679,716] at observer732 and
(703,764] at1246, with 679<703<716<764. These endpoints are real fan members.
Both endpoint all-trial tests were literal; their prehistory relies on the
independent reverse-slope N10000 generator, not literal regeneration to1246.
A smaller sentinel-inclusive crossing is (1,136] at144 and (112,149] at165.

The unit-per-packet route also fails: at1246, a=111 and demand108, there are
14 empty packets, hence only97 nonempty packets. Four sufficient examples are
(1164,1165],(1166,1167],(1188,1189],(1201,1202]; the right endpoints have
height3 and the integer interiors are empty. Allowing only three unpaid fan
vertices cannot pay108 from97 packets each restricted to one unit. Neither
this restriction nor the false shape premises refute unrestricted Hall.
-/

/-!
Resource15 has height1/capacity2 and child16 of height10. The displayed complete
fans prove its absence at observers24,27,32, but give paths15->16->n for each.
This is THREE hidden memberships through ONE child, besides direct membership
at16. They are not three compulsory allocations; other resources may pay.

Terminality is stronger than a finite search: if l>16 were another child,
canonical unit-lowering clearance and a_l<=l-1 give, in original labels,
  9 + 1/(l-15) <= slope(15,l) <= (l-2)/(l-15)
                                = 1 + 13/(l-15).
Thus l-15<=3/2, impossible for l>=17. This is a reviewed prose proof awaiting
formalization, not a theorem supplied by these finite fans. The harmonic epoch
reserve is 9-(a17-a16)=18, nine times capacity2: it is not funded capacity.

Resource18 has height2/capacity1. V20={16,18,19}; hence18->20->24. At27,
V27={16,24,25,26};16 predates18 and V24,V25={24},V26={24,25} all omit18.
This checks absence against EVERY possible relay, not just a high-only class.
At32,18 is direct (also via20). Eligibility has a spike-clock hole at27.
For the related route17->18->32, V18={16,17} has heights10,1, and17 is absent
from V32: a height2 relay need not bring an extra low companion at that spike.

The larger audited N10000 example source3876 (height2, capacity1) has86 eligible
spikes in32 separated spike-clock runs, but only children3877,3878,3899,3984
through that horizon. This finite horizon-censored observation rejects a
coefficient-one child repayment, not every possible O(1) bound or universal Hall.
-/

/-- The explicit original-coordinate deletion counterexample. -/
def DeletionLeastnessFailure : Prop :=
  CanonicalPrefix [0,1,1,2] ∧
  -- Retain original labels 1,3,4; only label3 lies between label1 and observer4.
  (∀ h : ℕ, h ∈ [0,1,2] →
    (if (3 : ℤ) ≤ 2 * (h : ℤ) then 2 else 1) =
      count [0,1] h) ∧
  count [0,1] 0 = 1 ∧ count [0,1] 1 = 1 ∧ count [0,1] 2 = 2 ∧
  nextHeight [0,1] = 1

/-!
DELETE label2 from [0,1,1,2], leaving coordinates(1,3,4), heights(0,1,2).
At endpoint4 the middle-point test for source1 is 3*1 <= 2*h, not 3<=h;
therefore the count row at h=0,1,2 is (1,1,2). Compression to coordinates
(1,2,3) instead tests2*1<=h, giving the SAME three counts. Chosen2 remains a
selected fixed point; smaller1 is now fixed too. Thus the original-coordinate
count test and compressed test agree on these three trials (indeed on all
nonnegative integer trials in THIS example). Their determinant expressions
differ; this agreement supplies no general deletion/reindexing principle.
This is terrain deletion, not removal of a demand vertex in a FROZEN
incidence network. Selected fan restriction cannot preserve historical leastness.
-/

/-- Evidence-local literal direct-or-two-edge support on production history.
Every relay height is allowed; existential paths do not duplicate resources. -/
noncomputable def supportAt (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun j => lowResource j ∧
    (selectedEdge j n ∨ ∃ k, selectedEdge j k ∧ selectedEdge k n))

noncomputable def supportOf (T : Finset ℕ) : Finset ℕ := T.biUnion supportAt

noncomputable def demandOf (T : Finset ℕ) : ℕ := ∑ n ∈ T, spikeDemand n
noncomputable def capacityOf (J : Finset ℕ) : ℕ := ∑ j ∈ J, resourceCapacity j

/-- Signed objective. The empty set has slack zero; it is not in nonempty minima. -/
noncomputable def slackOf (T : Finset ℕ) : ℤ :=
  (capacityOf (supportOf T) : ℤ) - (demandOf T : ℤ)

noncomputable def spikesThrough (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter spike

/-- A finite complete-neighborhood Hall claim, not a theorem asserted here. -/
def HallOn (S : Finset ℕ) : Prop :=
  ∀ T ⊆ S, demandOf T ≤ capacityOf (supportOf T)

/-- Exact geometric small support certificate; crossing/holes are in the data,
not an assumption that the enclosing resource interval is filled. -/
def SmallSupportEvidence : Prop :=
  CanonicalPrefix (prefix112.take 24) ∧
  CompleteFan 16 fan16Labels ∧ CompleteFan 24 fan24Labels ∧
  supportAt 15 = indices support16Labels ∧
  supportAt 23 = indices support24Labels

/-- Finite reuse and absence, AND the separate infinite terminal-child statement. -/
def SourceReuseEvidence : Prop :=
  CanonicalPrefix (prefix112.take 32) ∧
  CompleteFan 16 fan16Labels ∧ CompleteFan 18 [16,17] ∧
  CompleteFan 20 [16,18,19] ∧ CompleteFan 24 fan24Labels ∧
  CompleteFan 25 [24] ∧ CompleteFan 26 [24,25] ∧
  CompleteFan 27 fan27Labels ∧ CompleteFan 32 fan32Labels ∧
  (∀ n, selectedEdge 14 n → n = 15) ∧
  (∀ n ∈ indices [24,27,32], 14 ∈ supportAt n ∧ ¬ selectedEdge 14 n) ∧
  17 ∈ supportAt 23 ∧ 17 ∉ supportAt 26 ∧ 17 ∈ supportAt 31

def peelingEventLabels : List ℕ := [43,48,91,96,104,107,112]
def peelingDemands : List ℕ := [1,8,1,7,1,1,16]
def peelingPrivateCapacities : List ℕ := [0,5,0,4,0,0,15]

/-- All seven COMPLETE physical resource sets, in event order; labels one based. -/
def peelingSupportLabels : List (List ℕ) :=
  [[18,28,29,30,31,39,41,42],
   [2,4,6,9,10,13,14,15,18,28,29,30,31,33,34,35,37,39,41,42,44,45,46,47],
   [66,76,77,78,79,87,89,90],
   [66,76,77,78,79,81,82,83,85,87,89,90,92,93,94,95],
   [82,92,93,94,95,98,99,101,103],
   [82,92,93,94,95,103,105,106],
   [2,4,6,9,10,13,14,15,18,28,29,30,31,34,44,45,46,47,50,60,61,62,63,
    66,76,77,78,79,82,92,93,94,95,97,98,99,101,103,105,106,108,109,110,111]]

/-- Resource weights are determined by `prefix112`, not independently guessed.
For example labels2,9,13,15 carry2, while4,6,10,14,18 carry1. -/
def peelingResourceWeights : List (ℕ × ℕ) :=
  [(2,2),(4,1),(6,1),(9,2),(10,1),(13,2),(14,1),(15,2),(18,1),
   (28,2),(29,1),(30,1),(31,2),(33,2),(34,1),(35,1),(37,2),(39,2),
   (41,2),(42,1),(44,2),(45,1),(46,1),(47,2),(50,1),(60,2),(61,1),
   (62,1),(63,2),(66,1),(76,2),(77,1),(78,1),(79,2),(81,2),(82,1),
   (83,1),(85,1),(87,2),(89,2),(90,1),(92,2),(93,1),(94,1),(95,2),
   (97,2),(98,1),(99,1),(101,2),(103,2),(105,2),(106,1),(108,2),
   (109,1),(110,1),(111,2)]

noncomputable def privateAt (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  supportAt n \ supportOf (S.erase n)

/-- Sequential frozen-network peeling. Each step removes an event but retains
ALL original terrain vertices as potential historical relays. Empty order succeeds
only for the empty family. This is neither synchronous peeling nor online flow. -/
def PeelingOrder : Finset ℕ → List ℕ → Prop
  | S, [] => S = ∅
  | S, n :: rest => n ∈ S ∧ spikeDemand n ≤ capacityOf (privateAt S n) ∧
      PeelingOrder (S.erase n) rest

/-- One elimination order for each single-event deletion, same order as events. -/
def singleDeletionOrders : List (List ℕ) :=
  [[48,112,104,107,96,91], [43,112,104,107,96,91],
   [96,112,48,43,104,107], [91,112,48,43,104,107],
   [112,48,43,107,96,91], [112,48,43,104,96,91],
   [48,43,104,107,96,91]]

/-- Exactly the seven-event obstruction, not an assertion about every family. -/
def PrivatePeelingEvidence : Prop :=
  LiteralCanonicalHistory prefix112 ∧ CanonicalPrefix prefix112 ∧
  (∀ i < 7, supportAt (peelingEventLabels.getD i 0 - 1) =
    indices (peelingSupportLabels.getD i [])) ∧
  (∀ i < 7, spikeDemand (peelingEventLabels.getD i 0 - 1) =
    peelingDemands.getD i 0) ∧
  (∀ p ∈ peelingResourceWeights,
    resourceCapacity (p.1 - 1) = p.2) ∧
  (∀ i < 7, capacityOf (privateAt (indices peelingEventLabels)
    (peelingEventLabels.getD i 0 - 1)) = peelingPrivateCapacities.getD i 0) ∧
  (∀ n ∈ indices peelingEventLabels,
    capacityOf (privateAt (indices peelingEventLabels) n) < spikeDemand n) ∧
  demandOf (indices peelingEventLabels) = 35 ∧
  capacityOf (supportOf (indices peelingEventLabels)) = 83 ∧
  HallOn (indices peelingEventLabels) ∧
  (∀ i < 7, PeelingOrder
    ((indices peelingEventLabels).erase (peelingEventLabels.getD i 0 - 1))
    ((singleDeletionOrders.getD i []).map (fun n => n - 1)))

/-!
Private resources at a current family S are E(n) minus E(S\{n}); peel n iff
its PRIVATE capacity is at least its demand. If Hall holds after removal, then
for T containing n, private_T(n) includes private_S(n), so its disjoint capacity
pays n in addition to Hall for T\{n}. This is a valid OFFLINE induction on the
frozen network. Terrain, coordinates, and fans are NOT deleted or recomputed.

Conversely for a deficient T containing a peelable n,
 delta(T\{n}) = delta(T)-d_n+c(private_T(n)) >= delta(T)>0.
Thus a deficient witness survives. Monotonicity private_S(n) ⊇ private_T(n)
for S⊆T shows any completely nonpeelable family is contained in every terminal
core: its first member cannot be removed. A terminal core is therefore the unique
greatest completely nonpeelable family. Nonempty does NOT mean deficient.

Here private capacities (0,5,0,4,0,0,15) are strictly below (1,8,1,7,1,1,16).
All seven events stall, but union capacity83 exceeds demand35, and ALL128 subsets
(empty included) satisfy Hall. Every singleton deletion peels by the explicit
orders above; this is inclusion-minimal failure of this peeling mechanism, NOT
an inclusion-minimal deficient set. Earlier N96 pair/triple success is superseded.

Historical literal regeneration through112 tried EVERY lower trial with every
original source/intermediate weak inequality; all terms/supports matched.
`adt2_private_peeling_literal_01a175cf.json` (55694 bytes, SHA256
b3696b1551172c4a4502f9600be0f13a98730df9db86401577664171d9b26267)
retains all fans, all trial counts, all128 subset checks and weighted peeling
witnesses. It is bundled verbatim in A400000ADT2PrivatePeeling.json; no large
finite evidence was rerun here. The full N10000 discovery family had2031 events,
298 removed and1733 left, with first event-prefix stopping core at112. That
firstness claim is a separate supplied-fan scan, not implied by the seven sets.
-/

/-- Canonical direct-only counterexample, with full source absence encoded. -/
def DirectOnlyFailure : Prop :=
  CanonicalPrefix (prefix112.take 48) ∧ term 47 = 11 ∧
  CompleteFan 48 [16,32,34,36,38,40,43,44,45,46,47] ∧
  (∀ j, lowResource j ∧ selectedEdge j 47 ↔ j ∈ indices [34,44,45,46,47]) ∧
  capacityOf (indices [34,44,45,46,47]) = 7 ∧ spikeDemand 47 = 8

/-!
At48 the direct low heights are [2,1,2,2,1], capacities [1,2,1,1,2], total7<8.
Literal F48(h), h=0..11, is [2,3,5,5,6,7,8,8,9,10,11,11]. The union of
all lower-trial direct neighborhoods adds nothing: visibility is monotone and
V48(10)=V48(11) by unit lowering. Trial occurrences are not fresh resources.
This refutes direct-only Hall, not full ADT2 (whose extra relays supply imports).
-/

/-- Exact retained cuts for the height-restricted models; ONE-based labels. -/
def relay4EventLabels : List ℕ :=
  [120,124,128,132,136,144,149,157,160,165,173,176,181,189,192,197,
   205,209,213,217,221,229,234,242,245,250,258,261,266,274,277,282,
   290,294,298,302,306,314,319,327,330,335,343,346,351,359,362,367,
   375,379,383,387,391,399,404,412,415,420,428,431,436,444,447,452,
   460,464,468,472,476,484,489,497,500,505,513,516,521,529,532,537,
   545,549,553,557,561,569,574,582,585,590,598,601,606,614,617,622,
   630,634,638,641,644,648,654,662,666,669,673,679,687,691,695,699,
   703,711,716,724,727,732,740,743,748,756,759,764,772,776,780,784,
   788,796,801,809,812,817,825,828,833,841,844,849,857,861,865,869,
   873,881,886,894,897,902,910,913,918,926,929,934,942,946,950,953,
   956,960,966,974,978,981,985,991,999,1003,1007,1011,1015,1023,1028,1036,
   1039,1044,1052,1055,1060,1068,1071,1076,1084,1088,1092,1096,1100,1108,1113,1121,
   1124,1129,1137,1140,1145,1153,1156,1161,1169,1173,1177,1181,1185,1193,1198,1206,
   1209,1214,1222,1225,1230,1238,1241,1246]

def relay4ResourceLabels : List ℕ :=
  [97,98,99,105,106,108,109,110,111,119,123,127,129,130,131,133,
   134,135,138,143,145,146,147,148,151,156,158,159,161,162,163,164,
   167,172,174,175,177,178,179,180,182,183,184,186,188,190,191,193,
   194,195,196,204,208,212,214,215,216,218,219,220,223,228,230,231,
   232,233,236,241,243,244,246,247,248,249,252,257,259,260,262,263,
   264,265,267,268,269,271,273,275,276,278,279,280,281,289,293,297,
   299,300,301,303,304,305,308,313,315,316,317,318,321,326,328,329,
   331,332,333,334,337,342,344,345,347,348,349,350,352,353,354,356,
   358,360,361,363,364,365,366,374,378,382,384,385,386,388,389,390,
   393,398,400,401,402,403,406,411,413,414,416,417,418,419,422,427,
   429,430,432,433,434,435,437,438,439,441,443,445,446,448,449,450,
   451,459,463,467,469,470,471,473,474,475,478,483,485,486,487,488,
   491,496,498,499,501,502,503,504,507,512,514,515,517,518,519,520,
   522,523,524,526,528,530,531,533,534,535,536,544,548,552,554,555,
   556,558,559,560,563,568,570,571,572,573,576,581,583,584,586,587,
   588,589,592,597,599,600,602,603,604,605,607,608,609,611,613,615,
   616,618,619,620,621,629,633,637,639,640,642,643,645,646,647,649,
   650,651,653,656,661,665,667,668,670,671,672,674,675,676,678,686,
   690,694,696,697,698,700,701,702,705,710,712,713,714,715,718,723,
   725,726,728,729,730,731,734,739,741,742,744,745,746,747,749,750,
   751,753,755,757,758,760,761,762,763,771,775,779,781,782,783,785,
   786,787,790,795,797,798,799,800,803,808,810,811,813,814,815,816,
   819,824,826,827,829,830,831,832,834,835,836,838,840,842,843,845,
   846,847,848,856,860,864,866,867,868,870,871,872,875,880,882,883,
   884,885,888,893,895,896,898,899,900,901,904,909,911,912,914,915,
   916,917,919,920,921,923,925,927,928,930,931,932,933,941,945,949,
   951,952,954,955,957,958,959,961,962,963,965,968,973,977,979,980,
   982,983,984,986,987,988,990,998,1002,1006,1008,1009,1010,1012,1013,1014,
   1017,1022,1024,1025,1026,1027,1030,1035,1037,1038,1040,1041,1042,1043,1046,1051,
   1053,1054,1056,1057,1058,1059,1061,1062,1063,1065,1067,1069,1070,1072,1073,1074,
   1075,1078,1083,1087,1091,1093,1094,1095,1097,1098,1099,1102,1107,1109,1110,1111,
   1112,1115,1120,1122,1123,1125,1126,1127,1128,1131,1136,1138,1139,1141,1142,1143,
   1144,1146,1147,1148,1150,1152,1154,1155,1157,1158,1159,1160,1162,1163,1164,1166,
   1168,1172,1176,1178,1179,1180,1182,1183,1184,1186,1187,1188,1192,1194,1195,1196,
   1197,1199,1200,1201,1203,1205,1207,1208,1210,1211,1212,1213,1215,1216,1217,1219,
   1221,1223,1224,1226,1227,1228,1229,1231,1232,1233,1235,1237,1239,1240,1242,1243,
   1244,1245]

def relay3EventLabels : List ℕ :=
  [2644,2652,2656,2660,2668,2673,2681,2684,2689,2697,2700,2705,2713,2716,2729,2733,
   2737,2741,2743,2745,2748,2753,2756,2758,2760,2765,2770,2774,2776,2778,2783,2791,
   2795,2798,2801,2804,2806,2810,2816,2820,2823,2825,2828,2830,2834,2842,2848,2852,
   2855,2859,2862,2865,2869,2877,2881,2884,2896,2902,2914,2920,2928,2931,2939,2945,
   2953,2958,2993,2997,3000,3004,3012,3016,3019,3023,3029,3037,3041,3045,3049,3053,
   3061,3065,3069,3073,3077,3097,3101,3109,3114,3122,3125,3130,3138,3142,3149,3153,
   3157,3165,3168,3173,3225,3229,3232,3236,3240,3248,3280,3285,3293,3296,3301,3341,
   3345,3348,3352,3358,3390,3395,3403,3406,3411,3451,3455,3458,3462,3468,3476,3480,
   3488,3492,3500,3505,3513,3516,3521,3529,3533,3537,3544,3548,3551,3555,3561,3569,
   3572,3580,3585,3593,3597,3600,3604,3610,3630,3634,3642,3647,3655,3658,3663,3671,
   3675,3683,3687,3695,3700,3708,3711,3716,3724,3728,3735,3738,3742,3748,3756,3760,
   3763,3767,3773,3781,3785,3793,3797,3805,3810,3818,3821,3826,3834,3837,3842,3850,
   3854,3858,3861,3864,3868,3874,3882,3886,3889,3893,3899,3907,3911,3915,3919,3923,
   3931,3936,3944,3947,3952,3960,3963,3968,3976,3979,3984,3992,3996,4000,4004,4006,
   4008,4011,4016,4022,4024,4027,4032,4036,4038,4040,4045]

def relay3ResourceLabels : List ℕ :=
  [2459,2512,2536,2549,2580,2581,2582,2584,2612,2613,2614,2616,2627,2628,2631,2632,
   2633,2635,2637,2638,2639,2641,2643,2647,2649,2651,2653,2654,2655,2657,2658,2659,
   2661,2662,2663,2665,2667,2669,2670,2671,2672,2674,2675,2676,2678,2680,2682,2683,
   2685,2686,2687,2688,2690,2691,2692,2694,2696,2698,2699,2701,2702,2703,2704,2706,
   2707,2708,2710,2712,2714,2715,2717,2718,2719,2720,2723,2724,2726,2728,2730,2732,
   2734,2736,2738,2742,2744,2746,2749,2752,2754,2755,2759,2764,2766,2769,2771,2775,
   2777,2779,2782,2784,2785,2786,2788,2790,2792,2793,2794,2796,2797,2799,2800,2802,
   2803,2805,2807,2809,2811,2812,2813,2815,2817,2818,2819,2821,2822,2824,2826,2827,
   2829,2831,2833,2835,2836,2837,2839,2841,2843,2844,2845,2847,2849,2850,2851,2853,
   2854,2856,2857,2858,2860,2861,2863,2864,2866,2868,2871,2872,2874,2876,2878,2880,
   2882,2883,2886,2891,2893,2894,2895,2897,2898,2899,2901,2904,2909,2911,2912,2913,
   2915,2916,2917,2919,2922,2923,2925,2927,2929,2930,2933,2934,2936,2938,2940,2941,
   2942,2944,2946,2947,2948,2950,2952,2954,2955,2956,2957,2982,2983,2984,2987,2988,
   2990,2992,2994,2996,2998,2999,3001,3002,3003,3006,3007,3009,3011,3013,3015,3017,
   3018,3020,3021,3022,3024,3025,3026,3028,3031,3032,3034,3036,3038,3040,3042,3044,
   3046,3047,3048,3050,3051,3052,3055,3056,3058,3060,3062,3064,3066,3068,3070,3071,
   3072,3074,3075,3076,3079,3080,3084,3088,3092,3094,3095,3096,3098,3099,3100,3103,
   3104,3106,3108,3110,3111,3112,3113,3115,3116,3117,3119,3121,3123,3124,3126,3127,
   3128,3129,3132,3133,3135,3137,3139,3141,3145,3147,3148,3150,3152,3154,3155,3156,
   3158,3159,3160,3162,3164,3166,3167,3169,3170,3171,3172,3212,3213,3214,3216,3219,
   3220,3222,3224,3226,3228,3230,3231,3233,3234,3235,3237,3238,3239,3241,3242,3243,
   3245,3247,3250,3251,3255,3269,3270,3271,3274,3275,3277,3279,3281,3282,3283,3284,
   3286,3287,3288,3290,3292,3294,3295,3297,3298,3299,3300,3328,3329,3330,3332,3335,
   3336,3338,3340,3342,3344,3346,3347,3349,3350,3351,3353,3354,3355,3357,3360,3361,
   3365,3379,3380,3381,3384,3385,3387,3389,3391,3392,3393,3394,3396,3397,3398,3400,
   3402,3404,3405,3407,3408,3409,3410,3438,3439,3440,3442,3445,3446,3448,3450,3452,
   3454,3456,3457,3459,3460,3461,3463,3464,3465,3467,3470,3471,3473,3475,3477,3479,
   3483,3485,3486,3487,3489,3490,3491,3493,3494,3495,3497,3499,3501,3502,3503,3504,
   3506,3507,3508,3510,3512,3514,3515,3517,3518,3519,3520,3523,3524,3526,3528,3530,
   3532,3534,3536,3538,3539,3540,3543,3545,3546,3547,3549,3550,3552,3553,3554,3556,
   3557,3558,3560,3563,3564,3566,3568,3570,3571,3573,3574,3575,3577,3579,3581,3582,
   3583,3584,3587,3588,3590,3592,3594,3596,3598,3599,3601,3602,3603,3605,3606,3607,
   3609,3612,3613,3617,3621,3625,3627,3628,3629,3631,3632,3633,3636,3637,3639,3641,
   3643,3644,3645,3646,3648,3649,3650,3652,3654,3656,3657,3659,3660,3661,3662,3665,
   3666,3668,3670,3672,3674,3678,3680,3681,3682,3684,3685,3686,3689,3690,3692,3694,
   3696,3697,3698,3699,3701,3702,3703,3705,3707,3709,3710,3712,3713,3714,3715,3718,
   3719,3721,3723,3725,3727,3731,3733,3734,3736,3737,3739,3740,3741,3743,3744,3745,
   3747,3750,3751,3753,3755,3757,3759,3761,3762,3764,3765,3766,3768,3769,3770,3772,
   3775,3776,3778,3780,3782,3784,3788,3790,3791,3792,3794,3795,3796,3799,3800,3802,
   3804,3806,3807,3808,3809,3812,3813,3815,3817,3819,3820,3822,3823,3824,3825,3827,
   3828,3829,3831,3833,3835,3836,3838,3839,3840,3841,3843,3844,3845,3847,3849,3851,
   3853,3855,3857,3859,3860,3862,3863,3865,3866,3867,3869,3870,3871,3873,3875,3876,
   3877,3879,3881,3883,3885,3887,3888,3890,3891,3892,3894,3895,3896,3898,3900,3901,
   3902,3904,3906,3908,3910,3912,3914,3916,3917,3918,3920,3921,3922,3924,3925,3926,
   3928,3930,3932,3933,3934,3935,3937,3938,3939,3941,3943,3945,3946,3948,3949,3950,
   3951,3953,3954,3955,3957,3959,3961,3962,3964,3965,3966,3967,3969,3970,3971,3973,
   3975,3977,3978,3980,3981,3982,3983,3986,3987,3989,3991,3993,3995,3997,3999,4001,
   4005,4007,4009,4012,4015,4021,4023,4025,4028,4031,4033,4037,4039,4041,4044]

/-- Restricted model ONLY: direct routes unrestricted, relay height at least q. -/
noncomputable def restrictedSupportAt (q n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun j => lowResource j ∧
    (selectedEdge j n ∨ ∃ k, q ≤ term k ∧ selectedEdge j k ∧ selectedEdge k n))

/-- Complete union is required; a shortage in an arbitrary chosen sub-bank
would not certify even the restricted failure. -/
def RestrictedRelayFailure : Prop :=
  (indices relay4EventLabels).card = 216 ∧
  (indices relay3EventLabels).card = 235 ∧
  (indices relay4EventLabels ⊆ spikesThrough 1246) ∧
  (indices relay3EventLabels ⊆ spikesThrough 4045) ∧
  (indices relay4EventLabels).biUnion (restrictedSupportAt 4) =
    indices relay4ResourceLabels ∧
  (indices relay3EventLabels).biUnion (restrictedSupportAt 3) =
    indices relay3ResourceLabels ∧
  (indices relay4ResourceLabels).card = 578 ∧
  (indices relay3ResourceLabels).card = 767 ∧
  demandOf (indices relay4EventLabels) = 876 ∧
  capacityOf (indices relay4ResourceLabels) = 853 ∧
  demandOf (indices relay3EventLabels) = 1108 ∧
  capacityOf (indices relay3ResourceLabels) = 1104

/-!
Restricting relay heights to >=4 first fails in the historical incremental scan
at1246 (a1246=111, NOT the earlier message typo97); the216-event cut has
876>853. Restriction to >=3 first fails at4045 (a4045=12),235 events with
1108>1104. All singletons encountered through those failures were affordable:
these are overlap shortages. Full direct routes are retained in both models.
Height2 relays add28 previously absent height1 sites (capacity56) to the second
cut; allowing height2 restores feasibility through10000. Height1 relays happen
to be redundant in the canonical positive-nonroot setting: a height1 endpoint
has only its immediate predecessor as parent, and if this positive parent is
reached through it at a spike, weak slope comparison makes it directly visible.
The FULL definition nevertheless retains ALL relay heights, not this shortcut.

Both complete event/resource lists above are transcribed from the independent
`spike_validator_high_ancestry_literal_cert_01a175cf.json` runs. Its663 memoized
literal selected-fan evaluations independently reconstructed the restricted
neighborhoods/unions and arithmetic (historical exit0,1.59s), not earliestness
or matching minimality. Canonical prehistory through10000 uses independent
reverse-slope regeneration with justified all-lower-trial jumps; only through256
is literal every-trial/every-intermediate generation asserted. These failures
are NOT deficient subsets in the complete all-height ADT2 graph.
-/

def windowEventLabels : List ℕ := [1254,1258,1262,1268,1273,1278,1282,1284,1291]
def windowPreviousHigherLabels : List ℕ := [1246,1246,1246,1262,1262,1262,1278,1278,1246]
def windowDemands : List ℕ := [1,1,8,1,2,5,1,1,8]
def windowResourceWeights : List (ℕ × ℕ) :=
  [(1247,2),(1248,1),(1249,1),(1251,1),(1253,1),(1255,1),(1257,1),
   (1259,1),(1261,1),(1263,2),(1267,1),(1269,1),(1271,1),(1274,2),
   (1277,1),(1279,2),(1283,2),(1285,2),(1287,2),(1290,1)]

/-- Strict previous-higher spatial windows. n and p are PRODUCTION indices. -/
def StrictPreviousHigher (p n : ℕ) : Prop :=
  p < n ∧ term n < term p ∧ ∀ j, p < j → j < n → term j ≤ term n

noncomputable def windowSupportAt (p n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo p n).filter lowResource

/-- Each paired boundary is specified and verified, rather than relying on an
undefined maximum if no previous-higher point exists. -/
def PreviousHigherWindowFailure : Prop :=
  (∀ i < 9, StrictPreviousHigher (windowPreviousHigherLabels.getD i 0 - 1)
    (windowEventLabels.getD i 0 - 1)) ∧
  (∀ i < 9, spikeDemand (windowEventLabels.getD i 0 - 1) =
    windowDemands.getD i 0) ∧
  (∀ p ∈ windowResourceWeights, resourceCapacity (p.1 - 1) = p.2) ∧
  ((Finset.range 9).biUnion (fun i => windowSupportAt
    (windowPreviousHigherLabels.getD i 0 - 1) (windowEventLabels.getD i 0 - 1))) =
      indices (windowResourceWeights.map Prod.fst) ∧
  demandOf (indices windowEventLabels) = 28 ∧
  capacityOf (indices (windowResourceWeights.map Prod.fst)) = 27 ∧
  -- Every PROPER subfamily passes in this restricted spatial model.
  (∀ I : Finset ℕ, I ⊂ Finset.range 9 →
    (∑ i ∈ I, spikeDemand (windowEventLabels.getD i 0 - 1)) ≤
      capacityOf (I.biUnion (fun i => windowSupportAt
        (windowPreviousHigherLabels.getD i 0 - 1) (windowEventLabels.getD i 0 - 1)))) ∧
  -- Same events in FULL ADT2: 61 physical resources of capacity83, slack55.
  (supportOf (indices windowEventLabels)).card = 61 ∧
  capacityOf (supportOf (indices windowEventLabels)) = 83

/-!
Strict window is (p_n,n), p_n the LAST point with a_p>a_n; equality does NOT
cut the window. The nine paired boundaries above specify the complete eligibility
sets without claiming these spatial eligibilities are visibility edges. All nine
spikes are isolated (predecessor<=3). Their28 units have ONLY the20 physical low
sites of total27 above in this window model. Of511 nonempty subsets ONLY the
whole is deficient;510 proper nonempty subsets pass (empty passes too).

An explicit assignment pays the first eight events from20 distinct slots. Seven
slots remain: (1283,1),(1283,2),(1285,1),(1285,2),(1287,1),(1287,2),(1290,1),
where THIS historical display numbers slots starting at ONE. The last demand8
would require one imported or reused slot. Reusing (1247,1), already allocated
to1254, attains that one-unit gap but violates shared capacity; it is not a valid
allocation. The full model actually has61 resources/capacity83, hence no shortage.

Earlier first sampled strict-window failure was at1273,p1262, events
{1266,1268,1270,1273}, demand6>5. At1291 all12 enclosed spikes have demand33>27;
the nine-event witness removes smaller-family defects. The independent literal
F1291(0..11) row is [2,3,4,5,6,6,7,8,9,11,11,11], excluding ALL lower trials.
An old pending certification label is superseded by final independent canonical
reverse-slope N10000 and endpoint/source reconstruction; all511 subset minimality
is the discovery check's own separate coverage, not the endpoint validator's.

Last-high repayment already fails at32 after high27: low word[1,2,2,1] on28..31
has capacity6<demand7. Neither temporal window laminarity nor singleton
window affordability can justify summing windows that reuse the same slots.
-/

/-- An allocation on a prefix, with eligible used pairs, exact demand saturation,
and globally shared capacities. `d` can add a bonus at ONE anchor. Paths and
canonical provenance are separate obligations from this finite flow condition. -/
def FeasibleThrough (N : ℕ) (d : ℕ → ℕ) : Prop :=
  ∃ x : ℕ → ℕ → ℕ,
    (∀ n j, 0 < x n j → n ∈ spikesThrough N ∧ j ∈ supportAt n) ∧
    (∀ n ∈ spikesThrough N, (∑ j ∈ Finset.range N, x n j) = d n) ∧
    (∀ j < N, (∑ n ∈ spikesThrough N, x n j) ≤ resourceCapacity j)

/-- Lower certificate covers EVERY anchor, not selected saved cuts only. -/
def AllAnchorsAugmentable (N bonus : ℕ) : Prop :=
  ∀ a ∈ spikesThrough N,
    FeasibleThrough N (fun n => spikeDemand n + if n = a then bonus else 0)

/-- Exact NONEMPTY minimum. The singleton attaining it is separately retained. -/
def NonemptyMinimumSlack (N : ℕ) (v : ℤ) : Prop :=
  (∀ T ⊆ spikesThrough N, T.Nonempty → v ≤ slackOf T) ∧
    ∃ T, T ⊆ spikesThrough N ∧ T.Nonempty ∧ slackOf T = v

def tight1472ResourceLabels : List ℕ := [1461,1462,1463,1466,1467,1469,1471]

/-- Historical fixed-history theorem TARGET, not a newly proved theorem.
Lower and upper certificates are both stated, plus separate singleton count. -/
def Finite61898MinimumSlack : Prop :=
  (spikesThrough 61898).card = 12573 ∧
  demandOf (spikesThrough 61898) = 54004 ∧
  AllAnchorsAugmentable 61898 8 ∧
  spikeDemand 1471 = 1 ∧ supportAt 1471 = indices tight1472ResourceLabels ∧
  capacityOf (indices tight1472ResourceLabels) = 9 ∧
  NonemptyMinimumSlack 61898 8 ∧
  ((spikesThrough 61898).filter (fun n => slackOf {n} = 8)).card = 343

/-!
## N61898: exact minimum and acceptance history

The fixed input has61898 sequential rows,1538069 bytes, SHA256
2d6b5abe9ac38e5a548b127fe802a74a399a79bf83e3b2daa4786de8df8961e3.
Each row is n,a_n,then the increasing COMPLETE fan V_n, with one-based n.
Counts:12573 spikes,39720 nonroot resources,325686 distinct eligible pairs,
D=54004,C=59115, unused CAPACITY5111 (not a count of unused vertices),
S_N=180580, max=last height355. Identity S_N-3(N-1)=D-C=-5111 checks signs.

Network: s->spike capacity d_n, spike->each COMPLETE resource neighbor capacity
M, resource->t capacity c_j, with shared physical resources and reverse residual
arcs. Cut-lane M=D+C+1=113120; audit-lane D+1=54005 also suffices. Normalized
source-side event set T has cut D-d(T)+c(E(T))=D+slack(T). Unforced minimization
includes EMPTY, whose slack0 is not the nonempty optimum8. Forcing an anchor
restricts the subset domain. Its optimum does not by itself bound sets avoiding it.

LOWER bound: base feasible value54004,41581 positive pairs. For EACH of ALL12573
spike anchors, signed adjustments apply independently to the SAME base, not
cumulatively, and add8 to that anchor demand. Every row demand and shared capacity
is checked, giving value54012. There are499606 adjustment lines, L1 total607670,
at most80 nonzero adjustments/group. If nonempty T contains anchor a, that feasible
allocation pays d(T)+8 using only E(T), hence slack(T)>=8. Complete anchor coverage
is essential;158 retained cuts or141 selected anchors alone would not prove this.
UPPER bound: singleton label1472 has demand1 and the COMPLETE seven-resource set
above, capacity9. Thus slack8 is attained. The343 count exhausts only SINGLETON
slack8 minimizers; nonsingleton global minimizers were NOT exhaustively classified.

For141 retained anchored minima the checker compares a feasible allocation of
value D+claimed slack with a complete-neighborhood cut of that SAME slack;
the50202 signed adjustment lines again apply independently to the base. Entire
retained collection:141 anchored minima +11 distinct temporal optima +5 fixed
candidates +1 global witness =158 records. The global eligibility-overlap graph
has ONE component containing all12573 spikes; no interval reduction follows.
One exact anchored minimum at61898 has1646 events,5543 resources, demand7326,
capacity8028,slack702,extrema3907..61898 and163 temporal runs.

SUPERSESSION: earlier acceptance was explicitly INCOMPLETE: core allocations,
neighborhoods and temporal table passed, but each temporal JSONL claim was not
bound to the independent optimum and not every summary field was accounted for.
The final hardened checker requires the exact ordered threshold set below;
rejects missing/duplicate/extra/reordered rows; checks endpoints, cardinalities,
consecutiveness and arithmetic; binds each record to the independently recomputed
canonical optimum; relegates producer wording to provenance-only; and accounts
for all42 summary leaves (36 independently validated,5 timing telemetry,1 internal
residual-reachability diagnostic type/range-only). Neither unverified class funds
a mathematical conclusion. Final historical checker: anchors12573,cuts158,PASS,
exit0,10.15s wall. A package-verifier record-kind/nomenclature bug was subsequently
corrected in /tmp, its manifest hash updated; final verifier reported23 artifacts,
15968948 rehashed bytes,158 cuts,42 leaves,12 thresholds,PASS. This supersedes the
earlier incomplete label but does NOT certify trajectory generation or Lean proofs.
-/

/-- Temporal domain: consecutive blocks in increasing SPIKE order, with at least
q spikes. Stored row is q,slack,start,end,actual-size,demand,capacity,resources.
Endpoints are one-based labels, tie-break lexicographically (slack,start,end). -/
def temporalMinima61898 : List (List ℕ) :=
  [[1,8,1472,1472,1,1,9,7],
   [2,10,1472,1475,2,2,12,9],
   [3,12,2993,3000,3,4,16,11],
   [4,14,1622,1633,4,8,22,15],
   [8,22,26681,26713,8,32,54,40],
   [16,24,9685,9751,16,65,89,63],
   [32,37,33734,33867,33,120,157,108],
   [64,45,7096,7452,80,344,389,269],
   [128,64,29668,31042,294,1277,1341,913],
   [256,64,29668,31042,294,1277,1341,913],
   [512,157,1254,4045,577,2499,2656,1798],
   [1024,363,1254,6219,1026,4341,4704,3169]]

/-- Selected exact anchored minima: anchor,slack,events,resources,demand,capacity,
min-label,max-label,temporal-runs. NOT a complete anchored-minimizer census. -/
def selectedAnchoredMinima61898 : List (List ℕ) :=
  [[16,13,1,12,7,20,16,16,1],
   [1246,151,99,439,492,643,662,1393,11],
   [1291,49,32,121,127,176,1254,1393,3],
   [4045,51,31,101,89,140,3907,4045,3],
   [7088,161,251,907,1152,1313,3907,7279,25],
   [7279,33,54,177,219,252,7011,7279,5],
   [61898,702,1646,5543,7326,8028,3907,61898,163]]

/-!
Temporal thresholds128/256 share one canonical optimum; the temporal_ge_128
record certifies both, so12 rows correspond to11 DISTINCT retained JSONL records.
Among141 anchored cuts,98 nonsingletons,75 consecutive temporal blocks (32
nonsingletons), only1 resource-convex complete neighborhood. Every one of158
retained cuts has1 exact-incidence and1 support-hull-overlap component. These
are sample observations, not universal structure or descriptions of deficient cuts.
The four closed full-ADT2 spike intervals respectively have:
1246..1291:13 events,288 resources,d141,c410,slack269;
3907..4045:33,417,d252,c599,slack347;
7088..7279:44,504,d313,c720,slack407;
7011..7279:59,504,d355,c720,slack365.
The fifth fixed candidate is the nine-event prior-window family:9,61,d28,c83,
slack55. Restricted-bank shortages are not shortages of these complete unions.

## Independent audit at N61898 (not cut-lane provenance)

The cut lane itself accepted ONLY the supplied fixed history: no canonicality or
recurrence certification. A complementary independent audit subsequently generated
EVERY term and COMPLETE fan through61898 from its own prefix, using a non-hull
right-to-left exact weak slope-record scan. It agreed with every integer of the
supplied input:184441 queries,5709981129 reverse comparisons, max66 queries at an
endpoint, max trial355;180580 lower endpoint/trial pairs excluded by jumps.
This is independent exact generation, not literal every-trial generation there.

Justification for jumps: visibility indicators and F(h) are monotone in h. If
F(h)=b>h, then EVERY q in[h,b-1] has F(q)>=b>q. Iteration from0, bounded by
prefix length, reaches a fixed point and excludes all skipped lower trials.
Selected equality is a SEPARATE final test. The weak suffix-ratio comparison
(a_j-h)/(n-j)>=(a_k-h)/(n-k) is precisely the original visibility predicate;
all collinear indexed sources are counted individually.

Literal independent generation through256:918 endpoint/trial rows (root included),
119442 source tests,10129256 original intermediate comparisons,576616 equalities;
all selected equalities and662 lower-trial exclusions, sum662,last3. There are
212 visible-source/trial cases with genuine intermediate ties; e.g. n4,h1,j2,k3
has both sides2. No ties may be dropped at trial heights. Complete literal fans
and actual hull evaluation matched on all918 trials. A separate small geometric
producer counted917 NONROOT trial rows; this is not an alternative horizon.

Every one of180580 SELECTED edges through61898 was additionally checked literally:
3512716 comparisons,zero selected-edge equalities,max absolute side20559280.
Positive-edge checks alone neither exclude nonedges nor establish leastness;
complete fan exclusion beyond256 rests on independent regeneration above.
Complete eligibility has33994 direct pairs +291692 two-step-only pairs =325686;
834344 relay-fan entries examined,largest neighborhood1726 at61898.

TWO DISTINCT saturated allocations were independently checked:
* supplied assignment:54004 units,37140 physical resources,16260 direct+37744
  relayed units,54193 distinct used edges,1260386 literal comparisons;
* independent Dinic:54004 units,37202 resources,13399 direct+40605 relayed,
  59991 used edges,1023552 literal comparisons.
All those used-edge comparisons had zero equalities. The Dinic aggregate solution
has41581 positive pairs;5 BFS calls,5479 reverse-arc units explicitly demonstrate
rerouting rather than online greedy. Exact demand saturation and physical-slot
uniqueness prove finite Hall independently of the solver's optimality theorem.
The original supplied checker restricted relay heights>=2; this loses ZERO pairs
on THIS history but is not the unrestricted definition on arbitrary terrain.

Preserved failures: the first independent flow checker exited1 after shadowing
its pathname with a `choose_path` tuple, then failing in sha256_file. The original
failed source/log remains; the corrected local name historical_path rerun exited0.
A packaging-only assertion incorrectly required byte equality of differently
ordered manifest JSON and log; parsed objects were equal, corrected check passed.
Neither was a terrain/certificate failure. The renamed uncalled old C++ main
emitted a return warning; its unused original diagnostics were NOT executed.
Historical final validation exited0,5.73s; none was rerun to decorate this ledger.
-/

/-- Strongest finite allocation target; finite history is the prescribed term,
not an arbitrary terrain or an underchoice counterexample word. -/
def Finite827410Allocation : Prop :=
  (spikesThrough 827410).card = 168771 ∧
  demandOf (spikesThrough 827410) = 729550 ∧
  partialSum 827410 = 2424781 ∧
  FeasibleThrough 827410 spikeDemand

/-- Explicit flow checkpoints. Rows N,spikes,demand=flow,total resource capacity.
These are data, not proofs of FeasibleThrough. -/
def extensionCheckpoints : List (List ℕ) :=
  [[61898,12573,54004,59115],
   [114392,23277,100192,108945],
   [114393,23278,100338,108945],
   [114649,23336,100554,109166],
   [129102,26275,113027,122973],
   [129103,26276,113381,122973],
   [129359,26353,113630,123152],
   [161850,32968,142140,154060],
   [161851,32969,142163,154060],
   [162107,33019,142376,154305],
   [342162,69703,300468,325737],
   [342163,69704,300832,325737],
   [342419,69781,301073,325913],
   [827153,168691,728940,786820],
   [827154,168692,729309,786820],
   [827410,168771,729550,786996]]

/-!
## N827410 and the distinct validation layers

Extension plan fixed ceiling1000000, at most16 checkpoints, solver900s/4GiB/
20million forward arcs before flow. Scout inspected ALL204044 spikes through1e6,
191471 after61898, and5841475 distinct spike-resource incidences. This exhausts
SINGLETON screening, not arbitrary Hall subsets. Selected: baseline61898; first
up to3 new strict records; earliest maximum singleton d/C after61898; earliest
maximum among heights>=100. Test each event's n-1,n,n+256 (clip), deduplicate/sort:
the16 rows above were fixed before flow, not chosen after a failing cut.

Five selected events (n,height,demand,complete-resources,complete-capacity):
114393,149,146,380,545 (max ratio among heights>=100);
129103,357,354,1696,2419 (first new record after61898:355);
161851,26,23,47,67 (max overall extension ratio23/67);
342163,367,364,2128,3027 (next record);
827154,372,369,2406,3419 (next record).
The three record events are ALL strict new records through1e6. Repeated local
low words around them are observations, not reset or canonical-reachability proofs.

STRONGEST network at827410:168771 spikes,D729550,C786996,margin57446,
S2424781;4803091 eligibility arcs,5500971 forward arcs total. All16 saturated;
previous residual networks were retained, old allocations not frozen. Final
assignment has729550 unit rows:175045 direct +554505 two-edge. Each physical
slot is globally unique. Since j<k<n on every relayed path (j<n direct), restricting
to demand endpoints<=m yields a feasible certificate for EVERY prefix m<=827410,
not only the16 solved checkpoints. No flow result is claimed at827411..1000000.

LAYER A: canonical generation. Optimized dyadic upper-hull/fixed-point generator
starts from a1=0, not an arbitrary prehistory or seeded continuation; produced
ALL heights/fans through1000000,sum2931483,2987394 queries. Old61898-row overlap
byte-identical. Independent NON-HULL exact generator separately regenerated
EVERY height and complete fan through100000:392524 height+fan entries,sum292524,
max355,298457 fixed-point queries,198457 updates. It also schema-checked1e6 rows.
Independent regeneration ENDS AT100000, not61898 (earlier provisional cutoff)
and NOT827410. The segment100001..1000000 relies on the audited optimized
algorithm and this actual historical run, not a second independent generator.
Literal every-trial/every-intermediate leastness ENDS AT256, even though independent
reverse generation excludes lower trials by a proved monotone interval reduction.

LAYER B: selected geometry/complete eligibility, not canonical origin. Independent
original selected geometry through512 reconstructed all fans and93 complete spike
supports:1406 pairs,capacity-sum2022,406215 predicate comparisons (early exit only
on a blocker),7443 equality comparisons. It does NOT extend literal leastness
from256 to512. For the five large singletons a separate linear reverse-slope
implementation rebuilt COMPLETE endpoint/relay fans and unions:1276 fan evaluations,
498528170 slope comparisons,6657 resource incidences, all identities/heights/caps
matched. This validates those singleton neighborhoods beyond100000, not independent
canonical trajectory generation there. Scout set reconstruction alone is weaker.

LAYER C: allocation and USED-edge geometry. Independent checker imports neither
matcher nor hull code. It checks exact demand saturation, legal zero-based physical
slots and GLOBAL uniqueness, root exclusion, strict time order, direct/relay fan
membership. It deduplicates and checks EVERY intermediate original cross-product
on EVERY used edge:809304 distinct edges,15196237 comparisons,zero equalities,
max side20559280,exit0,0.35s wall,RSS58932KiB. Used-edge checking alone is neither
complete-neighborhood checking (needed for deficiency or exact slack) nor leastness.
A feasible allocation needs only eligible used paths, demand saturation and capacity;
there is no need to infer missing edges from a path list to prove feasibility.

LAYER D: optimized algorithm/source arithmetic audit. At N<=1e6 indices/heights/
trials<=N, geometry products<=N^2, sums/differences<=2N^2, computed in signed128;
pre-cast signed64 differences safe. Dyadic roots partition the actual prefix.
Upper hull removes collinear interior SUPPORT representatives, but actual leaves
remain, so equality MUST descend; strictly failing support alone permits pruning.
For linear form A*a_j+B*j with A>0, adjacent differences have sign A*slope+B;
strictly decreasing hull slopes give UNIMODALITY, not numerical concavity by hull
list rank. Right-to-left leaf descent preserves each weak indexed record.
Monotone fixed-point jumps exclude all skipped lower trials; height<=n-1 does NOT
assert F_n(n-1)=n-1. Flow signed64 safe: INF=N^2+1,total demand<=N(N-1)/2;
20million forward-arc limit keeps adjacency indices in signed32. Audited Dinic
passed20000 small randomized graphs/40000 incremental phases/356685 arcs against
exhaustive cuts plus a forced reverse-rerouting fixture. Generic self-loops and
s=t are unsupported, but excluded by the production network's node partition.

## Checker defect and historical correction ledger

The INITIAL extension assignment checker used flattened fan slice
  offset[n] .. offset[n+1]
instead of CORRECT
  offset[n-1] .. offset[n]
for one-based fan label n. After fixing member(), the COMPLETE used-path/slot/
literal-edge checker was rerun successfully with precisely Layer C's coverage.
The initial failure log was OVERWRITTEN and is NOT preserved; neither initial
source/hash nor initial exit-status record survives. Do not present a perfectly
preserved or all-successful run history. This was validation code, not flow/generator
failure; only the corrected run is credited. A second CLI parser used report fields
[3],[4] (flow,capacity) as (demand,flow), got[(2,7),(4,7)] instead of[(2,2),(4,4)].
The preserved status1 log precedes correction to[2],[3]; corrected run exited0.
An empty-neighborhood synthetic fan fixture's solver exit10 was EXPECTED, not a
geometrically realized canonical counterexample. No actual-terrain flow failed,
no production cut was found or minimized. Import-inert comparator/checker reruns
passed. A prose concavity claim was corrected to the unimodality argument above;
no algorithm change is claimed for that correction.

The final extension handoff is a PACKAGING continuation, not a new experiment.
Final consistency check historical exit0 verified old-prefix bytes,16 checkpoint
identities/totals, assignment identity, complete handoffs and no failure-cut file.
Large file identities (not bundled as Lean proofs):
* terrain_extlane_01a175cf.tsv:1000000 rows,29125684 bytes;
* assignment_extlane_01a175cf.tsv:729550 rows +2 headers,15636428 bytes,SHA256
  9c1e23cc9fa5fd4a58f2645486c2e49bfba5430ffc9b9f2936b2065d6537f377.
Assignment schema is spike-label,resource-label,zero-based-slot,relay-label;
relay0 denotes DIRECT, never a root relay. All other labels are one based.
Generation/checking contract: regenerate a1=0 with original weak visibility,
prove all lower exclusions (literal or audited jumps), save COMPLETE sorted fans;
form each spike's direct union all relay fans, filter nonroot low sources and
DEDUPLICATE physical j; build integral residual flow with shared capacity3-a_j;
export one row per demand unit with a historical path; independent checker parses
all rows, recomputes demands/caps, verifies global slot uniqueness and path edges
by original signed cross-products at all intermediate indices. Deficient cuts
would additionally require COMPLETE neighborhoods, not just eligible used paths.
The full old scripts/manifests/commands are in the five handoffs; companion retained
checker validates the small bundled package and optional supplied certificates,
not a claim that this 15.6MB assignment was freshly regenerated or rechecked here.

## Limits and semantic classes

There is no universal or asymptotic inference from finite matchings/survival.
Canonical unrestricted ADT2 remains open; no canonical deficient set was found.
Arbitrary terrain supports, selected-equality histories, unit-lowering histories,
underchoice words, exact single-seed continuations and the prescribed root-zero
orbit are distinct classes. For example0,1,1,2,1,2,1,5 has selected selfcounts and
unit lowering but F8(0..5)=[2,2,3,3,5,5], so3 is a smaller fixed point than5.
Appending n-2 to root0 followed by ones gives an underchoice-class obstruction
with final leastness but lacks historical selected equality. These are NOT orbit
counterexamples. Exact seeded continuation from arbitrary H need not be reachable
in the canonical orbit; existing sufficiently-high-root replay is finite only.
The underchoice checker/words and stronger counterexamples live in the companion
A400000Words package, not in production recurrence definitions.

The remaining mathematical obstacle is a distinct-resource WEIGHTED UNION lower
bound for every canonical critical spike family, with root excluded and ALL
relay heights retained. Frontier uniqueness reduces path redundancy, not capacity
reuse. None of shape convexity, temporal interval minima, singleton slack, a stalled
peeling core, harmonic age budgets, or a finite global reroutable matching proves
that universal bound. The propositions in this file deliberately expose finite
verification targets; no fabricated proof hides that gap.
-/

end Candidates.A400000Research.ADT2Evidence
