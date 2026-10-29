/-
# ADT2 retention interface for A400000

This file retains the exact finite-incidence formulation, conditional reductions,
and audited finite witnesses developed for the proposed “ADT2” approach.  It is
an archive of definitions and named `Prop` obligations, not a proof of the open
Hall statement.  In particular, a declaration `def adtFoo : Prop := ...` only
records the proposition; elaboration of that definition does not prove it.

Indexing is zero based throughout.  Thus the mathematical/OEIS label `m` in the
audit is represented by Lean index `m - 1`.  A physical low source is counted
once even if several direct or relayed routes reach it.

Provenance: `/tmp/adt2_analytic_handoff_01a175cf.txt`, the coordinated A400000
audit handoffs, and the exact certificate artifacts named beside the witness
obligations below.  Status distinctions are recorded locally: generic algebraic
lemma awaiting formalization, conditional transfer, externally checked finite
certificate, open canonical obligation, or refuted mechanism.
-/
import Sorry.Combinatorics.A400000ResearchInterface

set_option autoImplicit false

namespace Candidates.A400000Research

open Candidates.A400000GreedyVisibility

/-! ## The literal canonical finite incidence model -/

/-- Demand events before cutoff `N`: all, and only, canonical terms strictly
above the baseline three.  `range N` makes the endpoint convention explicit. -/
noncomputable def adtDemandEvents (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun n => 3 < term n)

/-- Physical resources before cutoff `N`.  The root `0` is deliberately
excluded; every remaining source below height three occurs exactly once. -/
noncomputable def adtResources (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => 0 < j ∧ term j < 3)

/-- Excess demand of a high event.  It is positive on `adtDemandEvents`. -/
noncomputable def adtDemand (n : ℕ) : ℕ := term n - 3

/-- Shared capacity of a physical low source.  It is positive on
`adtResources`; the total definition intentionally uses natural subtraction. -/
noncomputable def adtCapacity (j : ℕ) : ℕ := 3 - term j

/-- Literal permitted route: one selected edge, or two selected edges through
an arbitrary historical relay.  There is no relay-height restriction, no
chosen-route multiplicity, and no transitive closure.  Since `selectedEdge`
contains its historical ordering, a witness `k` automatically lies strictly
between source `j` and observer `n`. -/
def adtDirectOrRelay (j n : ℕ) : Prop :=
  selectedEdge j n ∨ ∃ k : ℕ, selectedEdge j k ∧ selectedEdge k n

/-- Eligible low sources for one canonical event.  Filtering a `Finset`
deduplicates sources reached by several routes. -/
noncomputable def adtCanonicalSupport (N n : ℕ) : Finset ℕ := by
  classical
  exact (adtResources N).filter (fun j => adtDirectOrRelay j n)

/-- Full eligibility includes both finite carriers. -/
def adtCanonicalEligible (N j n : ℕ) : Prop :=
  j ∈ adtResources N ∧ n ∈ adtDemandEvents N ∧ adtDirectOrRelay j n

/-! ## Generic finite weighted incidence -/

/-- A finite weighted incidence instance.  Neighborhoods are `Finset`s, so a
resource is physical rather than a route copy.  Well-formedness and positivity
are separate hypotheses in order that algebraic identities remain maximally
general. -/
structure adtIncidence (Event Resource : Type*) [DecidableEq Event]
    [DecidableEq Resource] where
  adtEvents : Finset Event
  adtResourceSet : Finset Resource
  adtEventDemand : Event → ℕ
  adtResourceCapacity : Resource → ℕ
  adtEventSupport : Event → Finset Resource

/-- The canonical ADT2 instance at cutoff `N`. -/
noncomputable def adtCanonicalIncidence (N : ℕ) : adtIncidence ℕ ℕ := by
  classical
  exact
    { adtEvents := adtDemandEvents N
      adtResourceSet := adtResources N
      adtEventDemand := adtDemand
      adtResourceCapacity := adtCapacity
      adtEventSupport := adtCanonicalSupport N }

/-- Well-formed positive incidence.  Positivity is load-bearing in strict
maximizer and minimal-deficiency arguments. -/
def adtWellFormed {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource) : Prop :=
  (∀ e ∈ I.adtEvents, I.adtEventSupport e ⊆ I.adtResourceSet) ∧
  (∀ e ∈ I.adtEvents, 0 < I.adtEventDemand e) ∧
  ∀ r ∈ I.adtResourceSet, 0 < I.adtResourceCapacity r

/-- Deduplicated union of all physical resources available to `T`. -/
def adtNeighborhood {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (T : Finset Event) : Finset Resource :=
  T.biUnion I.adtEventSupport

/-- Total event demand. -/
def adtDemandTotal {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (T : Finset Event) : ℕ :=
  ∑ e ∈ T, I.adtEventDemand e

/-- Total capacity of a set of physical resources. -/
def adtCapacityTotal {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (R : Finset Resource) : ℕ :=
  ∑ r ∈ R, I.adtResourceCapacity r

/-- Signed deficiency `d(T)-c(N(T))`.  Casting before subtraction prevents the
truncated-natural-subtraction error that invalidates several naive versions. -/
def adtDeficiency {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (T : Finset Event) : ℤ :=
  (adtDemandTotal I T : ℤ) - (adtCapacityTotal I (adtNeighborhood I T) : ℤ)

/-- Hall means every finite subfamily of the event carrier, not merely every
prefix, singleton, interval, or connected family, has enough union capacity. -/
def adtHallOn {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (H : Finset Event) : Prop :=
  ∀ T : Finset Event, T ⊆ H →
    adtDemandTotal I T ≤ adtCapacityTotal I (adtNeighborhood I T)

/-- Hall on the full event carrier. -/
def adtHall {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource) : Prop :=
  adtHallOn I I.adtEvents

/-- A global nonnegative integral allocation.  A positive entry must have
eligible support; every event is saturated; and each physical resource has one
shared capacity across all observers.  Routes are not allocation coordinates. -/
def adtIsAllocation {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (x : Resource → Event → ℕ) : Prop :=
  (∀ r e, 0 < x r e →
      r ∈ I.adtResourceSet ∧ e ∈ I.adtEvents ∧ r ∈ I.adtEventSupport e) ∧
  (∀ e ∈ I.adtEvents,
      (∑ r ∈ I.adtResourceSet, x r e) = I.adtEventDemand e) ∧
  ∀ r ∈ I.adtResourceSet,
      (∑ e ∈ I.adtEvents, x r e) ≤ I.adtResourceCapacity r

/-- Existence of a globally shared integral allocation. -/
def adtHasAllocation {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource) : Prop :=
  ∃ x : Resource → Event → ℕ, adtIsAllocation I x

/-- A capacity-feasible partial integral flow; unlike a full allocation its event
rows need only be bounded by demand. -/
def adtIsPartialAllocation {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (x : Resource → Event → ℕ) : Prop :=
  (∀ r e, 0 < x r e →
      r ∈ I.adtResourceSet ∧ e ∈ I.adtEvents ∧ r ∈ I.adtEventSupport e) ∧
  (∀ e ∈ I.adtEvents,
      (∑ r ∈ I.adtResourceSet, x r e) ≤ I.adtEventDemand e) ∧
  ∀ r ∈ I.adtResourceSet,
      (∑ e ∈ I.adtEvents, x r e) ≤ I.adtResourceCapacity r

/-- Total load routed by a partial allocation. -/
def adtRoutedLoad {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (x : Resource → Event → ℕ) : ℕ :=
  ∑ e ∈ I.adtEvents, ∑ r ∈ I.adtResourceSet, x r e

/-- A maximum partial integral allocation. -/
def adtIsMaximumPartialAllocation {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (x : Resource → Event → ℕ) : Prop :=
  adtIsPartialAllocation I x ∧
  ∀ y, adtIsPartialAllocation I y → adtRoutedLoad I y ≤ adtRoutedLoad I x

/-- Max-flow/min-cut deficiency formula.  Status: standard integral-network
proof awaiting formalization.  Use arcs `s→e` of demand, eligible `e→r` arcs
of capacity `D+1`, and `r→t` arcs of source capacity.  Every minimum cut
normalizes to `T,N(T)`, of capacity `D-δ(T)`, so a maximum integral routed
load is `D-max δ`.  Relays are not network vertices or resource copies. -/
def adtMaxFlowDeficiencyFormula : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource), adtWellFormed I →
    ∀ X, (X ⊆ I.adtEvents ∧ ∀ Y, Y ⊆ I.adtEvents →
        adtDeficiency I Y ≤ adtDeficiency I X) →
      ∀ x, adtIsMaximumPartialAllocation I x →
        adtRoutedLoad I x =
          adtDemandTotal I I.adtEvents - Int.toNat (adtDeficiency I X)

/-- Generic integral max-flow/Hall bridge.  Status: complete standard prose
argument, retained as a proof obligation.  Build the network
`s → event → source → t`, put demand/capacity on the outer arcs and
`D+1` on eligible middle arcs.  Normalize each finite cut to `T,N(T)`; its
capacity is `D-δ(T)`.  Integral max flow then gives an allocation. -/
def adtHallAllocationEquivalence : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource),
    adtWellFormed I → (adtHall I ↔ adtHasAllocation I)

/-! ## Signed aggregate identity and the open canonical bridge -/

/-- Exact baseline decomposition.  Status: elementary algebra awaiting Lean
formalization.  For `N>0`, root `0` contributes zero and is excluded; every
other term contributes `term j - 3`, `0`, or `-(3-term j)` according as it is
above, at, or below three. -/
def adtCanonicalAggregateIdentity : Prop :=
  ∀ N : ℕ, 0 < N →
    (partialSum N : ℤ) - 3 * ((N : ℤ) - 1) =
      (adtDemandTotal (adtCanonicalIncidence N) (adtDemandEvents N) : ℤ) -
        (adtCapacityTotal (adtCanonicalIncidence N) (adtResources N) : ℤ)

/-- Hall-to-budget bridge.  Status: conditional, not a canonical Hall proof.
Apply Hall to the entire demand set, enlarge its deduplicated neighborhood to
all low resources, and substitute `adtCanonicalAggregateIdentity`. -/
def adtHallImpliesAggregateBudget : Prop :=
  ∀ N : ℕ, 0 < N → adtHall (adtCanonicalIncidence N) →
    (partialSum N : ℤ) ≤ 3 * ((N : ℤ) - 1)

/-- Allocation-to-budget bridge.  Status: conditional.  Sum event saturation,
swap the finite sums, use each source bound once, then use the aggregate
identity.  This is not an online allocation assertion. -/
def adtAllocationImpliesAggregateBudget : Prop :=
  ∀ N : ℕ, 0 < N → adtHasAllocation (adtCanonicalIncidence N) →
    (partialSum N : ℤ) ≤ 3 * ((N : ℤ) - 1)

/-- The actual unproved ADT2 target.  It quantifies all cutoffs and all event
subsets through `adtHall`; none of the later conditional shape reductions is
silently included. -/
def adtCanonicalHallConjecture : Prop :=
  ∀ N : ℕ, adtHall (adtCanonicalIncidence N)

/-- Equivalent allocation-shaped open target, conditional on formalizing the
generic Hall/allocation bridge. -/
def adtCanonicalAllocationConjecture : Prop :=
  ∀ N : ℕ, adtHasAllocation (adtCanonicalIncidence N)

/-! ## Uncrossing, closure, and maximum deficiency -/

/-- Exact correction set in the deficiency uncrossing identity. -/
def adtUncrossingCorrection {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (T U : Finset Event) : Finset Resource :=
  (adtNeighborhood I T ∩ adtNeighborhood I U) \
    adtNeighborhood I (T ∩ U)

/-- Exact weighted identity.  Status: proved on paper by resource-wise
indicators, awaiting formalization:
`δ(T∪U)+δ(T∩U)-δ(T)-δ(U)` is precisely the capacity of resources appearing on
both sides but not in the intersection neighborhood.  The sign is positive,
so deficiency is supermodular, not submodular. -/
def adtUncrossingIdentity : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource) (T U : Finset Event),
    adtDeficiency I (T ∪ U) + adtDeficiency I (T ∩ U) -
        adtDeficiency I T - adtDeficiency I U =
      (adtCapacityTotal I (adtUncrossingCorrection I T U) : ℤ)

/-- Supermodularity with the correct inequality direction. -/
def adtDeficiencySupermodular : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource) (T U : Finset Event),
    adtDeficiency I T + adtDeficiency I U ≤
      adtDeficiency I (T ∪ U) + adtDeficiency I (T ∩ U)

/-- A deficiency maximizer among all subsets of the finite event carrier. -/
def adtIsMaximizer {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (X : Finset Event) : Prop :=
  X ⊆ I.adtEvents ∧ ∀ Y : Finset Event, Y ⊆ I.adtEvents →
    adtDeficiency I Y ≤ adtDeficiency I X

/-- The unique smallest maximizer specification. -/
def adtIsSmallestMaximizer {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (K : Finset Event) : Prop :=
  adtIsMaximizer I K ∧ ∀ X, adtIsMaximizer I X → K ⊆ X

/-- The unique largest maximizer specification. -/
def adtIsLargestMaximizer {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (L : Finset Event) : Prop :=
  adtIsMaximizer I L ∧ ∀ X, adtIsMaximizer I X → X ⊆ L

/-- Maximizer lattice package.  Status: direct consequence of exact
uncrossing.  Maximizers are closed under union and intersection.  Under
positive capacities their intersection has exactly the intersection of their
neighborhoods.  Consequently unique smallest and largest maximizers exist. -/
def adtMaximizerLattice : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource), adtWellFormed I →
    (∀ X Y, adtIsMaximizer I X → adtIsMaximizer I Y →
      adtIsMaximizer I (X ∪ Y) ∧ adtIsMaximizer I (X ∩ Y) ∧
      adtNeighborhood I (X ∩ Y) = adtNeighborhood I X ∩ adtNeighborhood I Y) ∧
    (∃ K, adtIsSmallestMaximizer I K) ∧
    ∃ L, adtIsLargestMaximizer I L

/-- Zero/positive maximum-deficiency dichotomy.  The empty set has deficiency
zero.  Hence the smallest maximizer is empty exactly when the maximum is zero;
a positive maximum forces it nonempty.  Status: finite-lattice consequence. -/
def adtSmallestMaximizerZeroCase : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource), adtWellFormed I →
    ∀ K, adtIsSmallestMaximizer I K →
      (K = ∅ ↔ adtDeficiency I K = 0) ∧
      (0 < adtDeficiency I K → K.Nonempty)

/-- Neighborhood closure: add every event whose whole support was already in
the union. -/
def adtNeighborhoodClosure {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (T : Finset Event) : Finset Event :=
  I.adtEvents.filter (fun e => I.adtEventSupport e ⊆ adtNeighborhood I T)

/-- Closure package.  Status: elementary finite-set proof awaiting
formalization.  Closure is extensive on event subsets, monotone and idempotent,
preserves the neighborhood, and increases deficiency by exactly the demand of
new events.  Positive-demand maximizers are therefore closed. -/
def adtNeighborhoodClosureProperties : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource), adtWellFormed I →
    (∀ T, T ⊆ I.adtEvents →
      T ⊆ adtNeighborhoodClosure I T ∧
      adtNeighborhood I (adtNeighborhoodClosure I T) = adtNeighborhood I T ∧
      adtDeficiency I (adtNeighborhoodClosure I T) = adtDeficiency I T +
        (adtDemandTotal I (adtNeighborhoodClosure I T \ T) : ℤ)) ∧
    (∀ T U, T ⊆ U →
      adtNeighborhoodClosure I T ⊆ adtNeighborhoodClosure I U) ∧
    (∀ T, adtNeighborhoodClosure I (adtNeighborhoodClosure I T) =
      adtNeighborhoodClosure I T) ∧
    ∀ X, adtIsMaximizer I X → adtNeighborhoodClosure I X = X

/-! ## Critical reductions and minimal deficient sets -/

/-- Resources lost on removing `A` from `X`. -/
def adtResourcesLost {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (X A : Finset Event) : Finset Resource :=
  adtNeighborhood I X \ adtNeighborhood I (X \ A)

/-- New resources brought by adding `B` to `X`. -/
def adtResourcesGained {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (X B : Finset Event) : Finset Resource :=
  adtNeighborhood I B \ adtNeighborhood I X

/-- Inclusion-minimal positive deficiency; this is not the same object as the
smallest maximum-deficiency set. -/
def adtIsMinimalDeficient {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (Q : Finset Event) : Prop :=
  Q ⊆ I.adtEvents ∧ 0 < adtDeficiency I Q ∧
    ∀ A : Finset Event, A ⊂ Q → adtDeficiency I A ≤ 0

/-- Event-side incidence connectedness: every nontrivial partition of `Q` has
a resource used by both sides.  Singleton sets satisfy it vacuously. -/
def adtIncidenceConnected {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (Q : Finset Event) : Prop :=
  Q.Nonempty ∧ ∀ A : Finset Event, A ⊂ Q → A.Nonempty →
    (adtNeighborhood I A ∩ adtNeighborhood I (Q \ A)).Nonempty

/-- Critical-set package.  Status: complete prose derivation awaiting Lean.
For minimal deficient `Q`, every nonempty `A⊆Q` satisfies
`c(N(Q)\N(Q\A)) ≤ d(A)-δ(Q)` in signed arithmetic.  Taking a component gives
connectedness; taking a singleton bounds the positive deficiency by each event
demand.  No claim that `Q` maximizes deficiency is made. -/
def adtMinimalDeficientProperties : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource), adtWellFormed I →
    ∀ Q, adtIsMinimalDeficient I Q →
      adtIncidenceConnected I Q ∧
      (∀ A : Finset Event, A.Nonempty → A ⊆ Q →
        (adtCapacityTotal I (adtResourcesLost I Q A) : ℤ) ≤
          (adtDemandTotal I A : ℤ) - adtDeficiency I Q) ∧
      ∀ e ∈ Q, adtDeficiency I Q ≤ (I.adtEventDemand e : ℤ)

/-- Removal/addition inequalities at a maximizer.  Smallest-maximizer removals
and largest-maximizer additions are strict when nonempty.  Conversely, the
full families of removal and addition inequalities certify maximality;
singleton tests alone do not.  Status: algebraic conditional package. -/
def adtMaximizerCriticalInequalities : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource), adtWellFormed I →
    (∀ X, adtIsMaximizer I X →
      (∀ A, A ⊆ X →
        adtCapacityTotal I (adtResourcesLost I X A) ≤ adtDemandTotal I A) ∧
      ∀ B, B ⊆ I.adtEvents \ X →
        adtDemandTotal I B ≤ adtCapacityTotal I (adtResourcesGained I X B)) ∧
    (∀ K, adtIsSmallestMaximizer I K →
      ∀ A, A.Nonempty → A ⊆ K →
        adtCapacityTotal I (adtResourcesLost I K A) < adtDemandTotal I A) ∧
    (∀ L, adtIsLargestMaximizer I L →
      ∀ B, B.Nonempty → B ⊆ I.adtEvents \ L →
        adtDemandTotal I B < adtCapacityTotal I (adtResourcesGained I L B)) ∧
    ∀ X, X ⊆ I.adtEvents →
      (∀ A, A ⊆ X →
        adtCapacityTotal I (adtResourcesLost I X A) ≤ adtDemandTotal I A) →
      (∀ B, B ⊆ I.adtEvents \ X →
        adtDemandTotal I B ≤ adtCapacityTotal I (adtResourcesGained I X B)) →
      adtIsMaximizer I X

/-- Additivity over incidence components.  This is the legitimate connected
reduction: a partition with pairwise disjoint *actual* resource unions has
additive deficiency.  Interval hulls may have holes and may not replace those
actual unions in capacity estimates. -/
def adtComponentAdditivity : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource) (A B : Finset Event),
    Disjoint A B → Disjoint (adtNeighborhood I A) (adtNeighborhood I B) →
      adtDeficiency I (A ∪ B) = adtDeficiency I A + adtDeficiency I B

/-! ## Frozen private-capacity peeling -/

/-- Private resources of `e` relative to the current family `S`; the incidence
instance is frozen, so terrain, relays, and supports are never recomputed. -/
def adtPrivateResources {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (S : Finset Event) (e : Event) : Finset Resource :=
  I.adtEventSupport e \ adtNeighborhood I (S.erase e)

/-- An event is peelable when its currently private capacity funds its entire
demand. -/
def adtPeelable {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (S : Finset Event) (e : Event) : Prop :=
  e ∈ S ∧ I.adtEventDemand e ≤ adtCapacityTotal I (adtPrivateResources I S e)

/-- One sequential frozen peeling step. -/
def adtPeelStep {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (S T : Finset Event) : Prop :=
  ∃ e, adtPeelable I S e ∧ T = S.erase e

/-- Terminal all-unexposed core condition. -/
def adtIsUnexposedCore {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (K : Finset Event) : Prop :=
  ∀ e ∈ K, adtCapacityTotal I (adtPrivateResources I K e) < I.adtEventDemand e

/-- Reachable terminal result of sequential peeling. -/
def adtIsPeelingTerminal {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (S K : Finset Event) : Prop :=
  Relation.ReflTransGen (adtPeelStep I) S K ∧ adtIsUnexposedCore I K

/-- One-step deficiency identity and safety.  Status: exact prose proof.  If
`e` peels from `S`, every deficient witness containing `e` can remove it
without decreasing deficiency; equivalently Hall on the remainder implies
Hall on the former family. -/
def adtPeelingStepSafety : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource) (S T : Finset Event),
    adtPeelStep I S T →
      (adtDeficiency I S ≤ adtDeficiency I T) ∧
      (adtHallOn I T → adtHallOn I S)

/-- Finite termination and greatest-core theorem.  Status: complete monotonicity
argument awaiting Lean.  Private resource sets grow as the family shrinks; at
most `|S|` removals occur.  The terminal result is independent of order and is
the unique greatest subfamily `K⊆S` whose members all remain unexposed. -/
def adtPeelingGreatestCore : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource) (S : Finset Event),
    ∃ K, adtIsPeelingTerminal I S K ∧ K ⊆ S ∧
      ∀ Q, Q ⊆ S → adtIsUnexposedCore I Q → Q ⊆ K

/-- Consequences that do hold: an empty terminal core certifies Hall by reverse
allocation, and every inclusion-minimal deficient family survives inside the
terminal core.  A nonempty core need not itself be deficient. -/
def adtPeelingConsequences : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource) (S K Q : Finset Event),
    adtIsPeelingTerminal I S K →
      (K = ∅ → adtHallOn I S) ∧
      (adtIsMinimalDeficient I Q → Q ⊆ S → Q ⊆ K)

/-! ## Honest conditional shape transfers -/

/-- `S` is a nonempty interval in the order induced by ambient resources `R`.
Only ambient resources between its endpoints are required to occur. -/
def adtConvexIn (R S : Finset ℕ) : Prop :=
  S.Nonempty ∧ S ⊆ R ∧
    ∀ a ∈ S, ∀ b ∈ R, ∀ c ∈ S, a ≤ b → b ≤ c → b ∈ S

/-- Events whose complete actual support is contained in `R`. -/
def adtEventsInside {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource)
    (R : Finset Resource) : Finset Event :=
  I.adtEvents.filter (fun e => I.adtEventSupport e ⊆ R)

/-- Conditional convex-neighborhood reduction.  Status: valid conditional
proof by overlap components, but its shape premise is refuted for canonical
ADT2 below.  If every nonempty actual support is an interval in resource order
(and positive-demand empty supports are excluded), Hall is equivalent to the
budget for events completely contained in every resource interval. -/
def adtConvexHallReduction : Prop :=
  ∀ (I : adtIncidence ℕ ℕ), adtWellFormed I →
    (∀ e ∈ I.adtEvents, adtConvexIn I.adtResourceSet (I.adtEventSupport e)) →
    (adtHall I ↔ ∀ R : Finset ℕ, adtConvexIn I.adtResourceSet R →
      adtDemandTotal I (adtEventsInside I R) ≤ adtCapacityTotal I R)

/-- A family of actual supports is laminar; equal supports are allowed. -/
def adtLaminarSupports {Event Resource : Type*} [DecidableEq Event]
    [DecidableEq Resource] (I : adtIncidence Event Resource) : Prop :=
  ∀ e ∈ I.adtEvents, ∀ f ∈ I.adtEvents,
    I.adtEventSupport e ⊆ I.adtEventSupport f ∨
    I.adtEventSupport f ⊆ I.adtEventSupport e ∨
    Disjoint (I.adtEventSupport e) (I.adtEventSupport f)

/-- Conditional laminar reduction.  Status: valid conditional bottom-up proof,
but canonical supports are not laminar.  Group equal supports and check, for
each occurring nonempty support `S`, the total demand of all events with
support contained in `S` against `c(S)`; disjoint maximal supports then
separate. -/
def adtLaminarHallReduction : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource), adtWellFormed I →
    adtLaminarSupports I →
    (adtHall I ↔ ∀ e ∈ I.adtEvents,
      adtDemandTotal I (adtEventsInside I (I.adtEventSupport e)) ≤
        adtCapacityTotal I (I.adtEventSupport e))

/-- Finite packet data proposed for splitting event demand before allocation. -/
structure adtPacketModel (Event Resource Packet : Type*) [DecidableEq Event]
    [DecidableEq Resource] [DecidableEq Packet] where
  adtPacketIncidence : adtIncidence Event Resource
  adtPackets : Finset Packet
  adtPacketOwner : Packet → Event
  adtPacketLoad : Packet → ℕ
  adtPacketSupport : Packet → Finset Resource

/-- Exact hypotheses under which a packet argument is legitimate: packets
belong to events, their loads saturate each demand exactly, positive packets
have nonempty eligible support, packet supports are laminar, and every
occurring support pays all descendant packet loads.  The event demand is
attached once, not once per resource or route. -/
def adtPacketHypotheses {Event Resource Packet : Type*} [DecidableEq Event]
    [DecidableEq Resource] [DecidableEq Packet]
    (P : adtPacketModel Event Resource Packet) : Prop :=
  adtWellFormed P.adtPacketIncidence ∧
  (∀ p ∈ P.adtPackets,
    P.adtPacketOwner p ∈ P.adtPacketIncidence.adtEvents ∧
    P.adtPacketSupport p ⊆
      P.adtPacketIncidence.adtEventSupport (P.adtPacketOwner p) ∧
    (0 < P.adtPacketLoad p → (P.adtPacketSupport p).Nonempty)) ∧
  (∀ e ∈ P.adtPacketIncidence.adtEvents,
    (∑ p ∈ P.adtPackets.filter (fun p => P.adtPacketOwner p = e),
      P.adtPacketLoad p) = P.adtPacketIncidence.adtEventDemand e) ∧
  (∀ p ∈ P.adtPackets, ∀ q ∈ P.adtPackets,
    P.adtPacketSupport p ⊆ P.adtPacketSupport q ∨
    P.adtPacketSupport q ⊆ P.adtPacketSupport p ∨
    Disjoint (P.adtPacketSupport p) (P.adtPacketSupport q)) ∧
  ∀ p ∈ P.adtPackets,
    (∑ q ∈ P.adtPackets.filter
      (fun q => P.adtPacketSupport q ⊆ P.adtPacketSupport p),
      P.adtPacketLoad q) ≤
      adtCapacityTotal P.adtPacketIncidence (P.adtPacketSupport p)

/-- Conditional packet transfer.  Status: valid finite bottom-up allocation
argument under the preceding independent structural and numeric hypotheses.
It is not a definition of hidden reserves and does not claim canonical packets
satisfy them. -/
def adtPacketAllocationBridge : Prop :=
  ∀ (Event Resource Packet : Type*) (_ : DecidableEq Event)
      (_ : DecidableEq Resource) (_ : DecidableEq Packet)
      (P : adtPacketModel Event Resource Packet),
    adtPacketHypotheses P → adtHasAllocation P.adtPacketIncidence

/-! ## Exact small canonical witnesses refuting shape premises -/

/-- Exact canonical prefix used by the small support audit.  This is the
zero-based list `term 0` through `term 23`; numerically it is unchanged from
the handoff's one-based sequence-value display. -/
def adtExpectedPrefix24 : List ℕ :=
  [0, 1, 1, 2, 1, 2, 1, 3, 1, 2, 1, 3,
   1, 2, 1, 10, 1, 2, 2, 3, 1, 3, 1, 4]

/-- Audited support for mathematical observer 16 (Lean index 15). -/
def adtExpectedSupport15 : Finset ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14].toFinset

/-- Audited support for mathematical observer 24 (Lean index 23). -/
def adtExpectedSupport23 : Finset ℕ :=
  [1, 3, 5, 8, 9, 12, 13, 14, 17, 18, 20, 22].toFinset

/-- Exact canonical-support certificate through mathematical term 24.  Status:
externally checked by literal all-lower-trial regeneration, not proved in the
kernel here.  The equalities make provenance auditable; `1,3∈E(23)` but
`2∉E(23)` refutes convexity.  The two supports overlap at `1`, while `2` is
exclusive to the first and `17` to the second, refuting laminarity.  Their
actual union omits low source `16` between `14` and `17`, so an interval hull
would overcount capacity.

One-based source data were
`E16={2,3,4,5,6,7,9,10,11,13,14,15}` and
`E24={2,4,6,9,10,13,14,15,18,19,21,23}`. -/
def adtCanonicalShapeCounterexample : Prop :=
  prefixTerms 24 = adtExpectedPrefix24 ∧
  adtCanonicalSupport 24 15 = adtExpectedSupport15 ∧
  adtCanonicalSupport 24 23 = adtExpectedSupport23 ∧
  1 ∈ adtExpectedSupport23 ∧ 3 ∈ adtExpectedSupport23 ∧
  2 ∉ adtExpectedSupport23 ∧
  1 ∈ adtExpectedSupport15 ∩ adtExpectedSupport23 ∧
  2 ∈ adtExpectedSupport15 \ adtExpectedSupport23 ∧
  17 ∈ adtExpectedSupport23 \ adtExpectedSupport15 ∧
  16 ∉ adtExpectedSupport15 ∪ adtExpectedSupport23

/-- Two audited historical packet supports, shifted to zero-based indices. -/
def adtPacketSupport15 : Finset ℕ := [2, 3].toFinset

def adtPacketSupport23 : Finset ℕ :=
  [1, 3, 5, 8, 9, 12, 13, 14].toFinset

/-- Packet convexity/laminarity also fails: the supports cross at `3`, with
exclusive points `2` and `1`, and the larger packet has holes.  Status:
externally checked exact small certificate from audit §9. -/
def adtPacketShapeCounterexample : Prop :=
  selectedEdge 1 15 ∧ selectedEdge 3 15 ∧
  (∀ u, 1 < u → u < 3 → ¬ selectedEdge u 15) ∧
  selectedEdge 15 23 ∧ (∀ u, u < 15 → ¬ selectedEdge u 23) ∧
  (∀ j, j ∈ adtPacketSupport15 ↔
    j ∈ adtResources 24 ∧ (j = 3 ∨ (1 < j ∧ selectedEdge j 3))) ∧
  (∀ j, j ∈ adtPacketSupport23 ↔
    j ∈ adtResources 24 ∧ (j = 15 ∨ (0 < j ∧ selectedEdge j 15))) ∧
  3 ∈ adtPacketSupport15 ∩ adtPacketSupport23 ∧
  2 ∈ adtPacketSupport15 \ adtPacketSupport23 ∧
  1 ∈ adtPacketSupport23 \ adtPacketSupport15 ∧
  1 ∈ adtPacketSupport23 ∧ 3 ∈ adtPacketSupport23 ∧
  2 ∉ adtPacketSupport23

/-! ## Peeling failure and further audited limitations -/

/-- Seven-event stalled core, translated from one-based labels
`{43,48,91,96,104,107,112}`. -/
def adtSevenEventCore : Finset ℕ :=
  [42, 47, 90, 95, 103, 106, 111].toFinset

/-- Exact demand table in increasing event order. -/
def adtSevenEventDemands : List ℕ := [1, 8, 1, 7, 1, 1, 16]

/-- Exact private-capacity table in increasing event order. -/
def adtSevenEventPrivateCapacities : List ℕ := [0, 5, 0, 4, 0, 0, 15]

/-- Decisive seven-event certificate.  Status: external exhaustive finite
certificate `/tmp/adt2_private_peeling_literal_01a175cf.json`, generated with
all lower trials and literal direct-or-any-relay supports through index 111.
The core demand is 35 and union capacity is 83; all `2^7=128` subsets satisfy
Hall, but every event has private capacity below its own demand, so peeling
stalls immediately.  Every single-event deletion subsequently fully peels.
Thus a nonempty greatest core need not be deficient, and progress cannot be
inferred merely from large total slack. -/
def adtSevenEventPeelingFailure : Prop :=
  adtDemand 42 = 1 ∧ adtDemand 47 = 8 ∧ adtDemand 90 = 1 ∧
  adtDemand 95 = 7 ∧ adtDemand 103 = 1 ∧ adtDemand 106 = 1 ∧
  adtDemand 111 = 16 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtPrivateResources (adtCanonicalIncidence 112) adtSevenEventCore 42) = 0 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtPrivateResources (adtCanonicalIncidence 112) adtSevenEventCore 47) = 5 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtPrivateResources (adtCanonicalIncidence 112) adtSevenEventCore 90) = 0 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtPrivateResources (adtCanonicalIncidence 112) adtSevenEventCore 95) = 4 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtPrivateResources (adtCanonicalIncidence 112) adtSevenEventCore 103) = 0 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtPrivateResources (adtCanonicalIncidence 112) adtSevenEventCore 106) = 0 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtPrivateResources (adtCanonicalIncidence 112) adtSevenEventCore 111) = 15 ∧
  adtDemandTotal (adtCanonicalIncidence 112) adtSevenEventCore = 35 ∧
  adtCapacityTotal (adtCanonicalIncidence 112)
      (adtNeighborhood (adtCanonicalIncidence 112) adtSevenEventCore) = 83 ∧
  adtHallOn (adtCanonicalIncidence 112) adtSevenEventCore ∧
  adtIsUnexposedCore (adtCanonicalIncidence 112) adtSevenEventCore ∧
  ∀ e ∈ adtSevenEventCore,
    ∃ K, adtIsPeelingTerminal (adtCanonicalIncidence 112)
      (adtSevenEventCore.erase e) K ∧ K = ∅

/-- A two-component generic witness separating “smallest maximizer” from
“minimal deficient”.  Each of two independent events has demand 2 and its own
resource of capacity 1. -/
def adtDisconnectedPairIncidence : adtIncidence (Fin 2) (Fin 2) :=
  { adtEvents := Finset.univ
    adtResourceSet := Finset.univ
    adtEventDemand := fun _ => 2
    adtResourceCapacity := fun _ => 1
    adtEventSupport := fun e => {e} }

/-- Exact distinction witness.  Status: finite arithmetic obligation.  The full
set is the smallest maximizer with deficiency 2 and is disconnected; each
singleton is instead inclusion-minimal deficient with deficiency 1.  Therefore
connectivity of minimal deficient sets must not be transferred to the smallest
maximizer. -/
def adtSmallestMaximizerDisconnectedWitness : Prop :=
  adtIsSmallestMaximizer adtDisconnectedPairIncidence Finset.univ ∧
  adtDeficiency adtDisconnectedPairIncidence Finset.univ = 2 ∧
  ¬ adtIncidenceConnected adtDisconnectedPairIncidence Finset.univ ∧
  (∀ e : Fin 2, adtIsMinimalDeficient adtDisconnectedPairIncidence {e}) ∧
  0 < adtDeficiency adtDisconnectedPairIncidence ({0} : Finset (Fin 2)) ∧
  0 < adtDeficiency adtDisconnectedPairIncidence ({1} : Finset (Fin 2)) ∧
  adtDeficiency adtDisconnectedPairIncidence
      (({0} : Finset (Fin 2)) ∩ {1}) ≤ 0

/-- A literal consecutive fan gap with two ACTUAL visible boundary sources. -/
def adtActualFanGap (n p k : ℕ) : Prop :=
  selectedEdge p n ∧ selectedEdge k n ∧ p < k ∧
    ∀ u, p < u → u < k → ¬ selectedEdge u n

/-- Exact historical gap crossings, in zero-based coordinates.  The intervals
correspond to one-based gaps `(679,716]` at observer 732 and `(703,764]` at
observer 1246; the strict endpoint interleaving survives the shift.  Status:
external literal certificate
`/tmp/adt2_actual_gap_crossing_certificate_01a175cf.json`.  It refutes a
universal disjoint-or-nested fan-gap premise. -/
def adtHistoricalGapCrossingWitness : Prop :=
  adtActualFanGap 731 678 715 ∧
  adtActualFanGap 1245 702 763 ∧
  (678 : ℕ) < 702 ∧ 702 < 715 ∧ 715 < 763 ∧
  selectedEdge 135 143 ∧
  (∀ u, u < 135 → ¬ selectedEdge u 143) ∧
  adtActualFanGap 164 111 148 ∧
  (0 : ℕ) < 111 ∧ 111 < 135 ∧ 135 < 148

/-- Empty-packet obstruction at mathematical observer 1246 (Lean index 1245).
Status: external exact endpoint certificate.  Its selected height is 111 and
excess demand is 108, but only 97 of the 111 historical packets are nonempty
(14 are empty).  Even granting three unpaid demand units, a rule assigning at
most one unit per nonempty packet reaches at most 100, not 108.  The artifact
is `/tmp/adt2_empty_packet_certificate_01a175cf.json`; history generation was
independently checked, while the full all-lower-trial literal check was only
through 256 and the endpoint used all 112 trials. -/
def adtEmptyPacketUnitRuleFailure : Prop :=
  term 1245 = 111 ∧ adtDemand 1245 = 108 ∧
  97 + 14 = 111 ∧ 97 + 3 < 108 ∧
  term 1163 = 2 ∧ term 1164 = 3 ∧
  term 1165 = 2 ∧ term 1166 = 3 ∧
  term 1187 = 2 ∧ term 1188 = 3 ∧
  term 1200 = 2 ∧ term 1201 = 3

/-- Naive deletion does not preserve the greedy history.  In one-based form,
delete index 2 from `[0,1,1,2]`; the retained heights are `[0,1,2]`, and the
trial counts at heights `0,1,2` are `[1,1,2]`.  Height 2 remains fixed but the
smaller height 1 is also fixed, violating leastness even after coordinate
compression.  Status: exact small external check. -/
def adtDeletionLeastnessFailure : Prop :=
  count [0, 1] 0 = 1 ∧ count [0, 1] 1 = 1 ∧ count [0, 1] 2 = 2

/-- Direct-only and relay-height restrictions produce genuine cuts but do not
refute literal ADT2.  One-based observer 48 has height 11, demand 8, direct low
sources `{34,44,45,46,47}` of heights `[2,1,2,2,1]` and capacity 7.  At the
larger certificates, relay-height-at-least-4 demand/capacity is `876/853` at
1246 and relay-height-at-least-3 is `1108/1104` at 4045.  Since literal ADT2
permits every relay height, these are only refutations of restricted variants. -/
def adtRestrictedRelayFailures : Prop :=
  term 47 = 11 ∧ adtDemand 47 = 8 ∧
  term 33 = 2 ∧ term 43 = 1 ∧ term 44 = 2 ∧
  term 45 = 2 ∧ term 46 = 1 ∧
  adtCapacity 33 + adtCapacity 43 + adtCapacity 44 +
      adtCapacity 45 + adtCapacity 46 = 7 ∧
  (8 : ℕ) > 7 ∧ (876 : ℕ) > 853 ∧ (1108 : ℕ) > 1104

/-- A source's capacity is not a bound on the number of event memberships.
One-based source 15 has height 1 and capacity 2; child 16 creates additional
eligibility at observers 24, 27 and 32.  One-based source 18 is eligible at 24,
not 27, and again at 32.  Status: exact audited source-reuse certificate. -/
def adtSourceReuseWarning : Prop :=
  adtCapacity 14 = 2 ∧
  adtDirectOrRelay 14 23 ∧ adtDirectOrRelay 14 26 ∧ adtDirectOrRelay 14 31 ∧
  adtDirectOrRelay 17 23 ∧ ¬ adtDirectOrRelay 17 26 ∧ adtDirectOrRelay 17 31

/-- Arbitrary selected fixed histories need not be canonical least histories.
For `[0,1,1,2,1,2,1,5]`, the final trial counts at heights `0..5` are
`[2,2,3,3,5,5]`; height 5 is fixed but smaller height 3 is also fixed.  Status:
small externally checked witness; it prevents treating selected equality and
unit lowering as sufficient for membership in the prescribed greedy orbit.
Terrain-universal geometry itself does, of course, apply to that orbit. -/
def adtSelectedHistoryLeastnessFailure : Prop :=
  count [0, 1, 1, 2, 1, 2, 1] 0 = 2 ∧
  count [0, 1, 1, 2, 1, 2, 1] 1 = 2 ∧
  count [0, 1, 1, 2, 1, 2, 1] 2 = 3 ∧
  count [0, 1, 1, 2, 1, 2, 1] 3 = 3 ∧
  count [0, 1, 1, 2, 1, 2, 1] 4 = 5 ∧
  count [0, 1, 1, 2, 1, 2, 1] 5 = 5

/-! ## Remaining funded gap -/

/-- The exact still-open capacity inequality suggested by a canonical
inclusion-minimal deficient set `Q`.  Height-one resources have capacity two
and height-two resources capacity one, so this is precisely
`c(N(Q)) ≥ d(Q)`.  It is intentionally conditional on `Q` being minimal
deficient and is not asserted as a theorem.  No funded cross-observer counting
argument is currently known; abstract supermodularity and the refuted shape
premises above do not supply it. -/
def adtCanonicalCriticalCapacityBound : Prop :=
  ∀ N : ℕ, ∀ Q : Finset ℕ,
    adtIsMinimalDeficient (adtCanonicalIncidence N) Q →
    2 * ((adtNeighborhood (adtCanonicalIncidence N) Q).filter
          (fun j => term j = 1)).card +
        ((adtNeighborhood (adtCanonicalIncidence N) Q).filter
          (fun j => term j = 2)).card ≥
      adtDemandTotal (adtCanonicalIncidence N) Q

/-- Finite critical-cut reduction, independently of geometry. If Hall fails,
choose an inclusion-minimal deficient subset of the finite event carrier.
Conversely such a subset directly violates Hall. This is a PROSE-PROVED
reduction awaiting formalization, not a capacity estimate. -/
def adtHallCriticalReduction : Prop :=
  ∀ (Event Resource : Type*) (_ : DecidableEq Event) (_ : DecidableEq Resource)
      (I : adtIncidence Event Resource),
    adtHall I ↔ ∀ Q, ¬ adtIsMinimalDeficient I Q

/-- Conditional canonical bridge: positivity of nonroot canonical terms makes
weighted union capacity exactly twice the height-one count plus the height-two
count. The named critical bound excludes every minimal deficient witness;
finite minimization then yields all-subsets Hall. No bound is paid here. -/
def adtCriticalBoundImpliesCanonicalHall : Prop :=
  adtCanonicalCriticalCapacityBound → adtCanonicalHallConjecture

/-- Finite evidence is not an asymptotic proof.  The extended audit found a
literal integral allocation through cutoff 827410: total demand 729550, total
low capacity 786996, partial sum 2424781, and 168771 spike events.  The TSV
assignment was independently checked on every used edge (809304 edges and
15196237 inequalities), with full literal all-trial regeneration only through
256 and independent optimized generation through 100000.  This proposition
retains those exact numbers without promoting them to the universal target. -/
def adtExtendedFiniteEvidence : Prop :=
  (729550 : ℕ) ≤ 786996 ∧
  (2424781 : ℕ) ≤ 3 * (827410 - 1) ∧
  168771 ≤ 827410

end Candidates.A400000Research
