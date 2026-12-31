module

public import B0198.Moment.Supports

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {D : Datum}

def HasReferencePair (d : LowDatum D) : Prop :=
  ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
    q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g

variable (D)

open scoped Classical in
def referenceFields' : List (IntermediateField D.F D.L) :=
  ((Finset.univ : Finset (LowDatum D)).filter HasReferencePair).toList.map
    fun d => referenceField d

open scoped Classical in
def levelFields' (j : ℕ) : List (IntermediateField D.F D.L) :=
  ((Finset.univ : Finset (LowDatum D)).filter HasReferencePair).toList.map
    fun d => levelField d j

def regConst' : ℝ × ℝ :=
  Classical.epsilon (IsRegularityConstant D (referenceFields' D) lowIntervals)

def regConstK' (k : ℕ) : ℝ × ℝ :=
  Classical.epsilon (IsRegularityConstant D (levelFields' D (k + 1)) (intervalList k))

def DetGood' (X : ℕ) (a : SquareClass D.F) : Prop :=
  (∀ T ∈ lowLattices D, ¬ DetectionEvent D (residualField D T) (residueAction D T 1) X a) ∧
  ∀ d : LowDatum D, HasReferencePair d →
    ¬ DetectionEvent D (referenceField d) (dualAction D d.lattice) X a ∧
    ¬ DetectionEvent D (referenceField d) (extendedAction d) X a ∧
    ¬ DetectionEvent D (referenceField d) (extendedDualAction d) X a

def SmallRank' (X : ℕ) (a : SquareClass D.F) : Prop :=
  ∀ d : LowDatum D, HasReferencePair d →
    ∀ l : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod 2),
    (∀ t ∈ smallPrimes D X a, ∀ x, l t (residueAction D d.lattice 1 (selPhi D.L t) x) = l t x) →
    (∀ i ∈ largePrimes D X a, IsSplitIn (referenceField d) i → ∀ s : Residue D d.lattice 1,
      ∑ᶠ t ∈ smallPrimes D X a, l t (sectionV d i s (selPhi D.L t)) = 0) →
    ∀ t ∈ smallPrimes D X a, l t = 0

def LowGood' (X : ℕ) : Set (SquareClass D.F) :=
  {a | Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals (regConst' D).1
      (regConst' D).2 X a ∧ DetGood' D X a ∧ SmallRank' D X a}

def Good' (k X : ℕ) : Set (SquareClass D.F) :=
  {a | a ∈ LowGood' D X ∧
    Arith.Regular (enlargedSet D) (levelFields' D (k + 1)) (intervalList k) (regConstK' D k).1
      (regConstK' D k).2 X a ∧ Req D k X a}

variable {D}

def liftSet' (d : LowDatum D) (R j X : ℕ) : Set (liftCarrier d X) :=
  {i | i.1.1 ∈ LowGood' D X ∧ 0 < fullCount d X i.1.1 ∧ fullCount d X i.1.1 ≤ R ∧
    allowedCount d i.1.1 ≤ R ∧ IsFull d 3 X i.1.1 i.2.1 ∧
    (∀ g, residueMap D d.lattice 3 1 (i.2.1 g) = d.column g) ∧ HasLift d 3 j i.1.1 i.2.1}

def liftableGenerating' (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) : Prop :=
  a ∈ LowGood' D X ∧ IsGenerating D.L D.ρ D.S D.C a ∧
    ∃ c ∈ representatives d 3 a, IsFull d 3 X a c ∧
      (∀ g, residueMap D d.lattice 3 1 (c g) = d.column g) ∧ ∀ j, 3 ≤ j → HasLift d 3 j a c

end B0198.Moment

namespace B0198.Moment.Main

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField Filter Topology

def FirstMomentBoundsPaired : Prop :=
  (∀ (D : Datum) (d : LowDatum D),
    (∀ R j X, (liftSet' d R j X).Finite) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ X, ((liftSet' d R 8 X).ncard : ℝ) ≤
      R ^ 2 * Nat.card (sample (Set.univ : Set (SquareClass D.F)) X)) ∧
    (∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ j, 8 ≤ j →
      B0198.Sums.upperBound (fun X => mass Set.univ (liftableGenerating' d X) X -
        ((liftSet' d R j X).ncard : ℝ) / Nat.card (sample (Set.univ : Set (SquareClass D.F)) X))
        (C / R)) ∧
    (∀ R j X, 3 ≤ j → liftSet' d R (j + 3) X ⊆ liftSet' d R j X) ∧
    ∀ R j X (a : sample (Set.univ : Set (SquareClass D.F)) X),
      ({c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X}.ncard : ℝ) ≤ R ^ 2) ∧
  ∀ D : Datum,
    (∀ k, 7 ≤ k → ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ X in atTop,
      mass Set.univ (fun a => a ∉ Good' D k X) X * bOf X ^ M ≤ C) ∧
    (∃ C : ℝ, ∀ᶠ X in atTop, average Set.univ (fun a =>
      (2 : ℝ) ^ selmerRank D.L D.ρ D.S D.C a *
        B0198.Sums.indicator (a ∈ LowGood' D X ∧ IsGenerating D.L D.ρ D.S D.C a)) X ≤ C) ∧
    ∀ X a, 3 ≤ X → a ∈ LowGood' D X → IsGenerating D.L D.ρ D.S D.C a →
      ∃ d : LowDatum D, liftableGenerating' d X a

end B0198.Moment.Main
