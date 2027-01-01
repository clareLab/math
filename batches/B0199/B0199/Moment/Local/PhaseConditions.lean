module

public import B0199.Moment.Local.Conditions
public import B0199.Moment.DetectionDefs
public import B0199.Moment.Columns
public import B0199.Moment.Algebra.Conditions
public import B0199.Moment.Arith.EnlargedConditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic B0199.Moment NumberField

def PhaseOnLP : Prop :=
  ∀ D : Datum, ∃ (c : (ZMod D.p)ˣ) (F₀ : RelativeGroup (localL D.F D.L) →+ Circle),
    RelationErrorCharacter D c F₀

def AdmissiblePhaseP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ), 3 ≤ m →
    (-1 : ℤˣ) ^ m = levelSign D d.lattice →
    ∃ h : PairingLawsP d χ m, ∃ h' : ConditionLawsP d χ m h,
      IsExactLamLevel (pairingLP d χ m h) (m - 1) ∧
      (∀ τ ∈ representatives D d.lattice 2 χ,
        ∀ (F₀ : RelativeGroup (localL D.F D.L) →+ Circle)
          (a : LamLift (conditionsLP d χ m h h') (m - 1)
            (fun g => embedP D d.lattice m (τ g))),
          ∃ z : relativeCycles (localL D.F D.L), z.val = a.pair ∧
            F₀ (QuotientAddGroup.mk z) = phaseValueP d χ m F₀ τ) ∧
      ∀ τ ∈ representatives D d.lattice 2 χ, HasLift D d.lattice 2 (m + 1) χ τ →
        ∀ F₀ : RelativeGroup (localL D.F D.L) →+ Circle, phaseValueP d χ m F₀ τ = 0

def SectionFamiliesP : Prop :=
  ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)

def TameReciprocityConditional : Prop :=
  Algebra.RelationErrorTame → TameReciprocityAll

def CupReciprocityConditional : Prop :=
  Algebra.RelationErrorTame → CupReciprocityOdd

def PhaseOnLPConditional : Prop :=
  BrauerInjectivityP → Algebra.RelationErrorTame → PhaseOnLP

def AdmissiblePhaseConditional : Prop :=
  Main.LevelColumnsP → LamRelativePhase → Algebra.LevelPairingLaws →
    Algebra.OperatorCoefficients → AdmissiblePhaseP

def SectionFamiliesConditional : Prop :=
  Arith.EnlargedSetSpec → TameReciprocityAll → SectionFamiliesP

end B0199.Moment.Local
