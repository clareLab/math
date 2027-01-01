module

public import B0199.Moment.Cube.Conditions
public import B0199.Moment.Local.PhaseConditions
public import B0199.Moment.Arith.EnlargedConditions
public import B0199.Moment.Conditions
public import B0199.Moment.Algebra.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

def TableDecidesCounts : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m),
    (∀ s, RecordSplits d (fr.record s)) → ∀ x x' : ActiveTuple m D.F,
    fr.IsAdmissible x → fr.IsAdmissible x' → fr.table x = fr.table x' →
    fullCount d fr.H (fr.twistAt x) = fullCount d fr.H (fr.twistAt x') ∧
    allowedCount D d.lattice (fr.twistAt x) = allowedCount D d.lattice (fr.twistAt x') ∧
    (∀ (k : ℕ) (v : Place D.F), (IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q) →
      localAllowed D d.lattice k (fr.twistAt x) v = localAllowed D d.lattice k (fr.twistAt x') v) ∧
    {ℓ | ∃ θ ∈ representatives D d.lattice 1 (fr.twistAt x), fr.strictLabel 1 x θ = ℓ} =
      {ℓ | ∃ θ ∈ representatives D d.lattice 1 (fr.twistAt x'), fr.strictLabel 1 x' θ = ℓ} ∧
    {ℓ | ∃ θ ∈ representatives D d.lattice 2 (fr.twistAt x),
      (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
        fr.strictLabel 2 x θ = ℓ} =
      {ℓ | ∃ θ ∈ representatives D d.lattice 2 (fr.twistAt x'),
        (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
          fr.strictLabel 2 x' θ = ℓ} ∧
    ∀ θ ∈ representatives D d.lattice 2 (fr.twistAt x),
    ∀ θ' ∈ representatives D d.lattice 2 (fr.twistAt x'),
      fr.strictLabel 2 x θ = fr.strictLabel 2 x' θ' →
      (IsFull d 2 fr.H (fr.twistAt x) θ ↔ IsFull d 2 fr.H (fr.twistAt x') θ')

def StrictLabelFactsP : Prop :=
  StrictLabelInjective ∧ TableDecidesCounts ∧ LiftLabelCount ∧ StrictLabelCount ∧
    FirstEligibleChoice ∧ SpecifiedFacts ∧ TableCount

def StrictLabelFactsConditional : Prop :=
  Local.TameGeneratorP → Local.SectionFamiliesP → Arith.EnlargedSetSpec →
    Arith.LocalCocycleFiniteness → Arith.CocycleCountP → Arith.CharacterFibres →
    Main.LowLatticesSpec → Main.ZetaSpec → Main.LowColumnsSpec → Main.FormScaleSpec →
    StrictLabelFactsP

def SeparatingSetSpecConditional : Prop :=
  Arith.CocycleCountP → Arith.EnlargedSetSpec → Main.LowLatticesSpec → Main.ZetaSpec →
    SeparatingSetSpec

def PrefixControlConditional : Prop :=
  Local.TameGeneratorP → Local.SectionFamiliesP → Arith.EnlargedSetSpec → Arith.CocycleCountP →
    Main.LowLatticesSpec → Main.ZetaSpec → Main.LowColumnsSpec → Algebra.BoxDivisibilityCore →
    Algebra.PrefixUniquenessAbstract → PrefixControlP

end B0199.Moment.Cube
