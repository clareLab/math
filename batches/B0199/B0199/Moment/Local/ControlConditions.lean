module

public import B0199.Moment.Local.PhaseConditions
public import B0199.Moment.Cube.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic B0199.Moment NumberField

def LocalEntriesControlP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (Q : Cube.CubeData D d m) (K : Cube.ControlData D d m)
    (C : Gal(D.L/D.F) → Cube.BoolVal D m) (E : Set Gal(D.L/D.F)),
    Cube.IsControlP Q E K → Cube.IsGlobalLift Q K C → Cube.ValueHyp Q C K →
    (∀ (v : B0198.Arithmetic.Place D.F) (kind : Cube.PlaceKind), Cube.IsPlaceOf Q kind v →
      (∀ ν, kind ≠ .secondEnd ν) → Cube.ColourHyp K v kind → Cube.TableHyp Q v kind →
      ∃ Cl : decomposition D.L v → Cube.BoolVal D m, Cube.IsNormalisedLocalInterpolant Q v Cl ∧
        IsBoundary (show ((unitsModule D.F D.L).restrict (decomposition D.L v)).Two from
          Cube.JvUnits Q K C v Cl)) ∧
    ∀ ν : Bool, Cube.ColourHyp K (.inl (Q.secondEnd ν)) (.secondEnd ν) →
      ∃ Cl : decomposition D.L (.inl (Q.secondEnd ν)) → Cube.BoolVal D m,
        Cube.IsNormalisedLocalInterpolant Q (.inl (Q.secondEnd ν)) Cl ∧
        IsTameInflated D.p D.F D.L (Q.secondEnd ν)
          (Cube.JvUnits Q K C (.inl (Q.secondEnd ν)) Cl) ∧
        ∀ φ ∈ frobLifts D (Q.secondEnd ν), ∀ (hφ : φ ∈ decomposition D.L (.inl (Q.secondEnd ν)))
          (hτ : selTau D (Q.secondEnd ν) ∈ decomposition D.L (.inl (Q.secondEnd ν))),
          (zetaL D : D.L) ^ (-2 * Cube.c₁ D * Cube.endSign D.p ν *
            Cube.xiForm D d.lattice (m - 2) (K.ZA φ) Q.zB).val =
          ((Additive.toMul (relationError (⟨φ, hφ⟩ : decomposition D.L (.inl (Q.secondEnd ν)))
            ⟨selTau D (Q.secondEnd ν), hτ⟩ (Ideal.absNorm (Q.secondEnd ν).asIdeal)
            (Cube.JvUnits Q K C (.inl (Q.secondEnd ν)) Cl)) : D.Lˣ) : D.L)

def LocalEntriesControlConditional : Prop :=
  Main.LevelColumnsP → Arith.EnlargedSetSpec → Algebra.OperatorCoefficients →
    Algebra.LevelPairingLaws → Algebra.AffineLinearization → Algebra.LocalTameCondition →
    Algebra.EndpointLocalValues → Algebra.BooleanExpansion → Algebra.ReplacementOdd →
    Algebra.BooleanCoefficients → Algebra.CochainIdentity → Algebra.MergingRules →
    Algebra.RelationErrorTame → LocalEntriesControlP

end B0199.Moment.Local
