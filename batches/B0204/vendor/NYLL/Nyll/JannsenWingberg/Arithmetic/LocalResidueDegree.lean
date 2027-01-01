/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalResidueAction
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationAbsoluteResidueClosure
public import Nyll.EtaleFundamentalGroups.Inertia.NativeAbsoluteResidueFields
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.FieldTheory.Finite.Basic

/-! # Intrinsic unramified degree on the original local Galois group -/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory EtaleFundamentalGroups.Inertia

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosure K Ω]
  [IsLocalRing (normalizationCommAlgCat A Ω).carrier]
  [Fintype (IsLocalRing.ResidueField A)]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "G" => Gal(Ω/K)
local notation "κ" => IsLocalRing.ResidueField A
local notation "E" => normalizationResidueFieldObject A Ω Q

attribute [local instance] normalizationResidueFieldAlgebra

/-- The intrinsic residue degree composed with the original continuous residue action. -/
noncomputable def absoluteDegree : G →ₜ* ClassFormation.ZHatMul := by
  have : IsAlgClosed (E).α := normalizationAbsoluteResidue_isAlgClosed A K Ω Q
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Q
  exact (LocalClassFieldTheory.residueAbsoluteDegreeIn κ (E).α).comp
    (localResidueAction A K Ω Q)

/-- Degree zero is exactly the image of the original inertia subgroup. -/
theorem absoluteDegree_ker :
    (absoluteDegree A K Ω Q).toMonoidHom.ker =
      (actualNormalizationInertiaInclusion A K Ω Q).hom'.range := by
  have : IsAlgClosed (E).α := normalizationAbsoluteResidue_isAlgClosed A K Ω Q
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Q
  let d := LocalClassFieldTheory.residueAbsoluteDegreeIn κ (E).α
  have hComp := MonoidHom.ker_comp_of_injective
    (localResidueAction A K Ω Q).toMonoidHom d.toMonoidHom
    (LocalClassFieldTheory.residueAbsoluteFrobeniusEquivIn κ (E).α).symm.injective
  exact hComp.trans (localResidueAction_ker A K Ω Q)

/-- An actual arithmetic Frobenius has degree one, with the residue cardinality
of the same original residue field. -/
theorem absoluteDegree_of_residueFrobenius (g : G)
    (h : ∀ z : (E).α, localResidueAction A K Ω Q g z = z ^ Fintype.card κ) :
    absoluteDegree A K Ω Q g = Multiplicative.ofAdd (1 : ClassFormation.ZHat) := by
  have : IsAlgClosed (E).α := normalizationAbsoluteResidue_isAlgClosed A K Ω Q
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Q
  have hEq : localResidueAction A K Ω Q g =
      FiniteField.frobeniusAlgEquivOfAlgebraic κ (E).α := by
    apply AlgEquiv.ext
    intro z
    exact (h z).trans
      (congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic κ (E).α) z).symm
  exact (congrArg (LocalClassFieldTheory.residueAbsoluteDegreeIn κ (E).α) hEq).trans
    (LocalClassFieldTheory.residueAbsoluteDegreeIn_frobenius κ (E).α)

end JannsenWingberg.LocalTame
