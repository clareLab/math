/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationAbsoluteResidueGroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationResidueExactness
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationResidueAction
public import Nyll.EtaleFundamentalGroups.Inertia.NativeAbsoluteResidueFields
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalNormalizationResidueCoefficient
public import Nyll.SchemeTheory.Normalization.AmbientNormalizationGroupMap
public import Nyll.SchemeTheory.Normalization.NativeAutomorphismRingMaps
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.KrullTopology

/-! # The original local residue action in the Krull topology

The actual decomposition inclusion is inverted only after local normalization
has been established. The resulting residue action retains its original
quotient-field formula and is continuous by finite coefficient detection.
-/

public section

noncomputable section

namespace JannsenWingberg.LocalTame

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open scoped Topology

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  [IsLocalRing (normalizationCommAlgCat A Ω).carrier]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat A Ω)
local notation "G" => Gal(Ω/K)
local notation "κ" => IsLocalRing.ResidueField A
local notation "E" => normalizationResidueFieldObject A Ω Q

attribute [local instance] normalizationResidueFieldAlgebra

private noncomputable def residueAction : G →* Gal((E).α/κ) :=
  (eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Q)).hom.hom'.comp
    ((normalizationResidueMorphism A K Ω Q).hom'.comp
      (normalizationDecompositionEquivOfLocal A K Ω Q).symm.toMonoidHom)

private theorem residueAction_mk (g : G) (b : B) :
    residueAction A K Ω Q g (Ideal.Quotient.mk Q b) =
      Ideal.Quotient.mk Q (normalizationGaloisRingHom A K Ω g b) := by
  let d := (normalizationDecompositionEquivOfLocal A K Ω Q).symm g
  let φ := (normalizationResidueMorphism A K Ω Q).hom' d
  have h₁ := normalizationResidueAutomorphisms_fieldObject_apply A Ω Q φ
    ((Ideal.Quotient.mk Q) b)
  change residueAction A K Ω Q g (Ideal.Quotient.mk Q b) =
    normalizationResidueActionScalar A Ω Q φ (Ideal.Quotient.mk Q b) at h₁
  have h₂ := DFunLike.congr_fun
    (originalNormalizationResidueMorphism_coefficientMap A K Ω Q d) b
  change normalizationResidueActionScalar A Ω Q φ (Ideal.Quotient.mk Q b) =
    Ideal.Quotient.mk Q (normalizationGaloisRingHom A K Ω
      ((normalizationDecompositionEquivOfLocal A K Ω Q) d) b) at h₂
  rw [MulEquiv.apply_symm_apply] at h₂
  exact h₁.trans h₂

variable [Finite (IsLocalRing.ResidueField A)]

private theorem residueAction_continuous : Continuous (residueAction A K Ω Q) := by
  apply continuous_of_tendsto_nhds_one (residueAction A K Ω Q)
  intro S hS
  obtain ⟨J, finiteJ, hJ⟩ := (krullTopology_mem_nhds_one_iff κ (E).α S).1 hS
  let : FiniteDimensional κ J := finiteJ
  let : Finite J := Module.finite_of_finite κ
  choose b hb using fun x : J => Ideal.Quotient.mk_surjective (I := Q) x.1
  let j := normalizationAmbientRingHom A (CommAlgCat.of A Ω)
  let s : Set Ω := Set.range (fun x : J => j (b x))
  have : Finite s := (Set.finite_range _).to_subtype
  let L := IntermediateField.adjoin K s
  have hfinite : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  apply (krullTopology_mem_nhds_one_iff K Ω _).2
  refine ⟨L, hfinite, ?_⟩
  intro g hg
  apply hJ
  apply (IntermediateField.mem_fixingSubgroup_iff J (residueAction A K Ω Q g)).2
  intro x hx
  let xJ : J := ⟨x, hx⟩
  have hfix : g (j (b xJ)) = j (b xJ) :=
    (IntermediateField.mem_fixingSubgroup_iff L g).1 hg _
      (IntermediateField.subset_adjoin K s ⟨xJ, rfl⟩)
  have hbfix : normalizationGaloisRingHom A K Ω g (b xJ) = b xJ := by
    have hj : Function.Injective j := Subtype.val_injective
    apply hj
    have h := DFunLike.congr_fun (normalizationGaloisRingHom_commutes A K Ω g) (b xJ)
    exact h.trans hfix
  calc
    residueAction A K Ω Q g x = residueAction A K Ω Q g (Ideal.Quotient.mk Q (b xJ)) :=
      congrArg (residueAction A K Ω Q g) (hb xJ).symm
    _ = x := by rw [residueAction_mk, hbfix, hb xJ]

/-- The original local residue action as a map of Krull topological groups. -/
noncomputable def localResidueAction : G →ₜ* Gal((E).α/κ) where
  toMonoidHom := residueAction A K Ω Q
  continuous_toFun := residueAction_continuous A K Ω Q

/-- The actual residue action evaluates using the original quotient-field action. -/
theorem localResidueAction_of_decomposition
    (d : (normalizationDecompositionGroup A K Ω Q).carrier) (z : (E).α) :
    localResidueAction A K Ω Q (normalizationDecompositionEquivOfLocal A K Ω Q d) z =
      actualNormalizationQuotientActionScalar A K Ω Q d z := by
  let e := eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Q)
  let q := (normalizationResidueMorphism A K Ω Q).hom'
  change nativeFieldResidueActionScalar κ E (normalizationResidueFieldAlgebra A Ω Q)
    (e.hom.hom' (q ((normalizationDecompositionEquivOfLocal A K Ω Q).symm
      (normalizationDecompositionEquivOfLocal A K Ω Q d)))) z = _
  rw [MulEquiv.symm_apply_apply]
  exact normalizationResidueAutomorphisms_fieldObject_apply A Ω Q (q d) z

/-- The kernel of the original local residue action is precisely the image
of the original inertia subgroup in the same ambient Galois group. -/
theorem localResidueAction_ker :
    (localResidueAction A K Ω Q).toMonoidHom.ker =
      (actualNormalizationInertiaInclusion A K Ω Q).hom'.range := by
  let e := eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Q)
  let j := actualNormalizationInertiaToDecomposition A K Ω Q
  let d := normalizationDecompositionEquivOfLocal A K Ω Q
  let r := (normalizationResidueMorphism A K Ω Q).hom'
  apply Subgroup.ext
  intro g
  have h : r (d.symm g) = 1 ↔
      g ∈ (actualNormalizationInertiaInclusion A K Ω Q).hom'.range := by
    change d.symm g ∈ r.ker ↔ g ∈ _
    rw [actualNormalizationResidueMorphism_ker]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (congrArg d hi).trans (d.apply_symm_apply g)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (d.symm_apply_apply (j i)).symm⟩
  have hi : Function.Injective e.hom.hom' := by
    intro x y he
    exact ((GrpCat.inv_hom_apply e x).symm.trans (congrArg e.inv he)).trans
      (GrpCat.inv_hom_apply e y)
  change e.hom.hom' (r (d.symm g)) = 1 ↔ _
  exact (map_eq_one_iff e.hom.hom' hi).trans h

end JannsenWingberg.LocalTame
