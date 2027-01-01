/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteTameCofinality
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteQuotientTameEquivariance
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteQuotientTameProperties
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteQuotientTameValueTower
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteTameDegreeDirected
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildCharacter
public import Nyll.EtaleFundamentalGroups.Inertia.ActualTameQuotientGroup
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationAbsoluteResidueGroup
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsProcyclic
public import Nyll.EtaleFundamentalGroups.Inertia.RootsOfUnityDegreeEquiv
public import Nyll.ProCGroups.InverseSystems.CofinalGroups
public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity
public import Mathlib.FieldTheory.Finite.Basic
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Tame generators in a separable closure

The original inertia quotient has a topological generator from the roots limit.
A lift of arithmetic Frobenius acts on this quotient by the residue cardinality power map.
-/

public section

noncomputable section

namespace JannsenWingberg.ArithmeticTame

open CategoryTheory SchemeTheory
open EtaleFundamentalGroups.Inertia
open ProCGroups.Generation ProCGroups.InverseSystems

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosure K Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "κ" => IsLocalRing.ResidueField A
local notation "E" => normalizationResidueFieldObject A Ω Q
local notation "a" => normalizationResidueFieldAlgebra A Ω Q
local notation "I" => GrpCat.carrier (actualNormalizationInertiaGroup A K Ω Q)
local notation "D" => GrpCat.carrier (normalizationDecompositionGroup A K Ω Q)
local notation "Z" => GrpCat.carrier (actualTameQuotientGroup A K Ω Q)

local notation "F" => (CommAlgCat.carrier (normalizationCommAlgCat A Ω) ⧸ Q)
local notation "J" => actualFiniteTameDegreeSet A K Ω Q
local notation "S" => InverseSystem.restrict (primeToRootsSystem κ F) J
local notation "P" => actualNormalizationWildSubgroup A K Ω Q

attribute [local instance] Ideal.Quotient.field

private def tameCoordinate (n : ↥J) : I →* (S).X n :=
  (rootsOfUnityDegreeEquiv F
    (congrArg (fun m : InvertibleExponent κ => m.val) n.property.choose_spec)).toMonoidHom.comp
      (actualFiniteQuotientTameCoordinate A K Ω Q n.property.choose)

private theorem tameCoordinate_eval (n : ↥J)
    (L : FiniteGaloisIntermediateField K Ω)
    (hL : actualFiniteStageTameIndex A K Ω Q L = n.val) (g : I) :
    ((tameCoordinate A K Ω Q n g).val).val = actualFiniteQuotientTameValue A K Ω Q L g := by
  change actualFiniteQuotientTameValue A K Ω Q n.property.choose g = _
  exact actualFiniteQuotientTameValue_eq_of_tameOrder_eq A K Ω Q n.property.choose L
    (congrArg (fun m : InvertibleExponent κ => m.val) (n.property.choose_spec.trans hL.symm)) g

private theorem tameCoordinate_continuous (n : ↥J) :
    Continuous (tameCoordinate A K Ω Q n) :=
  IsLocallyConstant.continuous (Y := (S).X n)
    ((actualFiniteQuotientTameCoordinate_isLocallyConstant A K Ω Q n.property.choose).comp
      (rootsOfUnityDegreeEquiv F
        (congrArg (fun m : InvertibleExponent κ => m.val) n.property.choose_spec)).toFun)

private theorem tameCoordinate_surjective (n : ↥J) :
    Function.Surjective (tameCoordinate A K Ω Q n) :=
  (rootsOfUnityDegreeEquiv F
    (congrArg (fun m : InvertibleExponent κ => m.val) n.property.choose_spec)).surjective.comp
      (actualFiniteQuotientTameCoordinate_surjective A K Ω Q n.property.choose)

private theorem tameCoordinate_eq_one_iff (n : ↥J)
    (L : FiniteGaloisIntermediateField K Ω)
    (hL : actualFiniteStageTameIndex A K Ω Q L = n.val) (g : I) :
    tameCoordinate A K Ω Q n g = 1 ↔
      (actualFiniteTameCoordinate A K Ω Q L).hom' g = 1 := by
  let e := rootsOfUnityDegreeEquiv F (congrArg (fun m : InvertibleExponent κ => m.val) hL)
  let f := (normalizationQuotientRootsEquiv A Ω Q
    (actualFiniteStageTameOrder A K Ω Q L)).trans e
  have h : tameCoordinate A K Ω Q n g = f ((actualFiniteTameCoordinate A K Ω Q L).hom' g) := by
    apply rootsOfUnity.coe_injective
    change ((tameCoordinate A K Ω Q n g).val).val = actualFiniteQuotientTameValue A K Ω Q L g
    exact tameCoordinate_eval A K Ω Q n L hL g
  rw [h]
  exact map_eq_one_iff f f.injective

private theorem tameCoordinate_compatible :
    (S).CompatibleMaps (fun n => (tameCoordinate A K Ω Q n).toFun) := by
  intro m n hmn
  funext g
  apply rootsOfUnity.coe_injective
  change ((tameCoordinate A K Ω Q n g).val).val ^ (n.val.val / m.val.val) =
    ((tameCoordinate A K Ω Q m g).val).val
  let Lm : FiniteGaloisIntermediateField K Ω := m.property.choose
  let Ln : FiniteGaloisIntermediateField K Ω := n.property.choose
  rw [tameCoordinate_eval A K Ω Q m Lm m.property.choose_spec g,
    tameCoordinate_eval A K Ω Q n Ln n.property.choose_spec g]
  have hm : actualFiniteStageTameOrder A K Ω Q Lm = m.val.val :=
    congrArg (fun i : InvertibleExponent κ => i.val) m.property.choose_spec
  have hn : actualFiniteStageTameOrder A K Ω Q Ln = n.val.val :=
    congrArg (fun i : InvertibleExponent κ => i.val) n.property.choose_spec
  have hdiv : actualFiniteStageTameOrder A K Ω Q Lm ∣ actualFiniteStageTameOrder A K Ω Q Ln := by
    rw [hm, hn]
    exact hmn
  have hvalue := actualFiniteQuotientTameValue_pow_of_dvd A K Ω Q Lm Ln hdiv g
  rw [hm, hn] at hvalue
  exact hvalue

private def tameRootsHom : I →ₜ* (S).inverseLimit where
  toFun := (S).inverseLimitLift
    (fun n => (tameCoordinate A K Ω Q n).toFun)
    (tameCoordinate_compatible A K Ω Q)
  map_one' := (S).ext (fun n => (tameCoordinate A K Ω Q n).map_one)
  map_mul' g h := (S).ext (fun n => (tameCoordinate A K Ω Q n).map_mul g h)
  continuous_toFun := (S).continuous_inverseLimitLift
    (fun n => (tameCoordinate A K Ω Q n).toFun)
    (tameCoordinate_continuous A K Ω Q)
    (tameCoordinate_compatible A K Ω Q)

private theorem tameRootsHom_surjective :
    Function.Surjective (tameRootsHom A K Ω Q) := by
  have : CompactSpace I := actualNormalizationInertia_compactSpace A K Ω Q
  have : Nonempty ↥J := (actualFiniteTameDegreeSet_nonempty A K Ω Q).to_subtype
  have : ∀ n : ↥J, T2Space ((S).X n) := by
    intro n
    have : DiscreteTopology ((S).X n) := ⟨rfl⟩
    infer_instance
  exact (S).surjective_inverseLimitLift
    (fun n => (tameCoordinate A K Ω Q n).toFun)
    (tameCoordinate_continuous A K Ω Q) (tameCoordinate_compatible A K Ω Q)
    (tameCoordinate_surjective A K Ω Q) (actualFiniteTameDegreeSet_directed A K Ω Q)

private theorem tameRootsHom_eq_one_iff (g : I) :
    tameRootsHom A K Ω Q g = 1 ↔ g ∈ P := by
  rw [mem_actualNormalizationWildSubgroup_iff_coordinates_eq_one]
  constructor
  · intro h L
    let n : ↥J := ⟨actualFiniteStageTameIndex A K Ω Q L, L, rfl⟩
    have hn := congrArg ((S).projection n) h
    exact (tameCoordinate_eq_one_iff A K Ω Q n L rfl g).1 hn
  · intro h
    apply (S).ext
    intro n
    exact (tameCoordinate_eq_one_iff A K Ω Q n n.property.choose
      n.property.choose_spec g).2 (h n.property.choose)

/-- Original tame inertia is continuously isomorphic to the residue roots limit. -/
def tameInertiaRootsEquiv : Z ≃ₜ* (primeToRootsSystem κ F).inverseLimit := by
  have : (P).Normal := actualNormalizationWildSubgroup_normal A K Ω Q
  have : CompactSpace (I ⧸ P) := actualTameQuotientGroup_compactSpace A K Ω Q
  change (I ⧸ P) ≃ₜ* (primeToRootsSystem κ F).inverseLimit
  let lift := ProCGroups.QuotientGroup.liftₜ P (tameRootsHom A K Ω Q) (fun g hg =>
    (tameRootsHom_eq_one_iff A K Ω Q g).2 hg)
  have hinj : Function.Injective lift := by
    apply (injective_iff_map_eq_one lift).2
    intro z hz
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P z
    exact (QuotientGroup.eq_one_iff g).2 ((tameRootsHom_eq_one_iff A K Ω Q g).1 hz)
  have hsurj : Function.Surjective lift := by
    intro z
    obtain ⟨g, hg⟩ := tameRootsHom_surjective A K Ω Q z
    exact ⟨QuotientGroup.mk' P g, hg⟩
  have : ∀ n : ↥J, T2Space ((S).X n) := by
    intro n
    have : DiscreteTopology ((S).X n) := ⟨rfl⟩
    infer_instance
  have : T2Space (S).inverseLimit := (S).t2Space_inverseLimit
  let e := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 lift.toMonoidHom
    lift.continuous_toFun ⟨hinj, hsurj⟩
  let restr := (primeToRootsSystem κ F).continuousMulEquiv_restrict_cofinal J
    (InvertibleExponent.directed κ) (actualFiniteTameDegreeSet_cofinal A K Ω Q)
  exact e.trans restr.symm

/-- The literal tame quotient has a topological generator lifted from original inertia. -/
theorem exists_inertia_tame_generator :
    ∃ τ : I, DenseRange (fun n : ℤ =>
      (actualTameQuotientProjection A K Ω Q).hom' (τ ^ n)) := by
  obtain ⟨t, ht⟩ := primeToRoots_exists_topological_generator κ F
  have hd : DenseRange (fun n : ℤ => t ^ n) := by
    change Dense (Set.range (fun n : ℤ => t ^ n))
    rw [← Subgroup.coe_zpowers, Subgroup.zpowers_eq_closure]
    exact topologicallyGenerates_iff_dense.mp ht
  let e := tameInertiaRootsEquiv A K Ω Q
  let y : Z := e.symm t
  obtain ⟨τ, hτ⟩ := actualTameQuotientProjection_surjective A K Ω Q y
  refine ⟨τ, ?_⟩
  have hd' : DenseRange (fun n : ℤ => e.symm (t ^ n)) :=
    e.symm.surjective.denseRange.comp hd e.symm.continuous
  change (actualTameQuotientProjection A K Ω Q).hom' τ = e.symm t at hτ
  simpa only [map_zpow, hτ] using hd'

variable [Fintype (IsLocalRing.ResidueField A)]

/-- Arithmetic Frobenius on the actual normalization residue closure. -/
private def residueFrobenius : (normalizationResidueAutomorphisms A Ω Q).carrier := by
  let : Algebra κ (E).α := a
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Q
  let e := eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Q)
  exact e.inv.hom' (FiniteField.frobeniusAlgEquivOfAlgebraic κ (E).α)

/-- A lift of the arithmetic Frobenius to the original decomposition group. -/
def frobeniusLift : D :=
  (normalizationResidueMorphism_surjective A K Ω Q (residueFrobenius A Ω Q)).choose

/-- The chosen lift induces arithmetic Frobenius on the original residue closure. -/
private theorem frobeniusLift_residue :
    (normalizationResidueMorphism A K Ω Q).hom' (frobeniusLift A K Ω Q) =
      residueFrobenius A Ω Q :=
  (normalizationResidueMorphism_surjective A K Ω Q (residueFrobenius A Ω Q)).choose_spec

/-- A chosen Frobenius lift acts on the literal residue field by the cardinality power. -/
theorem frobeniusLift_scalar (z : (E).α) :
    actualNormalizationQuotientActionScalar A K Ω Q (frobeniusLift A K Ω Q) z =
      z ^ Fintype.card κ := by
  let : Algebra κ (E).α := a
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Q
  rw [actualNormalizationQuotientActionScalar_eq_residueAction]
  change normalizationResidueActionScalar A Ω Q
    ((normalizationResidueMorphism A K Ω Q).hom' (frobeniusLift A K Ω Q)) z = _
  rw [frobeniusLift_residue]
  let e := eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Q)
  have hs : e.hom.hom' (residueFrobenius A Ω Q) =
      FiniteField.frobeniusAlgEquivOfAlgebraic κ (E).α :=
    GrpCat.hom_inv_apply e _
  rw [← normalizationResidueAutomorphisms_fieldObject_apply A Ω Q]
  change nativeFieldResidueActionScalar κ E a (e.hom.hom' (residueFrobenius A Ω Q)) z = _
  rw [hs]
  rfl

private theorem tameCoordinate_frobenius (n : ↥J) (g : I) :
    tameCoordinate A K Ω Q n
      (originalFiniteNormalizationInertiaConjugate A K Ω Q (frobeniusLift A K Ω Q) g) =
      tameCoordinate A K Ω Q n g ^ Fintype.card κ := by
  apply rootsOfUnity.coe_injective
  change ((tameCoordinate A K Ω Q n _).val).val =
    ((tameCoordinate A K Ω Q n g).val).val ^ Fintype.card κ
  let L := n.property.choose
  rw [tameCoordinate_eval A K Ω Q n L n.property.choose_spec,
    tameCoordinate_eval A K Ω Q n L n.property.choose_spec,
    actualFiniteQuotientTameValue_conjugate]
  exact frobeniusLift_scalar A K Ω Q _

/-- In the original inertia quotient, the chosen Frobenius lift induces the residue power map. -/
theorem frobeniusLift_inertia_conjugation (γ : I) :
    (actualTameQuotientProjection A K Ω Q).hom'
      (originalFiniteNormalizationInertiaConjugate A K Ω Q (frobeniusLift A K Ω Q) γ) =
      (actualTameQuotientProjection A K Ω Q).hom' γ ^ Fintype.card κ := by
  let π := (actualTameQuotientProjection A K Ω Q).hom'
  let g := originalFiniteNormalizationInertiaConjugate A K Ω Q (frobeniusLift A K Ω Q) γ
  have hc : tameRootsHom A K Ω Q (g * (γ ^ Fintype.card κ)⁻¹) = 1 := by
    apply (S).ext
    intro n
    change tameCoordinate A K Ω Q n (g * (γ ^ Fintype.card κ)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, tameCoordinate_frobenius A K Ω Q n γ, mul_inv_cancel]
  have hp := (tameRootsHom_eq_one_iff A K Ω Q _).1 hc
  rw [← actualTameQuotientProjection_ker] at hp
  change π (g * (γ ^ Fintype.card κ)⁻¹) = 1 at hp
  rw [map_mul, map_inv, map_pow] at hp
  exact mul_inv_eq_one.mp hp

end JannsenWingberg.ArithmeticTame
