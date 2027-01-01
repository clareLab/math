/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTameMarking
public import Nyll.JannsenWingberg.Arithmetic.LocalTameInertia
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTameGenerators
public import Nyll.JannsenWingberg.Tame.TameComparison
public import Nyll.EtaleFundamentalGroups.Inertia.ActualTameQuotientGroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildSubgroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationAbsoluteResidueClosure
public import Nyll.EtaleFundamentalGroups.Inertia.NativeAbsoluteResidueFields
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsInverseSystem
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsSurjectivity
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsProcyclic
public import Nyll.ProCGroups.InverseSystems.Basic
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

/-! # Cyclic coordinates of the same original tame inertia -/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups.InverseSystems

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosure K Ω]
  [IsLocalRing (normalizationCommAlgCat A Ω).carrier]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "Z" => GrpCat.carrier (actualTameQuotientGroup A K Ω Q)

/-- The same original inertia quotient is continuously isomorphic to the closed
cyclic subgroup of its chosen image in the full tame quotient. -/
@[expose] noncomputable def inertiaImageEquiv :
    Z ≃ₜ* TamePresentation.ClosedCyclic (markedInertia A K Ω Q) := by
  have : CompactSpace Z := actualTameQuotientGroup_compactSpace A K Ω Q
  let f := tameInertia A K Ω Q
  let R := TamePresentation.ClosedCyclic (markedInertia A K Ω Q)
  have h (z : Z) : f z ∈ R := by
    rw [show R = f.toMonoidHom.range from markedInertia_range A K Ω Q]
    exact ⟨z, rfl⟩
  let i : Z →ₜ* R :=
    { toMonoidHom := f.toMonoidHom.codRestrict R h
      continuous_toFun := f.continuous_toFun.subtype_mk h }
  apply ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 i.toMonoidHom i.continuous_toFun
  constructor
  · intro z t heq
    exact tameInertia_injective A K Ω Q (congrArg Subtype.val heq)
  · intro z
    have hz : z.1 ∈ f.toMonoidHom.range := (markedInertia_range A K Ω Q) ▸ z.2
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, Subtype.ext ht⟩

variable [Fintype (IsLocalRing.ResidueField A)]

local notation "κ" => IsLocalRing.ResidueField A
local notation "I" => GrpCat.carrier (actualNormalizationInertiaGroup A K Ω Q)
local notation "F" => (CommAlgCat.carrier (normalizationCommAlgCat A Ω) ⧸ Q)

attribute [local instance] Ideal.Quotient.field

/-- Every order prime to the original residue cardinality occurs as a cyclic
coordinate of the same marked inertia, taking that mark to one. -/
theorem cyclicCoordinates (n : ℕ) [NeZero n]
    (hn : n.Coprime (Fintype.card (IsLocalRing.ResidueField A))) :
    ∃ χ : TamePresentation.ClosedCyclic (markedInertia A K Ω Q) →ₜ* Multiplicative (ZMod n),
      χ (TamePresentation.closedCyclicGenerator (markedInertia A K Ω Q)) =
        Multiplicative.ofAdd 1 := by
  have hu : IsUnit (n : κ) := by
    apply isCoprime_zero_right.mp
    simpa only [FiniteField.cast_card_eq_zero] using (hn.cast (R := κ))
  let m : InvertibleExponent κ := ⟨n, hu⟩
  have : IsAlgClosed F := normalizationAbsoluteResidue_isAlgClosed A K Ω Q
  let : Algebra κ F := normalizationResidueFieldAlgebra A Ω Q
  have huz := hu.map (algebraMap κ F)
  rw [map_natCast] at huz
  have : NeZero (n : F) := ⟨huz.ne_zero⟩
  let S := primeToRootsSystem κ F
  let root := ArithmeticTame.tameInertiaRootsEquiv A K Ω Q
  let q : S.inverseLimit →ₜ* S.X m :=
    { toMonoidHom := projectionHom S m
      continuous_toFun := S.continuous_projection m }
  have hq : Function.Surjective q := primeToRoots_projection_surjective κ F m
  let r := q.comp (ContinuousMonoidHom.toContinuousMonoidHom root)
  have hr : Function.Surjective r := hq.comp root.surjective
  let z := (actualTameQuotientProjection A K Ω Q).hom' (inertiaRepresentative A K Ω Q)
  let P := actualNormalizationWildSubgroup A K Ω Q
  have : P.Normal := actualNormalizationWildSubgroup_normal A K Ω Q
  have : CompactSpace Z := actualTameQuotientGroup_compactSpace A K Ω Q
  have : IsTopologicalGroup Z := inferInstanceAs (IsTopologicalGroup (I ⧸ P))
  have : DiscreteTopology (S.X m) := ⟨rfl⟩
  have hz : (Subgroup.zpowers (r z)).topologicalClosure = ⊤ :=
    (topologicalClosure_zpowers_image_eq_range r z
      (inertiaRepresentative_generates A K Ω Q)).trans (MonoidHom.range_eq_top.mpr hr)
  have hgen (u : S.X m) : u ∈ Subgroup.zpowers (r z) := by
    have hcl : (Subgroup.zpowers (r z)).topologicalClosure ≤ Subgroup.zpowers (r z) :=
      Subgroup.topologicalClosure_minimal _ le_rfl (isClosed_discrete _)
    have hu : u ∈ (Subgroup.zpowers (r z)).topologicalClosure := hz ▸ Subgroup.mem_top u
    exact hcl hu
  have hm : Nat.card (S.X m) = n := HasEnoughRootsOfUnity.natCard_rootsOfUnity F n
  let coord := zmodMulEquivOfGenerator hgen hm
  let asCharacter : S.X m →ₜ* Multiplicative (ZMod n) :=
    { toMonoidHom := coord.symm.toMonoidHom
      continuous_toFun := continuous_of_discreteTopology }
  let image := inertiaImageEquiv A K Ω Q
  have hMark : image z = TamePresentation.closedCyclicGenerator (markedInertia A K Ω Q) := by
    apply Subtype.ext
    change tameInertia A K Ω Q z = markedInertia A K Ω Q
    exact tameInertia_projection A K Ω Q _
  refine ⟨asCharacter.comp (r.comp (ContinuousMonoidHom.toContinuousMonoidHom image.symm)), ?_⟩
  change coord.symm
    (r (image.symm (TamePresentation.closedCyclicGenerator (markedInertia A K Ω Q)))) = _
  rw [← hMark, ContinuousMulEquiv.symm_apply_apply]
  exact zmodMulEquivOfGenerator_symm_apply_generator hgen hm

end JannsenWingberg.LocalTame
