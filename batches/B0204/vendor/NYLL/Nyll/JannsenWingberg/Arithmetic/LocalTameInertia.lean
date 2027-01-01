/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalNormalizationInertiaAction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualTameQuotientGroup
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Original tame inertia inside the literal full tame quotient -/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory EtaleFundamentalGroups.Inertia

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "G" => Gal(Ω/K)
local notation "I" => GrpCat.carrier (actualNormalizationInertiaGroup A K Ω Q)
local notation "P" => actualNormalizationWildSubgroup A K Ω Q
local notation "Z" => GrpCat.carrier (actualTameQuotientGroup A K Ω Q)
local notation "T" => TameQuotient A K Ω Q

/-- The literal original inertia inclusion with its inherited Krull continuity. -/
@[expose] noncomputable def inertiaInclusion : I →ₜ* G where
  toMonoidHom := (actualNormalizationInertiaInclusion A K Ω Q).hom'
  continuous_toFun := by
    change Continuous (actualNormalizationInertiaElement A K Ω Q)
    exact continuous_induced_dom

/-- The original inclusion reflects membership in its actual wild image. -/
theorem inertiaInclusion_mem_wild_iff (x : I) :
    inertiaInclusion A K Ω Q x ∈ wildSubgroup A K Ω Q ↔ x ∈ P := by
  exact Subgroup.mem_map_iff_mem
    (f := (inertiaInclusion A K Ω Q).toMonoidHom) Subtype.val_injective

variable [IsLocalRing (normalizationCommAlgCat A Ω).carrier]

/-- The original quotient of inertia maps into the literal full tame quotient. -/
@[expose] noncomputable def tameInertia : Z →ₜ* T := by
  have : (P).Normal := actualNormalizationWildSubgroup_normal A K Ω Q
  change (I ⧸ P) →ₜ* T
  let f := (projection A K Ω Q).comp (inertiaInclusion A K Ω Q)
  exact ProCGroups.QuotientGroup.liftₜ P f (fun x hx =>
    (QuotientGroup.eq_one_iff (inertiaInclusion A K Ω Q x)).2
      ((inertiaInclusion_mem_wild_iff A K Ω Q x).2 hx))

/-- Tame inertia retains the same original Galois representative. -/
theorem tameInertia_projection (x : I) :
    tameInertia A K Ω Q ((actualTameQuotientProjection A K Ω Q).hom' x) =
      projection A K Ω Q (inertiaInclusion A K Ω Q x) := rfl

/-- The original inertia quotient embeds into the full actual tame quotient. -/
theorem tameInertia_injective : Function.Injective (tameInertia A K Ω Q) := by
  apply (injective_iff_map_eq_one (tameInertia A K Ω Q)).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := actualTameQuotientProjection_surjective A K Ω Q x
  change tameInertia A K Ω Q ((actualTameQuotientProjection A K Ω Q).hom' y) = 1 at hx
  rw [tameInertia_projection] at hx
  have hy := (QuotientGroup.eq_one_iff (inertiaInclusion A K Ω Q y)).mp hx
  apply MonoidHom.mem_ker.mp
  rw [actualTameQuotientProjection_ker]
  exact (inertiaInclusion_mem_wild_iff A K Ω Q y).1 hy

end JannsenWingberg.LocalTame
