/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalWildImageTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildSubgroup
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

/-! # The literal tame quotient of the original local Galois group

The subgroup is the original wild inertia image. Its proved normality and
closedness give the profinite quotient and its literal continuous projection.
-/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory EtaleFundamentalGroups.Inertia

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

/-- The literal image of original wild inertia in the original Galois group. -/
noncomputable abbrev wildSubgroup : Subgroup Gal(Ω/K) :=
  (actualNormalizationWildSubgroup A K Ω Q).map
    (actualNormalizationInertiaInclusion A K Ω Q).hom'

variable [IsLocalRing (normalizationCommAlgCat A Ω).carrier]

/-- Local normalization makes this same original wild image normal. -/
instance wildSubgroup_normal : (wildSubgroup A K Ω Q).Normal :=
  normalizationWildImage_normal_of_local A K Ω Q

/-- The quotient by the original wild subgroup, with its quotient topology. -/
abbrev TameQuotient := Gal(Ω/K) ⧸ wildSubgroup A K Ω Q

instance tameQuotient_t2Space : T2Space (TameQuotient A K Ω Q) := by
  have : IsClosed (wildSubgroup A K Ω Q : Set Gal(Ω/K)) :=
    normalizationWildImage_isClosed A K Ω Q
  infer_instance

instance tameQuotient_totallyDisconnectedSpace :
    TotallyDisconnectedSpace (TameQuotient A K Ω Q) := by
  have : T2Space Gal(Ω/K) := krullTopology_t2
  exact ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
    (normalizationWildImage_isClosed A K Ω Q)

/-- The literal continuous projection onto the original tame quotient. -/
@[expose] noncomputable def projection : Gal(Ω/K) →ₜ* TameQuotient A K Ω Q where
  toMonoidHom := QuotientGroup.mk' (wildSubgroup A K Ω Q)
  continuous_toFun := QuotientGroup.continuous_mk

/-- Every element of the tame quotient has an original Galois representative. -/
theorem projection_surjective : Function.Surjective (projection A K Ω Q) :=
  QuotientGroup.mk'_surjective (wildSubgroup A K Ω Q)

end JannsenWingberg.LocalTame
