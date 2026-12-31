/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalResidueDegree
public import Nyll.JannsenWingberg.Arithmetic.LocalTameInertia
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.EtaleFundamentalGroups.Inertia.ActualTameQuotientGroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Unramified degree and the original tame inertia kernel -/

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
local notation "T" => TameQuotient A K Ω Q

/-- The intrinsic unramified degree descends through the original wild subgroup. -/
@[expose] noncomputable def degree : T →ₜ* ClassFormation.ZHatMul :=
  ProCGroups.QuotientGroup.liftₜ (wildSubgroup A K Ω Q) (absoluteDegree A K Ω Q) (by
    rw [absoluteDegree_ker]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩)

/-- The descended degree evaluates on the same original Galois representative. -/
theorem degree_projection (g : G) :
    degree A K Ω Q (projection A K Ω Q g) = absoluteDegree A K Ω Q g := rfl

/-- Degree zero in the literal full tame quotient is exactly original tame inertia. -/
theorem degree_ker :
    (degree A K Ω Q).toMonoidHom.ker = (tameInertia A K Ω Q).toMonoidHom.range := by
  apply Subgroup.ext
  intro z
  obtain ⟨g, rfl⟩ := projection_surjective A K Ω Q z
  change absoluteDegree A K Ω Q g = 1 ↔ _
  have h : absoluteDegree A K Ω Q g = 1 ↔
      g ∈ (inertiaInclusion A K Ω Q).toMonoidHom.range := by
    change g ∈ (absoluteDegree A K Ω Q).toMonoidHom.ker ↔ _
    rw [absoluteDegree_ker]
    rfl
  rw [h]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(actualTameQuotientProjection A K Ω Q).hom' x,
      tameInertia_projection A K Ω Q x⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := actualTameQuotientProjection_surjective A K Ω Q y
    change tameInertia A K Ω Q ((actualTameQuotientProjection A K Ω Q).hom' x) =
      projection A K Ω Q g at hy
    rw [tameInertia_projection] at hy
    have hd : absoluteDegree A K Ω Q (inertiaInclusion A K Ω Q x) =
        absoluteDegree A K Ω Q g := congrArg (degree A K Ω Q) hy
    have hx : absoluteDegree A K Ω Q (inertiaInclusion A K Ω Q x) = 1 := by
      change inertiaInclusion A K Ω Q x ∈ (absoluteDegree A K Ω Q).toMonoidHom.ker
      rw [absoluteDegree_ker]
      exact ⟨x, rfl⟩
    exact h.mp (hd.symm.trans hx)

end JannsenWingberg.LocalTame
