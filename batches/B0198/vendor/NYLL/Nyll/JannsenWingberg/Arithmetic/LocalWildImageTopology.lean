/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaCompact
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildDecompositionNormal
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildTopology
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.FieldTheory.Galois.Profinite

/-! # The original wild image as a closed normal subgroup -/

@[expose] public section

namespace JannsenWingberg

open SchemeTheory EtaleFundamentalGroups.Inertia

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

/-- Full original decomposition transports the existing wild normality to
its literal image in the original ambient Galois group. -/
theorem normalizationWildImage_normal_of_local
    [IsLocalRing (normalizationCommAlgCat A Ω).carrier] :
    ((actualNormalizationWildSubgroup A K Ω Q).map
      (actualNormalizationInertiaInclusion A K Ω Q).hom').Normal := by
  have hNormal := (actualNormalizationWildSubgroup_normal_in_decomposition A K Ω Q).map
    (normalizationDecompositionInclusion A K Ω Q)
    (normalizationDecompositionEquivOfLocal A K Ω Q).surjective
  rw [Subgroup.map_map] at hNormal
  exact hNormal

/-- The original wild image is closed for the original Krull topology,
by compactness of the original wild subgroup and its continuous inclusion. -/
theorem normalizationWildImage_isClosed :
    IsClosed (((actualNormalizationWildSubgroup A K Ω Q).map
      (actualNormalizationInertiaInclusion A K Ω Q).hom' : Subgroup Gal(Ω/K)) :
        Set Gal(Ω/K)) := by
  let I := (actualNormalizationInertiaGroup A K Ω Q).carrier
  let P := actualNormalizationWildSubgroup A K Ω Q
  let f : I →ₜ* Gal(Ω/K) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion A K Ω Q).hom'
      continuous_toFun := by
        change Continuous (actualNormalizationInertiaElement A K Ω Q)
        exact continuous_induced_dom }
  have : T2Space Gal(Ω/K) := krullTopology_t2
  have : CompactSpace I := actualNormalizationInertia_compactSpace A K Ω Q
  have hCompact : IsCompact (P : Set I) :=
    (actualNormalizationWildSubgroup_isClosed A K Ω Q).isCompact
  exact (hCompact.image f.continuous_toFun).isClosed

end JannsenWingberg
