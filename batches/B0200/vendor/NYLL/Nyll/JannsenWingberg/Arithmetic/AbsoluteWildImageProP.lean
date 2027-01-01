/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildProP
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildTopology
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.FieldTheory.Galois.Profinite

/-! # Pro-p structure of the original wild image in the actual Galois group -/

public section

namespace JannsenWingberg

open EtaleFundamentalGroups.Inertia SchemeTheory

universe u v w

/-- The image of the original wild inertia in the actual ambient Galois
group is pro-p for the inherited Krull topology. Its source and image are
identified through the literal inclusion, without replacing the wild group. -/
theorem normalizationWildImage_hasPGroupOpenNormalBasis
    (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L]
    (Q : Ideal (normalizationCommAlgCat A L).carrier) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p] :
    ProCGroups.ProC.HasPGroupOpenNormalBasis p
      ((actualNormalizationWildSubgroup A K L Q).map
        (actualNormalizationInertiaInclusion A K L Q).hom') := by
  let P := actualNormalizationWildSubgroup A K L Q
  let W : Subgroup Gal(L/K) := P.map (actualNormalizationInertiaInclusion A K L Q).hom'
  let f : (actualNormalizationInertiaGroup A K L Q).carrier →ₜ* Gal(L/K) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion A K L Q).hom'
      continuous_toFun := by
        change Continuous (actualNormalizationInertiaElement A K L Q)
        exact continuous_induced_dom }
  have hf (x : P) : f x.val ∈ W := ⟨x.val, x.property, rfl⟩
  let fP : P →ₜ* W :=
    { toMonoidHom := (f.toMonoidHom.comp P.subtype).codRestrict W hf
      continuous_toFun :=
        (f.continuous_toFun.comp continuous_subtype_val).subtype_mk hf }
  have hSurjective : Function.Surjective fP := by
    intro x
    obtain ⟨y, hy, h⟩ := x.property
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  have hInjective : Function.Injective fP := by
    intro x y h
    apply Subtype.ext
    exact Subtype.ext (congrArg (fun t : W => t.val) h)
  have : CompactSpace P := actualNormalizationWildGroup_compactSpace A K L Q
  have : T2Space Gal(L/K) := krullTopology_t2
  let e := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 fP.toMonoidHom
    fP.continuous_toFun ⟨hInjective, hSurjective⟩
  exact ProCGroups.ProC.HasOpenNormalBasisInClass.ofContinuousMulEquiv
    (actualNormalizationWildGroup_hasPGroupOpenNormalBasis A K L Q p) e

end JannsenWingberg
