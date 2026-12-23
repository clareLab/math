module

public import B0079.Rank.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0079

open Module

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y] {ι : Type*}

theorem ncRank_dualMap (M : ι → X →ₗ[K] Y) :
    ncRank (fun a => (M a).dualMap) = ncRank M := by
  have dX : finrank K (Module.Dual K X) = finrank K X := Subspace.dual_finrank_eq
  have dY : finrank K (Module.Dual K Y) = finrank K Y := Subspace.dual_finrank_eq
  apply le_antisymm
  · obtain ⟨U, hU⟩ := exists_ncRank_eq M
    have h := ncRank_le_of_mapsTo (fun a => (M a).dualMap) (imageSum M U).dualAnnihilator
      U.dualAnnihilator fun a φ hφ => by
        rw [Submodule.mem_dualAnnihilator] at hφ ⊢
        intro u hu
        rw [LinearMap.dualMap_apply]
        exact hφ _ (apply_mem_imageSum M a hu)
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (imageSum M U)
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have h4 := Submodule.finrank_le U
    have h5 := Submodule.finrank_le (imageSum M U)
    omega
  · obtain ⟨U, hU⟩ := exists_ncRank_eq (fun a => (M a).dualMap)
    have h := ncRank_le_of_mapsTo M
      (imageSum (fun a => (M a).dualMap) U).dualCoannihilator U.dualCoannihilator
      fun a x hx => by
        rw [Submodule.mem_dualCoannihilator] at hx ⊢
        intro φ hφ
        have h' := hx _ (apply_mem_imageSum (fun a => (M a).dualMap) a hφ)
        rwa [LinearMap.dualMap_apply] at h'
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq
      (imageSum (fun a => (M a).dualMap) U)
    have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq U
    have h4 := Submodule.finrank_le U
    have h5 := Submodule.finrank_le (imageSum (fun a => (M a).dualMap) U)
    omega

end B0079
