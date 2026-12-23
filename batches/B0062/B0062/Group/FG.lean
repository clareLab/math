module

public import B0062.Group.Ambient
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace B0062

open Statements Multiplicative

noncomputable section

def genU : Finset U :=
  {sgen, ι₀ (vHom (ofAdd (Pi.single 0 1))), ι₀ (vHom (ofAdd (Pi.single 1 1))),
    ι₀ (vHom (ofAdd (Pi.single 2 1))), ι₀ (tHom (ofAdd 1))}

def genV : Finset V := genU.image ιV ∪ Finset.univ.image yhat

theorem closure_genU : Subgroup.closure (genU : Set U) = ⊤ := by
  set H := Subgroup.closure (genU : Set U)
  have hmem : ∀ g ∈ genU, g ∈ H := fun g hg => Subgroup.subset_closure hg
  have hs : sgen ∈ H := hmem _ (by simp [genU])
  have he : ∀ i : Fin 3, ι₀ (vHom (ofAdd (Pi.single i 1))) ∈ H := by
    intro i
    fin_cases i <;> exact hmem _ (by simp [genU])
  have hh : ι₀ (tHom (ofAdd 1)) ∈ H := hmem _ (by simp [genU])
  have hv1 : ∀ (k : ℕ) (i : Fin 3), ι₀ (vHom (ofAdd (half ^ k • Pi.single i 1))) ∈ H := by
    intro k i
    rw [← dilation_inv_pow_vHom, ← sgen_inv_pow_conj]
    exact H.mul_mem (H.mul_mem (H.pow_mem (H.inv_mem hs) k) (he i))
      (H.inv_mem (H.pow_mem (H.inv_mem hs) k))
  have hv2 : ∀ (c : D) (i : Fin 3), ι₀ (vHom (ofAdd (c • Pi.single i 1))) ∈ H := by
    intro c i
    obtain ⟨k, m, rfl⟩ := exists_eq_intCast_mul_half_pow c
    rw [mul_smul, Int.cast_smul_eq_zsmul D, ofAdd_zsmul, map_zpow, map_zpow]
    exact H.zpow_mem (hv1 k i) m
  have hv : ∀ v : Fin 3 → D, ι₀ (vHom (ofAdd v)) ∈ H := by
    intro v
    have hd : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      funext j
      fin_cases j <;> simp
    rw [hd]
    simp only [ofAdd_add, map_mul]
    exact H.mul_mem (H.mul_mem (hv2 _ 0) (hv2 _ 1)) (hv2 _ 2)
  have ht : ∀ t : D, ι₀ (tHom (ofAdd t)) ∈ H := by
    intro t
    obtain ⟨k, m, rfl⟩ := exists_eq_intCast_mul_half_pow t
    have h1 : ι₀ (tHom (ofAdd (half ^ k))) ∈ H := by
      have h2 := sgen_pow_conj k (tHom (ofAdd 1))
      rw [dilation_pow_tHom, mul_one] at h2
      rw [← h2]
      exact H.mul_mem (H.mul_mem (H.pow_mem hs k) hh) (H.inv_mem (H.pow_mem hs k))
    rw [← zsmul_eq_mul, ofAdd_zsmul, map_zpow, map_zpow]
    exact H.zpow_mem h1 m
  have hz : ∀ z : Z, ι₀ (zeta (ofAdd z)) ∈ H := by
    intro z
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
    have h2 := commutator_vHom_tHom w 1
    rw [one_smul] at h2
    rw [← h2, map_commutatorElement, commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hv w) (ht 1)) (H.inv_mem (hv w))) (H.inv_mem (ht 1))
  have hx : ∀ x : Heis, ι₀ x ∈ H := by
    intro x
    rw [eq_vHom_mul_tHom_mul_zeta x, map_mul, map_mul]
    exact H.mul_mem (H.mul_mem (hv _) (ht _)) (hz _)
  have hr : ∀ g : Multiplicative ℤ, (SemidirectProduct.inr g : U) ∈ H := by
    intro g
    have hg : ofAdd (1 : ℤ) ^ toAdd g = g := by
      apply toAdd.injective
      simp
    rw [← hg, map_zpow]
    exact H.zpow_mem hs _
  rw [eq_top_iff]
  intro u _
  rw [← SemidirectProduct.inl_left_mul_inr_right u]
  exact H.mul_mem (hx _) (hr _)

theorem closure_genV : Subgroup.closure (genV : Set V) = ⊤ := by
  set H := Subgroup.closure (genV : Set V)
  have hU : ∀ u : U, ιV u ∈ H := by
    have hle : Subgroup.closure (genU : Set U) ≤ H.comap ιV := by
      rw [Subgroup.closure_le]
      intro u hu
      exact Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
    intro u
    exact hle (by rw [closure_genU]; exact Subgroup.mem_top u)
  have hF : ∀ w : FreeGroup (Fin 4), (SemidirectProduct.inr w : V) ∈ H := by
    have hle : Subgroup.closure (Set.range (FreeGroup.of : Fin 4 → FreeGroup (Fin 4))) ≤
        H.comap SemidirectProduct.inr := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure
        (Finset.mem_union_right _ (Finset.mem_image_of_mem yhat (Finset.mem_univ i)))
    intro w
    exact hle (by rw [FreeGroup.closure_range_of]; exact Subgroup.mem_top w)
  rw [eq_top_iff]
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact H.mul_mem (hU _) (hF _)

theorem fg_U : Group.FG U := Group.isMulFG_iff.mpr ⟨genU, closure_genU⟩

theorem fg_V : Group.FG V := Group.isMulFG_iff.mpr ⟨genV, closure_genV⟩

end

end B0062
