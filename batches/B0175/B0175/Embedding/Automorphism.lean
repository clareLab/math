module

public import B0080.Embedding.Main
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace B0175

open B0080

noncomputable section

open MonoidAlgebra GroupApproximation

section Wreath

variable {F : Type*} [Group F]

def wreathAutomorphism (τ : MulAut F) : MulAut (F ≀ᵣ Multiplicative ℤ) :=
  RegularWreathProduct.congr τ (MulEquiv.refl _)

theorem wreathAutomorphism_shift (τ : MulAut F) : wreathAutomorphism τ (shift F) = shift F := by
  ext t
  · simp [wreathAutomorphism, RegularWreathProduct.congr, shift]
  · simp [wreathAutomorphism, RegularWreathProduct.congr, shift]

theorem wreathAutomorphism_powers (τ : MulAut F) (s : F) :
    wreathAutomorphism τ (powerSequence F s) = powerSequence F (τ s) := by
  ext t
  · simp [wreathAutomorphism, RegularWreathProduct.congr, powerSequence]
  · simp [wreathAutomorphism, RegularWreathProduct.congr, powerSequence]

theorem wreathAutomorphism_diagonal (τ : MulAut F) (f : F) :
    wreathAutomorphism τ (constDiagonal F f) = constDiagonal F (τ f) := by
  ext t
  · simp [wreathAutomorphism, RegularWreathProduct.congr, constDiagonal]
  · simp [wreathAutomorphism, RegularWreathProduct.congr, constDiagonal]

theorem powerSequence_conj (k s : F) :
    powerSequence F (k * s * k⁻¹) =
      constDiagonal F k * powerSequence F s * (constDiagonal F k)⁻¹ := by
  ext t
  · simp [powerSequence, constDiagonal, RegularWreathProduct.mul_def, RegularWreathProduct.inv_left,
      conj_zpow]
  · simp [powerSequence, constDiagonal, RegularWreathProduct.mul_def]

theorem map_wreathSubgroup_le {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤)
    {τ : MulAut F} (hτ : ∀ s ∈ S, ∃ k, τ s = k * s * k⁻¹) :
    (wreathSubgroup S).map (wreathAutomorphism τ).toMonoidHom ≤ wreathSubgroup S := by
  rw [wreathSubgroup, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨w, hw, rfl⟩
  simp only [generatingSet, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
    Set.mem_image, Finset.mem_coe] at hw
  rcases hw with rfl | ⟨s, hs, rfl⟩
  · rw [MulEquiv.coe_toMonoidHom, wreathAutomorphism_shift]
    exact shift_mem S
  · obtain ⟨k, hk⟩ := hτ s hs
    rw [MulEquiv.coe_toMonoidHom, wreathAutomorphism_powers, hk, powerSequence_conj]
    exact mul_mem (mul_mem (constDiagonal_mem hS k) (powerSequence_mem hs))
      (inv_mem (constDiagonal_mem hS k))

theorem wreathAutomorphism_symm_apply (τ : MulAut F) (w : F ≀ᵣ Multiplicative ℤ) :
    (wreathAutomorphism τ).symm w = wreathAutomorphism τ.symm w := by
  ext t
  · simp [wreathAutomorphism, RegularWreathProduct.congr]
  · simp [wreathAutomorphism, RegularWreathProduct.congr]

theorem map_wreathSubgroup_eq {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤)
    {τ : MulAut F} (hτ : ∀ s ∈ S, ∃ k, τ s = k * s * k⁻¹)
    (hτ' : ∀ s ∈ S, ∃ k, τ.symm s = k * s * k⁻¹) :
    (wreathSubgroup S).map (wreathAutomorphism τ).toMonoidHom = wreathSubgroup S := by
  refine le_antisymm (map_wreathSubgroup_le hS hτ) fun w hw => ?_
  refine ⟨(wreathAutomorphism τ).symm w, ?_, MulEquiv.apply_symm_apply _ w⟩
  rw [wreathAutomorphism_symm_apply]
  exact map_wreathSubgroup_le hS hτ' (Subgroup.mem_map_of_mem _ hw)

def embeddingAutomorphism {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤)
    {τ : MulAut F} (hτ : ∀ s ∈ S, ∃ k, τ s = k * s * k⁻¹)
    (hτ' : ∀ s ∈ S, ∃ k, τ.symm s = k * s * k⁻¹) : MulAut (wreathSubgroup S) :=
  ((wreathAutomorphism τ).subgroupMap (wreathSubgroup S)).trans
    (MulEquiv.subgroupCongr (map_wreathSubgroup_eq hS hτ hτ'))

theorem coe_embeddingAutomorphism {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤)
    {τ : MulAut F} (hτ : ∀ s ∈ S, ∃ k, τ s = k * s * k⁻¹)
    (hτ' : ∀ s ∈ S, ∃ k, τ.symm s = k * s * k⁻¹) (w : wreathSubgroup S) :
    (embeddingAutomorphism hS hτ hτ' w : F ≀ᵣ Multiplicative ℤ) = wreathAutomorphism τ w :=
  rfl

theorem embeddingAutomorphism_embedding {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤)
    {τ : MulAut F} (hτ : ∀ s ∈ S, ∃ k, τ s = k * s * k⁻¹)
    (hτ' : ∀ s ∈ S, ∃ k, τ.symm s = k * s * k⁻¹) (f : F) :
    embeddingAutomorphism hS hτ hτ' (diagonalEmbedding hS f) = diagonalEmbedding hS (τ f) := by
  apply Subtype.ext
  rw [coe_embeddingAutomorphism, diagonalEmbedding_val, diagonalEmbedding_val,
    wreathAutomorphism_diagonal]

end Wreath

section Kernel

variable (p : ℕ) [Fact p.Prime] (P : Type) [Group P]

theorem augmentation_domCongr (e : MulAut P) (x : MonoidAlgebra (ZMod p) P) :
    augmentation (ZMod p) P (domCongr (ZMod p) (ZMod p) e x) = augmentation (ZMod p) P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single a r => rw [domCongr_single, augmentation_single, augmentation_single]

abbrev groupRingAutomorphism (e : MulAut P) :
    MonoidAlgebra (ZMod p) P ≃+* MonoidAlgebra (ZMod p) P :=
  (domCongr (ZMod p) (ZMod p) e).toRingEquiv

theorem elementaryGroupMap_coefficientEquiv (e : MulAut P)
    (g : elementaryGroup (Fin 3) (MonoidAlgebra (ZMod p) P)) :
    elementaryGroupMap (augmentation (ZMod p) P)
      (elementaryCoefficientEquiv (groupRingAutomorphism p P e) g) =
      elementaryGroupMap (augmentation (ZMod p) P) g := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  exact augmentation_domCongr p P e _

theorem map_augmentationKernel_le (e : MulAut P) :
    (augmentationKernel p P).map
      (elementaryCoefficientEquiv (groupRingAutomorphism p P e)).toMonoidHom ≤
        augmentationKernel p P := by
  rintro _ ⟨g, hg, rfl⟩
  show _ ∈ (elementaryGroupMap (augmentation (ZMod p) P)).ker
  rw [MonoidHom.mem_ker, MulEquiv.coe_toMonoidHom, elementaryGroupMap_coefficientEquiv]
  exact hg

theorem map_augmentationKernel_eq (e : MulAut P) :
    (augmentationKernel p P).map
      (elementaryCoefficientEquiv (groupRingAutomorphism p P e)).toMonoidHom =
        augmentationKernel p P := by
  refine le_antisymm (map_augmentationKernel_le p P e) fun g hg => ?_
  refine ⟨(elementaryCoefficientEquiv (groupRingAutomorphism p P e)).symm g, ?_,
    MulEquiv.apply_symm_apply _ g⟩
  show _ ∈ (elementaryGroupMap (augmentation (ZMod p) P)).ker
  rw [MonoidHom.mem_ker, ← elementaryGroupMap_coefficientEquiv p P e, MulEquiv.apply_symm_apply]
  exact hg

def kernelAutomorphism (e : MulAut P) : MulAut (augmentationKernel p P) :=
  ((elementaryCoefficientEquiv (groupRingAutomorphism p P e)).subgroupMap
    (augmentationKernel p P)).trans (MulEquiv.subgroupCongr (map_augmentationKernel_eq p P e))

theorem matrixEntry_kernelAutomorphism (e : MulAut P) (g : augmentationKernel p P) (a b : Fin 3) :
    matrixEntry p P (kernelAutomorphism p P e g) a b =
      domCongr (ZMod p) (ZMod p) e (matrixEntry p P g a b) :=
  rfl

theorem kernelAutomorphism_diagonalUnitEmbedding {F : Type*} [Group F] (ι₀ : F →* P)
    (hcomm : ∀ f, ι₀ f ∈ commutator P) (e : MulAut P) (τ : MulAut F)
    (h : ∀ f, e (ι₀ f) = ι₀ (τ f)) (f : F) :
    kernelAutomorphism p P e (diagonalUnitEmbedding p P ι₀ hcomm f) =
      diagonalUnitEmbedding p P ι₀ hcomm (τ f) := by
  refine ext_matrixEntry p P fun a b => ?_
  rw [matrixEntry_kernelAutomorphism, matrixEntry_diagonalUnitEmbedding,
    matrixEntry_diagonalUnitEmbedding]
  split_ifs
  · rw [domCongr_single, h]
  · exact map_one _
  · exact map_zero _

end Kernel

end

end B0175
