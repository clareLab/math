module

public import B0103.Augmentation.Functional
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

namespace B0103

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem mem_augmentationIdeal_pow_one {y : AddMonoidAlgebra ℤ A} :
    y ∈ (augmentationIdeal A ^ 1).toAddSubgroup ↔ augmentationMap A y = 0 := by
  rw [Submodule.mem_toAddSubgroup, pow_one, mem_augmentationIdeal]

noncomputable def toAugmentation (A : Type*) [AddCommGroup A] :
    AddMonoidAlgebra ℤ A →+ ↥(augmentationIdeal A ^ 1).toAddSubgroup where
  toFun y := ⟨y - augmentationMap A y • 1, by
    rw [mem_augmentationIdeal_pow_one, map_sub, map_zsmul, map_one, smul_eq_mul, mul_one,
      sub_self]⟩
  map_zero' := by
    ext
    simp
  map_add' y z := by
    ext
    simp only [map_add, add_smul, AddSubgroup.coe_add]
    abel

theorem toAugmentation_of_mem {y : AddMonoidAlgebra ℤ A}
    (hy : y ∈ (augmentationIdeal A ^ 1).toAddSubgroup) : toAugmentation A y = ⟨y, hy⟩ := by
  ext
  simp [toAugmentation, (mem_augmentationIdeal_pow_one.1 hy)]

noncomputable def augmentationClass (k : ℕ) :
    AddMonoidAlgebra ℤ A →+ augmentationQuotient A 1 (k + 1) :=
  (QuotientAddGroup.mk' _).comp (toAugmentation A)

noncomputable def characterMap {k : ℕ} (χ : augmentationQuotient A 1 (k + 1) →+ B) : A → B :=
  fun x => χ (augmentationClass k (AddMonoidAlgebra.single x 1))

theorem ringFunctional_characterMap {k : ℕ} (χ : augmentationQuotient A 1 (k + 1) →+ B) :
    ringFunctional (characterMap χ) = χ.comp (augmentationClass k) := by
  refine AddMonoidAlgebra.addMonoidHom_ext fun x c => ?_
  have h : (AddMonoidAlgebra.single x c : AddMonoidAlgebra ℤ A) =
      c • AddMonoidAlgebra.single x (1 : ℤ) := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [AddMonoidHom.comp_apply, h]
  simp only [map_zsmul, ringFunctional_single, one_smul]
  rfl

theorem augmentationClass_eq_zero {k : ℕ} {y : AddMonoidAlgebra ℤ A}
    (hy : y ∈ augmentationIdeal A ^ (k + 1)) : augmentationClass k y = 0 := by
  have hy1 : y ∈ (augmentationIdeal A ^ 1).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup]
    exact Ideal.pow_le_pow_right (by omega) hy
  rw [augmentationClass, AddMonoidHom.comp_apply, toAugmentation_of_mem hy1,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    Submodule.mem_toAddSubgroup]
  exact hy

theorem hasDegreeAtMost_characterMap {k : ℕ} (χ : augmentationQuotient A 1 (k + 1) →+ B) :
    HasDegreeAtMost k (characterMap χ) := by
  intro h x
  rw [← ringFunctional_mul_prod, ringFunctional_characterMap, AddMonoidHom.comp_apply,
    augmentationClass_eq_zero, map_zero]
  have := prod_differenceElement_mem_pow (List.ofFn h)
  rw [List.length_ofFn] at this
  exact Ideal.mul_mem_left _ _ this

theorem augmentationClass_one (k : ℕ) : augmentationClass (A := A) k 1 = 0 := by
  have h : toAugmentation A 1 = 0 := by
    ext
    simp [toAugmentation]
  rw [augmentationClass, AddMonoidHom.comp_apply, h, map_zero]

theorem characterMap_zero {k : ℕ} (χ : augmentationQuotient A 1 (k + 1) →+ B) :
    characterMap χ 0 = 0 := by
  rw [characterMap, ← AddMonoidAlgebra.one_def, augmentationClass_one, map_zero]

end B0103
