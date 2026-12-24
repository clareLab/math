module

public import B0103.Augmentation.Characters
public import Mathlib.Algebra.Module.CharacterModule

@[expose] public section

namespace B0103

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

omit [AddCommGroup A] in
theorem ringFunctional_add_fun (f g : A → B) (y : AddMonoidAlgebra ℤ A) :
    ringFunctional (f + g) y = ringFunctional f y + ringFunctional g y := by
  refine AddMonoidAlgebra.induction_linear (motive := fun y : AddMonoidAlgebra ℤ A =>
    ringFunctional (f + g) y = ringFunctional f y + ringFunctional g y) y ?_ ?_ ?_
  · simp only [map_zero, add_zero]
  · intro u v hu hv
    rw [map_add, map_add, map_add, hu, hv]
    abel
  · intro a c
    rw [ringFunctional_single, ringFunctional_single, ringFunctional_single, Pi.add_apply,
      smul_add]

omit [AddCommGroup A] in
theorem ringFunctional_zero_fun (y : AddMonoidAlgebra ℤ A) :
    ringFunctional (0 : A → B) y = 0 := by
  refine AddMonoidAlgebra.induction_linear (motive := fun y : AddMonoidAlgebra ℤ A =>
    ringFunctional (0 : A → B) y = 0) y ?_ ?_ ?_
  · exact map_zero _
  · intro u v hu hv
    rw [map_add, hu, hv, add_zero]
  · intro a c
    rw [ringFunctional_single, Pi.zero_apply, smul_zero]

noncomputable def ringFunctionalHom (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    (A → B) →+ (AddMonoidAlgebra ℤ A →+ B) where
  toFun := ringFunctional
  map_zero' := AddMonoidHom.ext ringFunctional_zero_fun
  map_add' f g := AddMonoidHom.ext (ringFunctional_add_fun f g)

theorem ringFunctionalHom_apply (f : A → B) : ringFunctionalHom A B f = ringFunctional f := rfl

theorem ringFunctional_one (f : A → B) : ringFunctional f 1 = f 0 := by
  rw [AddMonoidAlgebra.one_def, ringFunctional_single, one_smul]

theorem ringFunctional_nsmul_fun (f : A → B) (m : ℕ) (y : AddMonoidAlgebra ℤ A) :
    ringFunctional (m • f) y = m • ringFunctional f y := by
  have h := map_nsmul (ringFunctionalHom A B) m f
  rw [ringFunctionalHom_apply, ringFunctionalHom_apply] at h
  rw [h, AddMonoidHom.nsmul_apply]

theorem ringFunctional_sum_fun {ι : Type*} (s : Finset ι) (f : ι → A → B)
    (y : AddMonoidAlgebra ℤ A) :
    ringFunctional (∑ i ∈ s, f i) y = ∑ i ∈ s, ringFunctional (f i) y := by
  have h := map_sum (ringFunctionalHom A B) f s
  rw [ringFunctionalHom_apply] at h
  rw [h, AddMonoidHom.finsetSum_apply]
  rfl

theorem pow_toAddSubgroup_le {a b : ℕ} (h : a ≤ b) :
    (augmentationIdeal A ^ b).toAddSubgroup ≤ (augmentationIdeal A ^ a).toAddSubgroup :=
  fun x hx => by
    rw [Submodule.mem_toAddSubgroup] at hx ⊢
    exact Ideal.pow_le_pow_right h hx

noncomputable def quotientFunctional (a : ℕ) {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f) :
    augmentationQuotient A a (k + 1) →+ B :=
  QuotientAddGroup.lift _ ((ringFunctional f).comp (augmentationIdeal A ^ a).toAddSubgroup.subtype)
    fun y hy => AddMonoidHom.mem_ker.2 (ringFunctional_eq_zero_of_mem_pow hf
      (by rwa [AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup] at hy))

theorem quotientFunctional_mk (a : ℕ) {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f)
    (y : ↥(augmentationIdeal A ^ a).toAddSubgroup) :
    quotientFunctional a hf (QuotientAddGroup.mk y) = ringFunctional f y :=
  rfl

theorem quotientFunctional_add (a : ℕ) {k : ℕ} {f g : A → B} (hf : HasDegreeAtMost k f)
    (hg : HasDegreeAtMost k g) (z : augmentationQuotient A a (k + 1)) :
    quotientFunctional a (hf.add hg) z = quotientFunctional a hf z + quotientFunctional a hg z := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [quotientFunctional_mk, quotientFunctional_mk, quotientFunctional_mk, ringFunctional_add_fun]

theorem quotientFunctional_nsmul (a : ℕ) {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f) (m : ℕ)
    (z : augmentationQuotient A a (k + 1)) :
    quotientFunctional a (hf.nsmul m) z = m • quotientFunctional a hf z := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [quotientFunctional_mk, quotientFunctional_mk, ringFunctional_nsmul_fun]

theorem quotientFunctional_congr (a : ℕ) {k : ℕ} {f g : A → B} (hf : HasDegreeAtMost k f)
    (hg : HasDegreeAtMost k g) (h : f = g) (z : augmentationQuotient A a (k + 1)) :
    quotientFunctional a hf z = quotientFunctional a hg z := by
  subst h
  rfl

theorem quotientFunctional_eq_zero_of_hasDegreeAtMost {a k : ℕ} (ha : 1 ≤ a) {f : A → B}
    (hf : HasDegreeAtMost k f) (hf' : HasDegreeAtMost (a - 1) f)
    (z : augmentationQuotient A a (k + 1)) : quotientFunctional a hf z = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [quotientFunctional_mk]
  refine ringFunctional_eq_zero_of_mem_pow hf' ?_
  have hy := y.2
  rw [Submodule.mem_toAddSubgroup] at hy
  rwa [Nat.sub_add_cancel ha]

noncomputable def layerInclusion (A : Type*) [AddCommGroup A] {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    augmentationQuotient A a b →+ augmentationQuotient A 1 b :=
  QuotientAddGroup.map _ _ (AddSubgroup.inclusion (pow_toAddSubgroup_le ha)) fun y hy => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    exact hy

theorem layerInclusion_mk {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    (y : ↥(augmentationIdeal A ^ a).toAddSubgroup) :
    layerInclusion A ha b (QuotientAddGroup.mk y) =
      QuotientAddGroup.mk (AddSubgroup.inclusion (pow_toAddSubgroup_le ha) y) :=
  rfl

theorem layerInclusion_injective {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Function.Injective (layerInclusion A ha b) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [layerInclusion_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hz
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact hz

theorem quotientFunctional_augmentationClass {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f)
    (x : A) :
    quotientFunctional 1 hf (augmentationClass k (AddMonoidAlgebra.single x 1)) = f x - f 0 := by
  rw [augmentationClass, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    quotientFunctional_mk]
  show ringFunctional f (AddMonoidAlgebra.single x 1 -
    augmentationMap A (AddMonoidAlgebra.single x 1) • 1) = _
  rw [augmentationMap_single, one_smul, map_sub, ringFunctional_single, one_smul,
    ringFunctional_one]

theorem quotientFunctional_characterMap {k : ℕ} (χ : augmentationQuotient A 1 (k + 1) →+ B)
    (z : augmentationQuotient A 1 (k + 1)) :
    quotientFunctional 1 (hasDegreeAtMost_characterMap χ) z = χ z := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [quotientFunctional_mk, ringFunctional_characterMap, AddMonoidHom.comp_apply,
    augmentationClass, AddMonoidHom.comp_apply, toAugmentation_of_mem y.2]
  rfl

theorem quotientFunctional_characterMap_layer {d : ℕ} (hd : 1 ≤ d)
    (χ : augmentationQuotient A 1 (d + 1) →+ B) (z : augmentationQuotient A d (d + 1)) :
    quotientFunctional d (hasDegreeAtMost_characterMap χ) z =
      χ (layerInclusion A hd (d + 1) z) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [layerInclusion_mk, ← quotientFunctional_characterMap χ]
  rfl

noncomputable def ratCircleHom : AddCircle (1 : ℚ) →+ UnitAddCircle :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom fun x hx => by
    rw [AddSubgroup.mem_comap]
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp⟩

theorem ratCircleHom_coe (q : ℚ) :
    ratCircleHom (q : AddCircle (1 : ℚ)) = ((q : ℝ) : UnitAddCircle) :=
  rfl

theorem ratCircleHom_injective : Function.Injective ratCircleHom := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective a
  have h : ((q : ℝ) : UnitAddCircle) = 0 := ha
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  have hq : ((m : ℚ) : ℝ) = (q : ℝ) := by
    rw [zsmul_eq_mul, mul_one] at hm
    exact_mod_cast hm
  have hq' : (m : ℚ) = q := by exact_mod_cast hq
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨m, by rw [zsmul_eq_mul, mul_one, hq']⟩

noncomputable def realCharacter {X : Type*} [AddCommGroup X] (c : CharacterModule X) :
    X →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun x => ratCircleHom (c x)) fun a b => by rw [map_add, map_add]

theorem realCharacter_apply {X : Type*} [AddCommGroup X] (c : CharacterModule X) (x : X) :
    realCharacter c x = ratCircleHom (c x) :=
  rfl

theorem eq_zero_of_forall_quotientFunctional {k : ℕ} {z : augmentationQuotient A 1 (k + 1)}
    (h : ∀ (P : A → UnitAddCircle) (hP : HasDegreeAtMost k P), P 0 = 0 →
      quotientFunctional 1 hP z = 0) : z = 0 := by
  by_contra hz
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hz
  have h1 := h (characterMap (realCharacter c)) (hasDegreeAtMost_characterMap _)
    (characterMap_zero _)
  rw [quotientFunctional_characterMap, realCharacter_apply] at h1
  exact hc (ratCircleHom_injective (h1.trans (map_zero ratCircleHom).symm))

end B0103
