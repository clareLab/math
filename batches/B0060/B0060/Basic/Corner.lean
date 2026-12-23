module

public import B0060.Basic.Models

@[expose] public section

namespace B0060

open Statements
open scoped ComplexOrder

universe u

section Corner

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {P : 𝒜}

theorem corner_left (hP : IsStarProjection P) {a : 𝒜} (ha : P * a * P = a) : P * a = a := by
  calc P * a = P * (P * a * P) := by rw [ha]
    _ = P * P * a * P := by simp only [mul_assoc]
    _ = a := by rw [hP.isIdempotentElem.eq, ha]

theorem corner_right (hP : IsStarProjection P) {a : 𝒜} (ha : P * a * P = a) : a * P = a := by
  calc a * P = P * a * P * P := by rw [ha]
    _ = P * a * (P * P) := by simp only [mul_assoc]
    _ = a := by rw [hP.isIdempotentElem.eq, ha]

theorem corner_self (hP : IsStarProjection P) : P * P * P = P := by
  rw [hP.isIdempotentElem.eq, hP.isIdempotentElem.eq]

def cornerSub (P : 𝒜) (hP : IsStarProjection P) : NonUnitalStarSubalgebra ℂ 𝒜 where
  carrier := {a | P * a * P = a}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [mul_add, add_mul, ha, hb]
  zero_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [← mul_assoc, corner_left hP ha, mul_assoc, corner_right hP hb]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [mul_smul_comm, smul_mul_assoc, ha]
  star_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    calc P * star a * P = star (P * a * P) := by
          rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, mul_assoc]
      _ = star a := by rw [ha]

instance (P : 𝒜) (hP : IsStarProjection P) : IsClosed (cornerSub P hP : Set 𝒜) :=
  isClosed_eq (by fun_prop) continuous_id

def Corner (P : 𝒜) (hP : IsStarProjection P) : Type _ := cornerSub P hP

noncomputable instance (P : 𝒜) (hP : IsStarProjection P) : CStarAlgebra (Corner P hP) :=
  letI : NonUnitalCStarAlgebra (Corner P hP) :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (cornerSub P hP)
  haveI : IsUnital (Corner P hP) :=
    ⟨⟨(⟨P, corner_self hP⟩ : cornerSub P hP), fun x => ⟨Subtype.ext (corner_left hP x.2),
      Subtype.ext (corner_right hP x.2)⟩⟩⟩
  IsUnital.toCStarAlgebra

namespace Corner

variable {hP : IsStarProjection P}

def val (x : Corner P hP) : 𝒜 := Subtype.val x

def mk (a : 𝒜) (ha : P * a * P = a) : Corner P hP := (⟨a, ha⟩ : cornerSub P hP)

theorem val_injective : Function.Injective (val (hP := hP)) := Subtype.val_injective

theorem ext {x y : Corner P hP} (h : x.val = y.val) : x = y := val_injective h

theorem val_mul (x y : Corner P hP) : (x * y).val = x.val * y.val := rfl

theorem val_zero : (0 : Corner P hP).val = 0 := rfl

theorem val_star (x : Corner P hP) : (star x).val = star x.val := rfl

theorem right_val (x : Corner P hP) : x.val * P = x.val := corner_right hP x.2

theorem val_one : (1 : Corner P hP).val = P := by
  calc (1 : Corner P hP).val = (1 : Corner P hP).val * P := (right_val 1).symm
    _ = ((1 : Corner P hP) * mk P (corner_self hP)).val := rfl
    _ = P := by rw [one_mul]; rfl

noncomputable def valL : Corner P hP →ₗ[ℂ] 𝒜 where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valL_apply (x : Corner P hP) : valL x = x.val := rfl

theorem val_sum {S : Type*} (s : Finset S) (f : S → Corner P hP) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  rw [← valL_apply, map_sum]
  rfl

theorem isStarProjection_iff (x : Corner P hP) : IsStarProjection x ↔ IsStarProjection x.val := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · show x.val * x.val = x.val
      rw [← val_mul, h.isIdempotentElem.eq]
    · show star x.val = x.val
      rw [← val_star, h.isSelfAdjoint.star_eq]
  · intro h
    exact ⟨ext (by rw [val_mul, h.isIdempotentElem.eq]),
      ext (by rw [val_star, h.isSelfAdjoint.star_eq])⟩

theorem nontrivial (hP0 : P ≠ 0) : Nontrivial (Corner P hP) :=
  ⟨⟨1, 0, fun h => hP0 (by rw [← val_one (hP := hP), h, val_zero])⟩⟩

theorem finiteDimensional [FiniteDimensional ℂ 𝒜] : FiniteDimensional ℂ (Corner P hP) :=
  FiniteDimensional.of_injective (valL (hP := hP)) val_injective

theorem faithfulTrace (τ : 𝒜 →ₗ[ℂ] ℂ) (hτ : IsTracialState τ)
    (hf : ∀ a, τ (star a * a) = 0 → a = 0) (hP0 : P ≠ 0) :
    ∃ τ' : Corner P hP →ₗ[ℂ] ℂ, IsTracialState τ' ∧ ∀ a, τ' (star a * a) = 0 → a = 0 := by
  have hPP : star P * P = P := by rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  have hτP0 : τ P ≠ 0 := fun h => hP0 (hf P (by rw [hPP, h]))
  have hτPnn : 0 ≤ τ P := by simpa [hPP] using hτ.2.1 P
  have hre : τ P = ((τ P).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using (Complex.le_def.mp hτPnn).2.symm
  have hre0 : 0 ≤ (τ P).re := by simpa using (Complex.le_def.mp hτPnn).1
  have hinv : 0 ≤ (τ P)⁻¹ := by
    rw [hre, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hre0)
  refine ⟨(τ P)⁻¹ • (τ ∘ₗ valL), ⟨?_, fun a => ?_, fun a b => ?_⟩, fun a ha => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, valL_apply, val_one, smul_eq_mul]
    exact inv_mul_cancel₀ hτP0
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, valL_apply, val_mul, val_star,
      smul_eq_mul]
    exact mul_nonneg hinv (hτ.2.1 a.val)
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, valL_apply, val_mul, smul_eq_mul]
    rw [hτ.2.2]
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, valL_apply, val_mul, val_star,
      smul_eq_mul, mul_eq_zero, inv_eq_zero, hτP0, false_or] at ha
    exact ext (by rw [hf a.val ha, val_zero])

end Corner

theorem ModelClass.corner (k : ModelClass) {𝒜 : Type u} [CStarAlgebra 𝒜] (h𝒜 : k.model 𝒜) {P : 𝒜}
    (hP : IsStarProjection P) (hP0 : P ≠ 0) : k.model (Corner P hP) := by
  cases k
  · have := h𝒜.2
    exact ⟨Corner.nontrivial hP0, Corner.finiteDimensional⟩
  · obtain ⟨_, τ, hτ, hf⟩ := h𝒜
    exact ⟨Corner.nontrivial hP0, Corner.faithfulTrace τ hτ hf hP0⟩
  · exact Corner.nontrivial hP0

end Corner

end B0060
