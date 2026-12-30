module

public import B0192.Sylvester.Derivation
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

namespace B0192

universe u

open Matrix

variable {D : Type*} [DivisionRing D]

def leftMultiplication (D : Type*) [DivisionRing D] : D →+* Module.End ℤ D where
  toFun := LinearMap.mulLeft ℤ
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' a b := by ext; simp [add_mul]
  map_mul' a b := by ext; simp

theorem exists_commuting_endomorphism {ι : Type*} (E : Subfield D) {v : ι → D}
    (hv : LinearIndependent E v) (i : ι) :
    ∃ w : Module.End ℤ D, (∀ a : E,
      w * leftMultiplication D a = leftMultiplication D a * w) ∧
      w (v i) = 1 ∧ ∀ j, j ≠ i → w (v j) = 0 := by
  let V := Submodule.span E (v '' {j | j ≠ i})
  have hi : v i ∉ V := hv.notMem_span_image (show i ∉ {j | j ≠ i} by simp)
  obtain ⟨f, hf, he⟩ := LinearMap.exists_extend_of_notMem (0 : V →ₗ[E] D) hi 1
  let w := f.toAddMonoidHom.toIntLinearMap
  refine ⟨w, fun a => ?_, he, fun j hj => ?_⟩
  · apply LinearMap.ext
    intro x
    exact f.map_smul a x
  · have hm : v j ∈ V := Submodule.subset_span ⟨j, hj, rfl⟩
    exact LinearMap.congr_fun hf ⟨v j, hm⟩

theorem eq_zero_of_sum_mul_endomorphism {ι : Type*} [Fintype ι] (E : Subfield D)
    {v : ι → D} (hv : LinearIndependent E v) (c : ι → D)
    (h : ∀ w : Module.End ℤ D, (∀ a : E,
      w * leftMultiplication D a = leftMultiplication D a * w) →
      ∑ i, leftMultiplication D (c i) * w * leftMultiplication D (v i) = 0) :
    ∀ i, c i = 0 := by
  classical
  intro i
  obtain ⟨w, hw, hi, hj⟩ := exists_commuting_endomorphism E hv i
  have he := LinearMap.congr_fun (h w hw) 1
  have hz : ∑ j, c j * w (v j) = 0 := by
    simpa [LinearMap.sum_apply, leftMultiplication] using he
  rw [Finset.sum_eq_single i, hi, mul_one] at hz
  · exact hz
  · intro j _ hji
    rw [hj j hji, mul_zero]
  · simp

end B0192
