module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Length

@[expose] public section

noncomputable section

namespace B0188

open Matrix

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} {κ : Type w} [Fintype κ]
  (s : R) (A : Matrix ι κ R)

def reducedMatrixMap (h : ℕ) :=
  (LinearMap.range (s ^ h • (LinearMap.id : (ι → R) →ₗ[R] (ι → R)))).mkQ.comp A.mulVecLin

def reducedImageLength (h : ℕ) : ℕ∞ :=
  Module.length R (LinearMap.range (reducedMatrixMap s A h))

theorem mem_ker_reducedMatrixMap (h : ℕ) (x : κ → R) :
    x ∈ LinearMap.ker (reducedMatrixMap s A h) ↔ ∃ y, A *ᵥ x = s ^ h • y := by
  rw [LinearMap.mem_ker, reducedMatrixMap, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun _ => eq_comm

theorem reducedImageLength_zero : reducedImageLength s A 0 = 0 := by
  have he : LinearMap.range (reducedMatrixMap s A 0) = ⊥ := by
    refine bot_unique ?_
    rintro _ ⟨x, rfl⟩
    exact (mem_ker_reducedMatrixMap s A 0 x).mpr ⟨A *ᵥ x, by simp⟩
  rw [reducedImageLength, he, Module.length_bot]

end B0188
