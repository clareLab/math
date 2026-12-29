module

public import B0187.Statements.Definitions
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace B0187

open Statements Polynomial

universe u v

theorem commute_of_isGeneratedAsAlgebra_one {k : Type v} [Field k] {D : Type u} [Ring D]
    [Algebra k D] (h : IsGeneratedAsAlgebra k 1 D) (x y : D) : x * y = y * x := by
  obtain ⟨g, hg⟩ := h
  rw [Set.range_unique] at hg
  have hx : x ∈ Algebra.adjoin k {g default} := hg ▸ Algebra.mem_top
  have hy : y ∈ Algebra.adjoin k {g default} := hg ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [← map_mul, ← map_mul, mul_comm]

theorem twoGeneratorsOptimal :
    ∀ (k : Type v) [Field k] (D : Type u) [Ring D] [Algebra k D], IsGeneratedAsAlgebra k 1 D →
      ∀ f : Matrix (Fin 2) (Fin 2) k →ₐ[k] D, ¬ Function.Injective f := by
  classical
  intro k _ D _ _ h f hf
  have e₁ : (Matrix.single 0 1 (1 : k) : Matrix (Fin 2) (Fin 2) k) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1 := by simp
  have e₂ : (Matrix.single 1 0 (1 : k) : Matrix (Fin 2) (Fin 2) k) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1 := by simp
  have h₁ := congrArg f e₁
  have h₂ := congrArg f e₂
  rw [map_mul] at h₁ h₂
  rw [commute_of_isGeneratedAsAlgebra_one h, h₂] at h₁
  have h₃ := congrFun (congrFun (hf h₁) 1) 1
  simp at h₃

end B0187
