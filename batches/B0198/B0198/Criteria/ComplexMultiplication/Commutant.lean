module

public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

noncomputable section

namespace B0198.Criteria

open Polynomial

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V]

theorem exists_linearIndependent_pair {U : Module.End ℚ_[2] V} (hU : ∀ c : ℚ_[2], U ≠ c • 1) :
    ∃ x, LinearIndependent ℚ_[2] ![x, U x] := by
  by_contra h
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (not_exists.1 h)
  exact hU a ha

theorem eq_add_smul_of_commute (hV : Module.finrank ℚ_[2] V = 2) {U : Module.End ℚ_[2] V}
    (hU : ∀ c : ℚ_[2], U ≠ c • 1) {f : Module.End ℚ_[2] V} (hf : f * U = U * f) :
    ∃ α β : ℚ_[2], f = α • 1 + β • U := by
  obtain ⟨x, hx⟩ := exists_linearIndependent_pair hU
  let b := basisOfLinearIndependentOfCardEqFinrank hx (by simp [hV])
  have hb : ⇑b = ![x, U x] := coe_basisOfLinearIndependentOfCardEqFinrank hx _
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℚ_[2], f x = α • x + β • U x := by
    have := b.sum_repr (f x)
    rw [Fin.sum_univ_two, hb] at this
    exact ⟨b.repr (f x) 0, b.repr (f x) 1, by simpa using this.symm⟩
  refine ⟨α, β, b.ext fun i => ?_⟩
  fin_cases i
  · simp [hb, hαβ]
  · have e : f (U x) = U (f x) := by
      exact LinearMap.congr_fun hf x
    simp [hb, e, hαβ]

theorem squarefree_quadratic (t n : ℚ_[2]) (hd : t ^ 2 - 4 * n ≠ 0) :
    Squarefree (X ^ 2 - C t * X + C n : ℚ_[2][X]) := by
  refine Polynomial.Separable.squarefree ?_
  rw [Polynomial.separable_def]
  have hder : derivative (X ^ 2 - C t * X + C n : ℚ_[2][X]) = 2 * X - C t := by
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X,
      derivative_C]
    have h2 : (C ((2 : ℕ) : ℚ_[2]) : ℚ_[2][X]) = 2 := by
      rw [Nat.cast_ofNat]
      exact map_ofNat C 2
    rw [h2]
    norm_num
  have key : (2 * X - C t) ^ 2 - 4 * (X ^ 2 - C t * X + C n) = C (t ^ 2 - 4 * n) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  have he : C (t ^ 2 - 4 * n)⁻¹ * C (t ^ 2 - 4 * n) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hd, C_1]
  refine ⟨-4 * C (t ^ 2 - 4 * n)⁻¹, C (t ^ 2 - 4 * n)⁻¹ * (2 * X - C t), ?_⟩
  rw [hder]
  linear_combination C (t ^ 2 - 4 * n)⁻¹ * key + he

theorem exists_isCompl_of_quadratic (U : Module.End ℚ_[2] V) (t n : ℚ_[2])
    (hd : t ^ 2 - 4 * n ≠ 0) (hU : U * U = t • U - n • 1) (W : Submodule ℚ_[2] V)
    (hW : ∀ x ∈ W, U x ∈ W) : ∃ W' : Submodule ℚ_[2] V, IsCompl W W' ∧ ∀ x ∈ W', U x ∈ W' := by
  have haeval : aeval U (X ^ 2 - C t * X + C n) = 0 := by
    simp only [map_add, map_sub, map_mul, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sq, hU]
    abel
  have hss := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (squarefree_quadratic t n hd) haeval
  obtain ⟨W', hW', hc⟩ := Module.End.isSemisimple_iff.1 hss W
    ((Module.End.mem_invtSubmodule U).2 fun x hx => hW x hx)
  exact ⟨W', hc, fun x hx => (Module.End.mem_invtSubmodule U).1 hW' hx⟩

end B0198.Criteria
