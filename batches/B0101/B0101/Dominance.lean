module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0101

open Finset

theorem sum_norm_le_of_diag_dominant {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℂ)
    {c : ℝ} (hdiag : ∀ i, A i i = 1) (hoff : ∀ j, ∑ i ∈ univ.erase j, ‖A i j‖ ≤ c)
    (f : ι → ℂ) : (1 - c) * ∑ i, ‖f i‖ ≤ ∑ i, ‖∑ j, A i j * f j‖ := by
  have h1 : ∀ i, ‖f i‖ ≤ ‖∑ j, A i j * f j‖ + ∑ j ∈ univ.erase i, ‖A i j‖ * ‖f j‖ := by
    intro i
    have e : ∑ j, A i j * f j = f i + ∑ j ∈ univ.erase i, A i j * f j := by
      rw [← add_sum_erase _ _ (mem_univ i), hdiag, one_mul]
    have h2 : f i = ∑ j, A i j * f j - ∑ j ∈ univ.erase i, A i j * f j := by
      rw [e]
      ring
    calc ‖f i‖ = ‖∑ j, A i j * f j - ∑ j ∈ univ.erase i, A i j * f j‖ := by rw [← h2]
      _ ≤ ‖∑ j, A i j * f j‖ + ‖∑ j ∈ univ.erase i, A i j * f j‖ := norm_sub_le _ _
      _ ≤ ‖∑ j, A i j * f j‖ + ∑ j ∈ univ.erase i, ‖A i j‖ * ‖f j‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun j _ => norm_mul _ _
  have h3 : ∑ i, ∑ j ∈ univ.erase i, ‖A i j‖ * ‖f j‖ =
      ∑ j, ‖f j‖ * ∑ i ∈ univ.erase j, ‖A i j‖ := by
    simp_rw [sum_erase_eq_sub (mem_univ _), mul_sub, mul_sum]
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
    congr 1
    · exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _
    · exact sum_congr rfl fun j _ => mul_comm _ _
  have h4 : ∑ j, ‖f j‖ * ∑ i ∈ univ.erase j, ‖A i j‖ ≤ ∑ j, ‖f j‖ * c :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hoff j) (norm_nonneg _)
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [sum_add_distrib, h3] at h5
  rw [← sum_mul] at h4
  linarith

theorem exists_solution_of_diag_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℂ) {c : ℝ} (hc : c < 1) (hdiag : ∀ i, A i i = 1)
    (hoff : ∀ j, ∑ i ∈ univ.erase j, ‖A i j‖ ≤ c) (y : ι → ℂ) :
    ∃ f : ι → ℂ, (∀ i, ∑ j, A i j * f j = y i) ∧ (1 - c) * ∑ i, ‖f i‖ ≤ ∑ i, ‖y i‖ := by
  let T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Matrix.mulVecLin (Matrix.of A)
  have hT : ∀ f i, T f i = ∑ j, A i j * f j := fun f i => by
    simp [T, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h := sum_norm_le_of_diag_dominant A hdiag hoff f
    have hz : ∀ i, ∑ j, A i j * f j = 0 := fun i => by rw [← hT, hf]; rfl
    simp only [hz, norm_zero, sum_const_zero] at h
    have hnn : 0 ≤ ∑ i, ‖f i‖ := sum_nonneg fun i _ => norm_nonneg (f i)
    have hs : ∑ i, ‖f i‖ = 0 := by nlinarith
    funext i
    exact norm_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => norm_nonneg (f i)).1 hs i
      (mem_univ i))
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.1 hinj) y
  have e : ∀ i, ∑ j, A i j * f j = y i := fun i => by rw [← hT, hf]
  refine ⟨f, e, ?_⟩
  have h := sum_norm_le_of_diag_dominant A hdiag hoff f
  simp_rw [e] at h
  exact h

end B0101
