module

public import B0059.Basic.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace B0059

open Matrix
open scoped ComplexOrder

noncomputable section

theorem exists_spectral {n : Type} [Fintype n] [DecidableEq n] (R : Matrix n n ℂ)
    (hR : R.PosSemidef) : ∃ (α : n → ℝ) (c : n → n → ℂ), (∀ ρ, 0 ≤ α ρ) ∧
      (∀ v : n → ℂ, (∑ i, ∑ k, star (v i) * R i k * v k).re =
        ∑ ρ, α ρ * ‖∑ j, star (c ρ j) * v j‖ ^ 2) ∧
      (∀ v : n → ℂ, ∑ ρ, ‖∑ j, star (c ρ j) * v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2) ∧
      ∀ ρ, ∑ j, ‖c ρ j‖ ^ 2 = 1 := by
  set U : Matrix n n ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := by
    have h := Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
    rwa [Unitary.coe_star] at h
  have hspec : ∀ i k, R i k =
      ∑ ρ, U i ρ * (hR.isHermitian.eigenvalues ρ : ℂ) * star (U k ρ) := by
    intro i k
    have h := congrFun (congrFun hR.isHermitian.spectral_theorem i) k
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    rfl
  have e : ∀ (v : n → ℂ) ρ, ((‖∑ j, star (U j ρ) * v j‖ ^ 2 : ℝ) : ℂ) =
      (∑ i, star (v i) * U i ρ) * ∑ k, star (U k ρ) * v k := by
    intro v ρ
    rw [← star_mul_self_eq, star_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star, mul_comm]
  refine ⟨hR.isHermitian.eigenvalues, fun ρ j => U j ρ, hR.eigenvalues_nonneg,
    fun v => ?_, fun v => ?_, fun ρ => ?_⟩
  · have hq : ∑ i, ∑ k, star (v i) * R i k * v k =
        ∑ ρ, ((hR.isHermitian.eigenvalues ρ : ℝ) : ℂ) *
          ((‖∑ j, star (U j ρ) * v j‖ ^ 2 : ℝ) : ℂ) := by
      calc ∑ i, ∑ k, star (v i) * R i k * v k
          = ∑ i, ∑ k, ∑ ρ, ((hR.isHermitian.eigenvalues ρ : ℝ) : ℂ) *
              (star (v i) * U i ρ * (star (U k ρ) * v k)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hspec, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun ρ _ => by ring
        _ = ∑ ρ, ∑ i, ∑ k, ((hR.isHermitian.eigenvalues ρ : ℝ) : ℂ) *
              (star (v i) * U i ρ * (star (U k ρ) * v k)) :=
            (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [e, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
    rw [hq]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  · apply Complex.ofReal_injective
    have hpar : ∀ i k, ∑ ρ, U i ρ * star (U k ρ) = if i = k then 1 else 0 := by
      intro i k
      have h := congrFun (congrFun hU2 i) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun ρ _ => by rw [Matrix.star_apply]
    calc ((∑ ρ, ‖∑ j, star (U j ρ) * v j‖ ^ 2 : ℝ) : ℂ)
        = ∑ ρ, ∑ i, ∑ k, star (v i) * v k * (U i ρ * star (U k ρ)) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [e, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i, ∑ k, star (v i) * v k * ∑ ρ, U i ρ * star (U k ρ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
          simp only [hpar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ => star_mul_self_eq _
  · have h := congrFun (congrFun hU1 ρ) ρ
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.star_apply, star_mul_self_eq]

end

end B0059
