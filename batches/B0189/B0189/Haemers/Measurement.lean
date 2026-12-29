module

public import B0189.TracialRank.Monotone
public import B0189.Petz.ShortedOperator

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_idempotents_of_sum_one (P : ι → Matrix (Fin m) (Fin m) ℂ)
    (hs : ∑ y, P y = 1) :
    ∃ Q : ι → Matrix (Fin m) (Fin m) ℂ, (∑ y, Q y = 1) ∧
      (∀ y z, Q y * Q z = if y = z then Q y else 0) ∧
      ∀ y (A : Matrix (Fin m) (Fin m) ℂ), A * P y = 0 → A * Q y = 0 := by
  let L := fun y => LinearMap.range (toEuclideanLin (P y))
  have hl : (⨆ y, L y) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have he : x = ∑ y, toEuclideanLin (P y) x := by
      rw [← LinearMap.sum_apply, ← map_sum, hs]
      change x = toEuclideanCLM (𝕜 := ℂ) 1 x
      rw [map_one]
      rfl
    rw [he]
    exact Submodule.sum_mem _ fun y _ =>
      Submodule.mem_iSup_of_mem y (LinearMap.mem_range_self _ _)
  obtain ⟨b, c, hb, hmem⟩ := exists_basis_fin L hl
  let S := Matrix.of fun a i => b i a
  have hu := (isUnit_iff_isUnit_det S).1 (isUnit_of_linearIndependent hb)
  let D := fun y => diagonal (fun i => if c i = y then (1 : ℂ) else 0)
  have hd : ∑ y, D y = 1 := by
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, D]
  have hmul : ∀ y z, D y * D z = if y = z then D y else 0 := by
    intro y z
    unfold D
    rw [diagonal_mul_diagonal]
    by_cases hyz : y = z
    · subst z
      simp only [↓reduceIte]
      congr 1
      funext i
      split <;> simp
    · simp only [hyz, ↓reduceIte]
      rw [← diagonal_zero]
      congr 1
      funext i
      by_cases hi : c i = y <;> simp [hi, hyz]
  refine ⟨fun y => S * D y * S⁻¹, ?_, fun y z => ?_, fun y A h => ?_⟩
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hd, Matrix.mul_one, mul_nonsing_inv S hu]
  · have he : S * D y * S⁻¹ * (S * D z * S⁻¹) = S * (D y * D z) * S⁻¹ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hu, Matrix.one_mul]
    rw [he, hmul]
    split <;> simp
  · have he : A * S * D y = 0 := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.zero_apply]
      by_cases hj : c j = y
      · obtain ⟨x, hx⟩ := hmem j
        have h0 : toEuclideanCLM (𝕜 := ℂ) A (b j) = 0 := by
          rw [← hx]
          change toEuclideanCLM (𝕜 := ℂ) A (toEuclideanCLM (𝕜 := ℂ) (P (c j)) x) = 0
          rw [← mul_apply_eq_comp, ← map_mul, hj, h, map_zero]
          rfl
        simp only [hj, ↓reduceIte, mul_one]
        exact congrArg (fun u : EuclideanSpace ℂ (Fin m) => u i) h0
      · simp [hj]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.zero_mul]

theorem projection_measurement_mul (P : ι → Matrix (Fin m) (Fin m) ℂ)
    (hs : ∑ y, P y = 1) (hp : ∀ y, (P y).PosSemidef) (hi : ∀ y, IsIdempotentElem (P y))
    (y z : ι) : P y * P z = if y = z then P y else 0 := by
  by_cases hyz : y = z
  · subst z
    simp [(hi y).eq]
  simp only [hyz, ↓reduceIte]
  let F := Finset.univ.erase y
  have he : ∑ i ∈ F, P i = 1 - P y := by
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ _), hs]
  have hz : ∑ i ∈ F, (P i * P y).trace.re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, he, Matrix.sub_mul,
      Matrix.one_mul, (hi y).eq, sub_self, trace_zero, Complex.zero_re]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    re_trace_mul_nonneg (hp i) (hp y)).1 hz z (Finset.mem_erase.2 ⟨Ne.symm hyz, Finset.mem_univ z⟩)
  have htr := trace_mul_eq_trace_conjTranspose_mul_self
    (show IsStarProjection (P y) from ⟨hi y, (hp y).1⟩)
    (show IsStarProjection (P z) from ⟨hi z, (hp z).1⟩)
  rw [Matrix.trace_mul_comm, htr] at h0
  exact conjTranspose_mul_self_eq_zero.1
    (eq_zero_of_re_trace_eq_zero (posSemidef_conjTranspose_mul_self _) h0)

end B0189

end
