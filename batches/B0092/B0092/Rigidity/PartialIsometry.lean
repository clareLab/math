module

public import B0092.Rigidity.Defect

@[expose] public section

namespace B0092

open Finset Matrix

variable {n : ℕ}

theorem polarFactor_eq (M : Matrix (Fin n) (Fin n) ℂ) :
    polarFactor M = M * gramUnitary M * diagonal (fun j => ((if gramEigenvalues M j = 0 then 0
      else 1 / Real.sqrt (gramEigenvalues M j) : ℝ) : ℂ)) * star (gramUnitary M) := rfl

theorem polarFactor_conjTranspose_mul (M : Matrix (Fin n) (Fin n) ℂ) :
    (polarFactor M)ᴴ * polarFactor M = gramUnitary M *
      diagonal (fun j => ((if gramEigenvalues M j = 0 then 0 else 1 : ℝ) : ℂ)) *
        star (gramUnitary M) := by
  set V := gramUnitary M
  set μ := gramEigenvalues M
  set e : Fin n → ℝ := fun j => if μ j = 0 then 0 else 1 / Real.sqrt (μ j) with he
  have hV1 := gramUnitary_star_mul M
  have hU : polarFactor M = M * V * diagonal (fun j => (e j : ℂ)) * star V := rfl
  have heh : (diagonal (fun j => (e j : ℂ)))ᴴ = diagonal (fun j => (e j : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext j
    simp
  rw [hU]
  have e1 : (M * V * diagonal (fun j => (e j : ℂ)) * star V)ᴴ *
      (M * V * diagonal (fun j => (e j : ℂ)) * star V) =
      V * diagonal (fun j => (e j : ℂ)) * (star V * (Mᴴ * M) * V) *
        diagonal (fun j => (e j : ℂ)) * star V := by
    simp only [conjTranspose_mul, heh, star_eq_conjTranspose, conjTranspose_conjTranspose]
    noncomm_ring
  rw [e1, conjTranspose_mul_self_eq_gram M]
  have e2 : star V * (V * diagonal (fun i => (μ i : ℂ)) * star V) * V =
      diagonal (fun i => (μ i : ℂ)) := by
    rw [show star V * (V * diagonal (fun i => (μ i : ℂ)) * star V) * V =
      (star V * V) * diagonal (fun i => (μ i : ℂ)) * (star V * V) by noncomm_ring, hV1,
      one_mul, mul_one]
  rw [e2, Matrix.mul_assoc V, Matrix.mul_assoc V, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 3
  funext j
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  by_cases hj : μ j = 0
  · simp [he, hj]
  · have hs : 0 < Real.sqrt (μ j) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (gramEigenvalues_nonneg M j) (Ne.symm hj))
    have hss : Real.sqrt (μ j) * Real.sqrt (μ j) = μ j :=
      Real.mul_self_sqrt (gramEigenvalues_nonneg M j)
    simp only [he, hj, ↓reduceIte]
    have key : ∀ s : ℝ, 0 < s → 1 / s * (s * s) * (1 / s) = 1 := by
      intro s hs'
      field_simp
    have h := key _ hs
    rw [hss] at h
    exact h

theorem polarFactor_mul_support (M : Matrix (Fin n) (Fin n) ℂ) :
    polarFactor M * (gramUnitary M *
      diagonal (fun j => ((if gramEigenvalues M j = 0 then 0 else 1 : ℝ) : ℂ)) *
        star (gramUnitary M)) = polarFactor M := by
  set V := gramUnitary M
  have hV1 := gramUnitary_star_mul M
  rw [polarFactor_eq]
  have hd : diagonal (fun j => ((if gramEigenvalues M j = 0 then 0
      else 1 / Real.sqrt (gramEigenvalues M j) : ℝ) : ℂ)) *
      diagonal (fun j => ((if gramEigenvalues M j = 0 then 0 else 1 : ℝ) : ℂ)) =
      diagonal (fun j => ((if gramEigenvalues M j = 0 then 0
        else 1 / Real.sqrt (gramEigenvalues M j) : ℝ) : ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : gramEigenvalues M j = 0 <;> simp [hj]
  calc M * V * diagonal (fun j => ((if gramEigenvalues M j = 0 then 0
          else 1 / Real.sqrt (gramEigenvalues M j) : ℝ) : ℂ)) * star V *
        (V * diagonal (fun j => ((if gramEigenvalues M j = 0 then 0 else 1 : ℝ) : ℂ)) * star V) =
      M * V * (diagonal (fun j => ((if gramEigenvalues M j = 0 then 0
          else 1 / Real.sqrt (gramEigenvalues M j) : ℝ) : ℂ)) * (star V * V) *
        diagonal (fun j => ((if gramEigenvalues M j = 0 then 0 else 1 : ℝ) : ℂ))) * star V := by
        noncomm_ring
    _ = _ := by rw [hV1, Matrix.mul_one, hd]

theorem isHermitian_idempotent_polar (M : Matrix (Fin n) (Fin n) ℂ) :
    (polarFactor M * (polarFactor M)ᴴ)ᴴ = polarFactor M * (polarFactor M)ᴴ ∧
      polarFactor M * (polarFactor M)ᴴ * (polarFactor M * (polarFactor M)ᴴ) =
        polarFactor M * (polarFactor M)ᴴ := by
  refine ⟨by rw [conjTranspose_mul, conjTranspose_conjTranspose], ?_⟩
  calc polarFactor M * (polarFactor M)ᴴ * (polarFactor M * (polarFactor M)ᴴ) =
      polarFactor M * ((polarFactor M)ᴴ * polarFactor M) * (polarFactor M)ᴴ := by noncomm_ring
    _ = _ := by rw [polarFactor_conjTranspose_mul, polarFactor_mul_support]

theorem re_diag_le_one_of_idempotent {Q : Matrix (Fin n) (Fin n) ℂ} (hH : Qᴴ = Q)
    (hI : Q * Q = Q) (i : Fin n) : ∑ k, ‖Q i k‖ ^ 2 = (Q i i).re ∧ (Q i i).re ≤ 1 := by
  have hsum : Q i i = ∑ k, ((‖Q i k‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← hI]
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    have hk : Q k i = star (Q i k) := by
      have h := congrFun (congrFun hH k) i
      rw [conjTranspose_apply] at h
      exact h.symm
    rw [hk, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hre : (Q i i).re = ∑ k, ‖Q i k‖ ^ 2 := by
    rw [hsum, Complex.re_sum]
    simp only [Complex.ofReal_re]
  refine ⟨hre.symm, ?_⟩
  have h1 : ‖Q i i‖ ^ 2 ≤ (Q i i).re := by
    rw [hre]
    exact single_le_sum (f := fun k => ‖Q i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have h2 : (Q i i).re ^ 2 ≤ ‖Q i i‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (Q i i).im]
  nlinarith

end B0092
