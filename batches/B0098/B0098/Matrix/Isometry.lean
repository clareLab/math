module

public import B0098.Matrix.Truncation

@[expose] public section

namespace B0098

open Matrix Polynomial Statements
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem conjTranspose_mul_pow {W : Matrix ι κ ℂ} (hW : Wᴴ * W = 1) (D : Matrix κ κ ℂ)
    (k : ℕ) : Wᴴ * (W * D * Wᴴ) ^ k = D ^ k * Wᴴ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    calc Wᴴ * (W * D * Wᴴ) ^ (k + 1) = (Wᴴ * (W * D * Wᴴ) ^ k) * (W * D * Wᴴ) := by
          rw [pow_succ, ← Matrix.mul_assoc Wᴴ]
      _ = D ^ k * (Wᴴ * W) * D * Wᴴ := by
          rw [ih]
          simp only [Matrix.mul_assoc]
      _ = D ^ (k + 1) * Wᴴ := by rw [hW, Matrix.mul_one, pow_succ]

theorem conjTranspose_mul_aeval {W : Matrix ι κ ℂ} (hW : Wᴴ * W = 1) (D : Matrix κ κ ℂ)
    (q : ℝ[X]) : Wᴴ * aeval (W * D * Wᴴ) q = aeval D q * Wᴴ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, conjTranspose_mul_pow hW, Matrix.smul_mul]

theorem aeval_diagonal (d : κ → ℝ) (r : ℝ[X]) :
    aeval (diagonal fun k => (d k : ℂ)) r = diagonal fun k => ((r.eval (d k) : ℝ) : ℂ) := by
  ext i j
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  by_cases h : i = j
  · subst h
    simp [diagonal_pow, Complex.real_smul, eval_eq_sum_range]
  · simp [diagonal_pow, diagonal_apply_ne _ h]

theorem cfc_isometry {W : Matrix ι κ ℂ} (hW : Wᴴ * W = 1) (d : κ → ℝ)
    (hM : (W * diagonal (fun k => (d k : ℂ)) * Wᴴ).IsHermitian) {f : ℝ → ℝ} (hf : f 0 = 0) :
    hM.cfc f = W * diagonal (fun k => (f (d k) : ℂ)) * Wᴴ := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (insert 0 (Finset.univ.image hM.eigenvalues ∪ Finset.univ.image d)) f
  rw [cfc_eq_aeval _ hM (fun k => by simp) hp]
  have hp0 : p.eval 0 = 0 := by rw [hp 0 (by simp), hf]
  obtain ⟨q, rfl⟩ : X ∣ p := by rw [X_dvd_iff, coeff_zero_eq_eval_zero, hp0]
  have e : diagonal (fun k => (d k : ℂ)) * aeval (diagonal fun k => (d k : ℂ)) q =
      diagonal (fun k => (f (d k) : ℂ)) := by
    rw [aeval_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    rw [← hp (d k) (by simp), eval_mul, eval_X]
    push_cast
    ring
  rw [map_mul, aeval_X]
  calc W * diagonal (fun k => (d k : ℂ)) * Wᴴ *
        aeval (W * diagonal (fun k => (d k : ℂ)) * Wᴴ) q =
        W * (diagonal (fun k => (d k : ℂ)) *
          (Wᴴ * aeval (W * diagonal (fun k => (d k : ℂ)) * Wᴴ) q)) := by
        simp only [Matrix.mul_assoc]
    _ = W * (diagonal (fun k => (d k : ℂ)) *
          (aeval (diagonal fun k => (d k : ℂ)) q * Wᴴ)) := by
        rw [conjTranspose_mul_aeval hW]
    _ = W * (diagonal (fun k => (f (d k) : ℂ)) * Wᴴ) := by
        rw [← Matrix.mul_assoc (diagonal fun k => (d k : ℂ)), e]
    _ = W * diagonal (fun k => (f (d k) : ℂ)) * Wᴴ := (Matrix.mul_assoc _ _ _).symm

theorem exists_normalised_truncation [Nonempty ι] (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1)
    (μ : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hμ1 : ∑ k, μ k = 1) {c η : ℝ} (hc : 0 ≤ c)
    (hηdef : ∑ k, (if c < μ k then μ k else 0) = η) (hη : η < 1) :
    ∃ Γ : Matrix ι ι ℂ, Γ.PosSemidef ∧ Γ.trace = 1 ∧ lamMax Γ ≤ c / (1 - η) ∧
      purifiedDistance (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) Γ ≤ Real.sqrt η := by
  have hs : 0 < 1 - η := by linarith
  have hsplit : ∑ k, (if μ k ≤ c then μ k else 0) = 1 - η := by
    rw [← hμ1, ← hηdef, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : μ k ≤ c
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]
  obtain ⟨d, hd⟩ : ∃ d : κ → ℝ, d = fun k => if μ k ≤ c then μ k / (1 - η) else 0 := ⟨_, rfl⟩
  have hd0 : ∀ k, 0 ≤ d k := fun k => by
    rw [hd]
    dsimp only
    split_ifs
    · exact div_nonneg (hμ k) hs.le
    · exact le_rfl
  have hω := posSemidef_mul_diagonal_mul_conjTranspose U hμ
  have hΓ := posSemidef_mul_diagonal_mul_conjTranspose U hd0
  have hsumd : ∑ k, d k = 1 := by
    have h : ∑ k, d k = (∑ k, (if μ k ≤ c then μ k else 0)) / (1 - η) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hd]
      dsimp only
      split_ifs
      · rfl
      · rw [zero_div]
    rw [h, hsplit, div_self hs.ne']
  have htrΓ : (U * diagonal (fun k => (d k : ℂ)) * Uᴴ).trace.re = 1 := by
    rw [trace_mul_diagonal_mul_conjTranspose hU, hsumd]
  have htrω : (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ).trace.re = 1 := by
    rw [trace_mul_diagonal_mul_conjTranspose hU, hμ1]
  refine ⟨U * diagonal (fun k => (d k : ℂ)) * Uᴴ, hΓ, ?_, ?_, ?_⟩
  · rw [trace_eq_ofReal hΓ, htrΓ, Complex.ofReal_one]
  · rw [lamMax_le_iff hΓ.1]
    have hdiag : diagonal (fun k => ((c / (1 - η) - d k : ℝ) : ℂ)) =
        (c / (1 - η)) • (1 : Matrix κ κ ℂ) - diagonal (fun k => (d k : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Complex.real_smul]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have e : (c / (1 - η)) • (1 : Matrix ι ι ℂ) - U * diagonal (fun k => (d k : ℂ)) * Uᴴ =
        (c / (1 - η)) • (1 - U * Uᴴ) +
          U * diagonal (fun k => ((c / (1 - η) - d k : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, smul_sub]
      abel
    rw [e]
    refine ((posSemidef_one_sub_mul_conjTranspose_of_isometry hU).smul
      (div_nonneg hc hs.le)).add (posSemidef_mul_diagonal_mul_conjTranspose U fun k => ?_)
    rw [hd]
    dsimp only
    split_ifs with h
    · rw [sub_nonneg]
      exact div_le_div_of_nonneg_right h hs.le
    · rw [sub_zero]
      exact div_nonneg hc hs.le
  · have hsqω : CFC.sqrt (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) =
        U * diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * Uᴴ := by
      rw [sqrt_eq_cfc hω]
      exact cfc_isometry hU μ hω.1 Real.sqrt_zero
    have hsqΓ : CFC.sqrt (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) =
        U * diagonal (fun k => (Real.sqrt (d k) : ℂ)) * Uᴴ := by
      rw [sqrt_eq_cfc hΓ]
      exact cfc_isometry hU d hΓ.1 Real.sqrt_zero
    have hprod : U * diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * Uᴴ *
        (U * diagonal (fun k => (Real.sqrt (d k) : ℂ)) * Uᴴ) =
        U * diagonal (fun k => ((Real.sqrt (μ k) * Real.sqrt (d k) : ℝ) : ℂ)) * Uᴴ := by
      calc U * diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * Uᴴ *
            (U * diagonal (fun k => (Real.sqrt (d k) : ℂ)) * Uᴴ) =
            U * (diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * (Uᴴ * U) *
              diagonal (fun k => (Real.sqrt (d k) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun k => ((Real.sqrt (μ k) * Real.sqrt (d k) : ℝ) : ℂ)) * Uᴴ := by
            rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
            push_cast
            rfl
    have hP := posSemidef_mul_diagonal_mul_conjTranspose U
      (fun k => mul_nonneg (Real.sqrt_nonneg (μ k)) (Real.sqrt_nonneg (d k)))
    have hsum : ∑ k, Real.sqrt (μ k) * Real.sqrt (d k) = Real.sqrt (1 - η) := by
      have h : ∀ k, Real.sqrt (μ k) * Real.sqrt (d k) =
          (if μ k ≤ c then μ k else 0) / Real.sqrt (1 - η) := fun k => by
        rw [hd]
        dsimp only
        split_ifs
        · rw [Real.sqrt_div (hμ k), ← mul_div_assoc, Real.mul_self_sqrt (hμ k)]
        · rw [Real.sqrt_zero, mul_zero, zero_div]
      rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.sum_div, hsplit, Real.div_sqrt]
    unfold purifiedDistance fidelity
    rw [hsqω, hsqΓ, hprod, traceNorm_of_posSemidef hP, htrω, htrΓ,
      trace_mul_diagonal_mul_conjTranspose hU, sub_self, zero_mul, Real.sqrt_zero, add_zero, hsum,
      Real.sq_sqrt hs.le]
    exact le_of_eq (by ring_nf)

end B0098
