module

public import B0092.Rigidity.Defect
public import B0092.Rigidity.Lattice

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements NumberField

variable {n : ℕ}

theorem star_sqrt_two_mul : star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = ((2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem gram_sqrt_two_smul (X : Matrix (Fin n) (Fin n) ℂ) :
    ((Real.sqrt 2 : ℂ) • X)ᴴ * ((Real.sqrt 2 : ℂ) • X) = ((2 : ℝ) : ℂ) • (Xᴴ * X) := by
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, star_sqrt_two_mul]

theorem frobeniusNormSq_sqrt_two_smul (S : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusNormSq ((Real.sqrt 2 : ℂ) • S) = 2 * frobeniusNormSq S := by
  unfold frobeniusNormSq
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem log_re_det_one_add_sum_le (R S : Matrix (Fin n) (Fin n) ℂ) :
    Real.log (1 + (R + S)ᴴ * (R + S)).det.re ≤
      2 * Real.log (1 + Rᴴ * R).det.re + 2 * frobeniusNormSq S := by
  have h1 := (re_det_one_add_gram_add (R + S) (R - S)).1
  have hsum : 1 + (R + S)ᴴ * (R + S) + (R - S)ᴴ * (R - S) =
      1 + ((Real.sqrt 2 : ℂ) • R)ᴴ * ((Real.sqrt 2 : ℂ) • R) +
        ((Real.sqrt 2 : ℂ) • S)ᴴ * ((Real.sqrt 2 : ℂ) • S) := by
    rw [gram_sqrt_two_smul, gram_sqrt_two_smul, Complex.ofReal_ofNat, two_smul, two_smul,
      conjTranspose_add, conjTranspose_sub]
    noncomm_ring
  rw [hsum, gram_sqrt_two_smul R] at h1
  have h2 := (re_det_one_add_gram_add ((Real.sqrt 2 : ℂ) • R) ((Real.sqrt 2 : ℂ) • S)).2
  rw [gram_sqrt_two_smul R, frobeniusNormSq_sqrt_two_smul] at h2
  have h3 := re_det_one_add_smul_gram_le_pow R (c := 2) (m := 2) (by norm_num) (by norm_num)
  have ha := one_le_re_det_one_add_gram (R + S)
  have hb := one_le_re_det_one_add_gram R
  have hF := frobeniusNormSq_nonneg S
  have he := Real.exp_pos (2 * frobeniusNormSq S)
  have h4 : (1 + (R + S)ᴴ * (R + S)).det.re ≤
      (1 + Rᴴ * R).det.re ^ 2 * Real.exp (2 * frobeniusNormSq S) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 he.le))
  have h5 := Real.log_le_log (by linarith) h4
  rw [Real.log_mul (by positivity) he.ne', Real.log_pow, Real.log_exp] at h5
  push_cast at h5
  linarith

variable {K : Type*} [Field K] [NumberField K]

theorem finiteHeight_le_defect (A : Matrix (Fin n) (Fin n) K) :
    finiteHeight A ≤ 2 * Module.finrank ℚ K * (graphHeight A - Real.log 2 / 2 * A.rank) := by
  have h := defect_bound A
  have h0 : 0 ≤ ∑ σ : K →+* ℂ, ∑ j ∈ univ.filter (fun i => gramEigenvalues (A.map σ) i ≠ 0),
      (Real.log (1 + gramEigenvalues (A.map σ) j) - Real.log 2 -
        Real.log (gramEigenvalues (A.map σ) j) / 2) := by
    refine sum_nonneg fun σ _ => sum_nonneg fun j hj => ?_
    have hj' : gramEigenvalues (A.map σ) j ≠ 0 := (mem_filter.mp hj).2
    exact log_scalar_nonneg (lt_of_le_of_ne (gramEigenvalues_nonneg _ j) (Ne.symm hj'))
  linarith

theorem defect_nonneg (A : Matrix (Fin n) (Fin n) K) :
    0 ≤ graphHeight A - Real.log 2 / 2 * A.rank := by
  have h1 := finiteHeight_le_defect A
  have h2 := finiteHeight_nonneg A
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  by_contra h
  push Not at h
  have : 2 * (Module.finrank ℚ K : ℝ) * (graphHeight A - Real.log 2 / 2 * A.rank) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) h
  linarith

noncomputable def polarEntry (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : (K →+* ℂ) → ℂ :=
  fun σ => polarFactor (A.map σ) i j

theorem sum_frobeniusNormSq_eq (A P : Matrix (Fin n) (Fin n) K) :
    ∑ σ : K →+* ℂ, frobeniusNormSq (polarFactor (A.map σ) - P.map σ) =
      Module.finrank ℚ K * ∑ i, ∑ j,
        meanSqNorm (polarEntry A i j - canonicalEmbedding K (P i j)) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  unfold frobeniusNormSq meanSqNorm
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_div_cancel₀ _ hd.ne']
  rfl

theorem graphHeight_sub_le (A P : Matrix (Fin n) (Fin n) K) (hP : ∀ i j, IsIntegral ℤ (P i j)) :
    graphHeight (A - P) ≤ 10 * (graphHeight A - Real.log 2 / 2 * A.rank) +
      ∑ i, ∑ j, meanSqNorm (polarEntry A i j - canonicalEmbedding K (P i j)) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  have hσ : ∀ σ : K →+* ℂ, Real.log ((1 + ((A - P).map σ)ᴴ * (A - P).map σ).det.re) ≤
      2 * Real.log ((1 + (A.map σ - polarFactor (A.map σ))ᴴ *
        (A.map σ - polarFactor (A.map σ))).det.re) +
        2 * frobeniusNormSq (polarFactor (A.map σ) - P.map σ) := by
    intro σ
    have hsplit : (A - P).map σ = (A.map σ - polarFactor (A.map σ)) +
        (polarFactor (A.map σ) - P.map σ) := by
      rw [Matrix.map_sub _ (map_sub σ)]
      abel
    rw [hsplit]
    exact log_re_det_one_add_sum_le _ _
  have hsum := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) => hσ σ
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_frobeniusNormSq_eq] at hsum
  have hres := residual_bound A
  have hfin : finiteHeight (A - P) ≤ finiteHeight A := by
    rw [sub_eq_add_neg]
    exact finiteHeight_add_le A (-P) fun i j => (hP i j).neg
  have hfA := finiteHeight_le_defect A
  rw [graphHeight_eq, div_le_iff₀ hd]
  nlinarith

end B0092
