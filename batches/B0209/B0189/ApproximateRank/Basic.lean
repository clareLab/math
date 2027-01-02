module

public import B0189.ProjectiveRank.Basic

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix
open scoped InnerProductSpace

theorem complementApproximateProjectiveRank_eq (G : Graph) :
    complementApproximateProjectiveRank G = sInf (approximateValues G) := rfl

theorem complementApproximateProjectiveRankNormalizedTrace_eq (G : Graph) :
    complementApproximateProjectiveRankNormalizedTrace G = sInf (traceApproximateValues G) := rfl

theorem approximateValues_bddBelow (G : Graph) : BddBelow (approximateValues G) :=
  ⟨0, fun _ h => h.1⟩

theorem traceApproximateValues_bddBelow (G : Graph) : BddBelow (traceApproximateValues G) :=
  ⟨0, fun _ h => h.1⟩

theorem projectiveValues_subset_approximateValues (G : Graph) :
    projectiveValues G.rel ⊆ approximateValues G := by
  rintro _ ⟨d, r, U, hr, hU, hG, rfl⟩
  refine ⟨by positivity, fun ε hε => ⟨d, r,
    fun v => (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm (U v).starProjection, hr,
    fun v => ⟨isStarProjection_starProjection.map _, by rw [rank_starProjection, hU v]⟩,
    by linarith, fun v w h => ?_⟩⟩
  rw [map_mul, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply,
    ContinuousLinearMap.mul_def, (hG v w h).starProjection_comp_starProjection, norm_zero]
  exact hε.le

theorem approximateValues_nonempty (G : Graph) : (approximateValues G).Nonempty :=
  (projectiveValues_nonempty G.refl).mono (projectiveValues_subset_approximateValues G)

theorem complementApproximateProjectiveRank_le (G : Graph) :
    complementApproximateProjectiveRank G ≤ complementProjectiveRank G := by
  rw [complementProjectiveRank_eq]
  exact csInf_le_csInf (approximateValues_bddBelow G) (projectiveValues_nonempty G.refl)
    (projectiveValues_subset_approximateValues G)

section Trace

variable {d : ℕ}

theorem inner_single_toEuclideanCLM (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    ⟪EuclideanSpace.single j (1 : ℂ), toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single j 1)⟫_ℂ =
      M j j := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  simp [EuclideanSpace.single]

theorem re_conjTranspose_mul_self_apply (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    ((Aᴴ * A) j j).re = ‖toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hs : star (toEuclideanCLM (𝕜 := ℂ) A) = toEuclideanCLM (𝕜 := ℂ) Aᴴ := by
    rw [← map_star, star_eq_conjTranspose]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hs, ← mul_apply_eq_comp, ← map_mul,
    inner_single_toEuclideanCLM, RCLike.re_to_complex]

theorem re_trace_conjTranspose_mul_self_le (A : Matrix (Fin d) (Fin d) ℂ) :
    (Aᴴ * A).trace.re ≤ d * ‖toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  calc ∑ j, ((Aᴴ * A) j j).re = ∑ j, ‖toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single j 1)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => re_conjTranspose_mul_self_apply A j
    _ ≤ ∑ _j : Fin d, ‖toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) A‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ :=
              (toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _
          _ = _ := by simp
    _ = d * ‖toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by simp

theorem trace_mul_eq_trace_conjTranspose_mul_self {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (P * Q).trace = ((P * Q)ᴴ * (P * Q)).trace := by
  have hP' : Pᴴ = P := by rw [← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]
  have hQ' : Qᴴ = Q := by rw [← star_eq_conjTranspose, hQ.isSelfAdjoint.star_eq]
  have e : Q * P * (P * Q) = Q * (P * Q) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P Q, hP.isIdempotentElem.eq]
  rw [conjTranspose_mul, hP', hQ', e, Matrix.trace_mul_comm Q, Matrix.mul_assoc,
    hQ.isIdempotentElem.eq]

theorem re_trace_mul_div_le {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    (P * Q).trace.re / d ≤ ‖toEuclideanCLM (𝕜 := ℂ) (P * Q)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp
  rw [div_le_iff₀ (by exact_mod_cast hd), trace_mul_eq_trace_conjTranspose_mul_self hP hQ,
    mul_comm]
  exact re_trace_conjTranspose_mul_self_le _

end Trace

theorem approximateValues_subset_traceApproximateValues (G : Graph) :
    approximateValues G ⊆ traceApproximateValues G := by
  rintro c ⟨hc, h⟩
  refine ⟨hc, fun ε hε => ?_⟩
  have hm : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨d, r, P, hr, hP, hcost, hov⟩ := h (min ε 1) hm
  refine ⟨d, r, P, hr, hP, hcost.trans (by linarith [min_le_left ε 1]), fun v w hvw => ?_⟩
  calc (P v * P w).trace.re / d ≤ ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ^ 2 :=
        re_trace_mul_div_le (hP v).1 (hP w).1
    _ ≤ min ε 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hov v w hvw) 2
    _ ≤ min ε 1 := by nlinarith [min_le_right ε 1]
    _ ≤ ε := min_le_left _ _

theorem complementApproximateProjectiveRankNormalizedTrace_le (G : Graph) :
    complementApproximateProjectiveRankNormalizedTrace G ≤
      complementApproximateProjectiveRank G :=
  csInf_le_csInf (traceApproximateValues_bddBelow G) (approximateValues_nonempty G)
    (approximateValues_subset_traceApproximateValues G)

end B0189

end
