module

public import B0197.Heis.Horizontal
public import B0197.Embedding.Bump

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abs_fst_le_horizNorm (p : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    |p.1 i| ≤ horizNorm p := by
  refine Real.abs_le_sqrt ?_
  calc p.1 i ^ 2 ≤ p.1 i ^ 2 + p.2 i ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ ∑ j, (p.1 j ^ 2 + p.2 j ^ 2) :=
        Finset.single_le_sum (f := fun j => p.1 j ^ 2 + p.2 j ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i)

theorem abs_snd_le_horizNorm (p : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    |p.2 i| ≤ horizNorm p := by
  refine Real.abs_le_sqrt ?_
  calc p.2 i ^ 2 ≤ p.1 i ^ 2 + p.2 i ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ ∑ j, (p.1 j ^ 2 + p.2 j ^ 2) :=
        Finset.single_le_sum (f := fun j => p.1 j ^ 2 + p.2 j ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i)

theorem norm_le_horizNorm (p : (Fin k → ℝ) × (Fin k → ℝ)) : ‖p‖ ≤ horizNorm p := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (horizNorm_nonneg p)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (horizNorm_nonneg p)).2 fun i => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_fst_le_horizNorm p i
  · rw [Real.norm_eq_abs]
    exact abs_snd_le_horizNorm p i

theorem horizNorm_le_norm_coord (g : Heis k) :
    horizNorm (g.x, g.y) ≤ √(2 * k) * ‖coordEquiv k g‖ := by
  obtain ⟨h1, h2, -⟩ := coord_abs_le_of_norm_le (le_refl ‖coordEquiv k g‖)
  have h := horizNorm_sq_le_of_abs_le (u := (g.x, g.y)) h1 h2
  refine (pow_le_pow_iff_left₀ (horizNorm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h

theorem norm_horizontalFrame_le (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖horizontalFrame g p‖ ≤ (1 + √(2 * k) * ‖coordEquiv k g‖) * horizNorm p := by
  rw [horizontalFrame_apply, Prod.norm_def, Real.norm_eq_abs]
  have h1 := norm_le_horizNorm p
  have h2 : |symp g.x g.y p.1 p.2| ≤ horizNorm (g.x, g.y) * horizNorm p :=
    abs_symp_le (g.x, g.y) p
  have h3 := horizNorm_le_norm_coord g
  have h4 := horizNorm_nonneg p
  have h5 : 0 ≤ √(2 * k) * ‖coordEquiv k g‖ := by positivity
  refine max_le (by nlinarith [mul_nonneg h5 h4]) ?_
  rw [abs_div, abs_two]
  nlinarith [mul_le_mul_of_nonneg_right h3 h4, horizNorm_nonneg (g.x, g.y), mul_nonneg h5 h4]

theorem exists_horizontalDeriv_bound {F : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ → E}
    (hF : ContDiff ℝ 1 F) (hs : HasCompactSupport F) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
        ‖horizontalDeriv (fun g => F (coordEquiv k g)) g p‖ ≤ M * horizNorm p := by
  set c : ℝ := √(2 * k)
  have hcont : Continuous fun e => ‖fderiv ℝ F e‖ * (1 + c * ‖e‖) :=
    (hF.continuous_fderiv one_ne_zero).norm.mul
      (continuous_const.add (continuous_const.mul continuous_norm))
  have hsupp : HasCompactSupport fun e => ‖fderiv ℝ F e‖ * (1 + c * ‖e‖) :=
    (hs.fderiv ℝ).norm.mul_right
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hsupp
  refine ⟨max B 0, le_max_right _ _, fun g p => ?_⟩
  have hrep : coordRep (fun g => F (coordEquiv k g)) = F := rfl
  rw [horizontalDeriv, hrep, ContinuousLinearMap.comp_apply]
  calc ‖fderiv ℝ F (coordEquiv k g) (horizontalFrame g p)‖ ≤
        ‖fderiv ℝ F (coordEquiv k g)‖ * ‖horizontalFrame g p‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ F (coordEquiv k g)‖ * ((1 + c * ‖coordEquiv k g‖) * horizNorm p) :=
        mul_le_mul_of_nonneg_left (norm_horizontalFrame_le g p) (norm_nonneg _)
    _ = ‖fderiv ℝ F (coordEquiv k g)‖ * (1 + c * ‖coordEquiv k g‖) * horizNorm p := by ring
    _ ≤ max B 0 * horizNorm p :=
        mul_le_mul_of_nonneg_right (((Real.le_norm_self _).trans (hB _)).trans
          (le_max_left _ _)) (horizNorm_nonneg p)

theorem exists_lipschitz_of_contDiff (hk : 0 < k) {F : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ → E}
    (hF : ContDiff ℝ 1 F) (hs : HasCompactSupport F) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ g g' : Heis k, ‖F (coordEquiv k g') - F (coordEquiv k g)‖ ≤ M * heisDist g g' := by
  obtain ⟨M, hM0, hM⟩ := exists_horizontalDeriv_bound hF hs
  have hd : Differentiable ℝ (coordRep fun g => F (coordEquiv k g)) :=
    hF.differentiable one_ne_zero
  exact ⟨M, hM0, norm_sub_le_heisDist hk _ hM0 ((stepBound_iff_horizontalDeriv_bound hd).2 hM)⟩

end

end B0197
