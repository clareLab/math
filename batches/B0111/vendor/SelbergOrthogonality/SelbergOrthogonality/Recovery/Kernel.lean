module

public import SelbergOrthogonality.Recovery.KernelEstimates

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

namespace Selberg

theorem kernelPiece_bound {d : ℕ} (hd : 5 ≤ d) (j : ℕ) : ∃ C : ℝ, ∀ L e : ℕ, 1 ≤ L → e ≤ 1 →
    ∀ k : ℕ, ∀ v : ℝ, 0 < v →
      ‖(vDeriv^[j]) (kernelPiece d L e k) v‖ ≤
        C * v ^ (-constructionVarpi) * (1 + dyadT k) ^ j * kernelB d L k := by
  obtain ⟨CG, hCG, hG⟩ := gammaQuot_den_bound d
  obtain ⟨CI, hCI, hIm⟩ := gammaPhase_line_im_bound d
  obtain ⟨cg, hcg0, hcg⟩ := kernelAmp_bound j
  have hd2 : 1 ≤ d / 2 := by omega
  have hK1 : 0 ≤ 10 * cg 0 + 3 * (cg 1 + cg 0 * (2 * CI)) := by
    have := hcg0 0; have := hcg0 1; positivity
  refine ⟨(4 * cg 0 + 48 * (10 * cg 0 + 3 * (cg 1 + cg 0 * (2 * CI)))) * CG,
    fun L e hL he k v hv => ?_⟩
  have hT := dyadT_nonneg k
  have hD := kernelDen_pos d hL k
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hV : 0 ≤ v ^ (-constructionVarpi) := (Real.rpow_pos_of_pos hv _).le
  have hMW : ∀ y, (1 + dyadT k ≤ 8 * |y| ∨ dyadT k = 0) →
      ‖kernelWave d L e v y‖ ≤ v ^ (-constructionVarpi) * (CG / kernelDen d L k) := by
    intro y hy
    rw [kernelWave_norm d L e hv]
    exact mul_le_mul_of_nonneg_left (hG L e hL k y hy) hV
  have hMW0 : 0 ≤ v ^ (-constructionVarpi) * (CG / kernelDen d L k) := by positivity
  have hQ0 : 0 ≤ (1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k)) := by positivity
  have hm0 : 0 ≤ ((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (by linarith) (Real.rpow_pos_of_pos (by linarith) _).le
  have hmain : ‖kernelMoment d L e k j v‖ ≤
      (4 * cg 0 + 48 * (10 * cg 0 + 3 * (cg 1 + cg 0 * (2 * CI)))) *
        ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) *
          min (1 + dyadT k) (((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ))) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hT0 : dyadT 0 = 0 := rfl
      have hmin : min (1 + dyadT 0) (((L : ℝ) + dyadT 0) * (1 + dyadT 0) ^ (-(1 / 2 : ℝ))) =
          1 + dyadT 0 := by
        rw [hT0, add_zero, add_zero, Real.one_rpow, mul_one]
        exact min_eq_left hL'
      rw [hmin]
      have hsupp : ∀ y, kernelIntegrand d L e 0 j v y ≠ 0 → |y| < 2 := by
        intro y hy
        have := omegaCut_zero_support (kernelIntegrand_ne_zero hy)
        linarith
      have hsplit : ‖∫ y, kernelIntegrand d L e 0 j v y‖ ≤
          2 * ‖∫ y in (-2 : ℝ)..2, kernelIntegrand d L e 0 j v y‖ := by
        rw [integral_eq_interval_of_support hsupp]
        have := norm_nonneg (∫ y in (-2 : ℝ)..2, kernelIntegrand d L e 0 j v y)
        linarith
      refine (kernelMoment_le d L e 0 j hsplit).trans ?_
      refine (kernel_trivial d L e 0 j (M := cg 0 * ((1 + dyadT 0) ^ j *
        (v ^ (-constructionVarpi) * (CG / kernelDen d L 0)))) (by norm_num) ?_).trans ?_
      · intro y hy
        have hy4 : |y| ≤ 4 * (1 + dyadT 0) := by
          rw [hT0, abs_le]; constructor <;> linarith [hy.1, hy.2]
        have h0 := hcg 0 (1 + dyadT 0)⁻¹ le_rfl y hy4 0
        simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
        rw [kernelIntegrand_eq, norm_mul]
        have := mul_le_mul h0 (hMW y (Or.inr hT0)) (norm_nonneg _) (by have := hcg0 0; positivity)
        linarith
      · have h48 : 0 ≤ 48 * (10 * cg 0 + 3 * (cg 1 + cg 0 * (2 * CI))) *
            ((1 + dyadT 0) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L 0))) * (1 + dyadT 0) := by
          rw [hT0]; positivity
        rw [hT0] at h48 ⊢
        nlinarith
    · have hT1 := dyadT_one_le hk
      have hyb : ∀ y ∈ Icc (dyadT k / 2) (2 * dyadT k), 0 < y ∧ |y| ≤ 4 * (1 + dyadT k) ∧
          (1 + dyadT k ≤ 8 * |y| ∨ dyadT k = 0) := by
        intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        refine ⟨hy0, ?_, Or.inl ?_⟩ <;> rw [abs_of_pos hy0] <;> linarith [hy.1, hy.2]
      have hsplit : ‖∫ y, kernelIntegrand d L e k j v y‖ ≤
          2 * ‖∫ y in (dyadT k / 2)..(2 * dyadT k), kernelIntegrand d L e k j v y‖ := by
        refine integral_symm_le (kernelIntegrand_continuous d L e k j hv)
          (kernelIntegrand_neg d L e k j hv) (by linarith) (by linarith) ?_
        intro y hy
        exact omegaCut_support_strict hk (kernelIntegrand_ne_zero hy)
      have hmom := kernelMoment_le d L e k j hsplit
      have hg0 : ∀ y ∈ Icc (dyadT k / 2) (2 * dyadT k),
          ‖kernelAmp j k y‖ ≤ cg 0 * (1 + dyadT k) ^ j := by
        intro y hy
        have h0 := hcg k (1 + dyadT k)⁻¹ le_rfl y (hyb y hy).2.1 0
        simpa using h0
      have htriv : ‖kernelMoment d L e k j v‖ ≤ 4 * cg 0 *
          ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) * (1 + dyadT k) := by
        refine hmom.trans ((kernel_trivial d L e k j (M := cg 0 * ((1 + dyadT k) ^ j *
          (v ^ (-constructionVarpi) * (CG / kernelDen d L k)))) (by linarith) ?_).trans ?_)
        · intro y hy
          rw [kernelIntegrand_eq, norm_mul]
          have := mul_le_mul (hg0 y hy) (hMW y (hyb y hy).2.2) (norm_nonneg _)
            (by have := hcg0 0; positivity)
          linarith
        · have : 0 ≤ cg 0 * ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) :=
            mul_nonneg (hcg0 0) hQ0
          nlinarith
      have hMb : ∀ y ∈ Icc (dyadT k / 2) (2 * dyadT k),
          ‖kernelAmp j k y‖ * ‖kernelWave d L e v y‖ ≤
            cg 0 * ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) := by
        intro y hy
        have := mul_le_mul (hg0 y hy) (hMW y (hyb y hy).2.2) (norm_nonneg _)
          (by have := hcg0 0; positivity)
        linarith
      have hM1 : ∀ y ∈ Icc (dyadT k / 2) (2 * dyadT k),
          (‖deriv (kernelAmp j k) y‖ + ‖kernelAmp j k y‖ *
            |(gammaPhase d L e (line constructionVarpi y)).im|) * ‖kernelWave d L e v y‖ ≤
            (cg 1 + cg 0 * (2 * CI)) * (1 + dyadT k)⁻¹ *
              ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) := by
        intro y hy
        obtain ⟨hy0, hy4, hy8⟩ := hyb y hy
        have h1 := hcg k (1 + dyadT k)⁻¹ le_rfl y hy4 1
        simp only [iteratedDeriv_one, pow_one] at h1
        have hI : |(gammaPhase d L e (line constructionVarpi y)).im| ≤ 2 * CI * (1 + dyadT k)⁻¹ := by
          refine (hIm L e y).trans ?_
          rw [abs_of_pos hy0, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [hy.1]
        have h2 := mul_le_mul (hg0 y hy) hI (abs_nonneg _) (by have := hcg0 0; positivity)
        have hsum : ‖deriv (kernelAmp j k) y‖ + ‖kernelAmp j k y‖ *
            |(gammaPhase d L e (line constructionVarpi y)).im| ≤
              (cg 1 + cg 0 * (2 * CI)) * (1 + dyadT k)⁻¹ * (1 + dyadT k) ^ j := by
          linarith
        have := mul_le_mul hsum (hMW y hy8) (norm_nonneg _)
          (by have := hcg0 0; have := hcg0 1; positivity)
        linarith
      have hcurv : ∀ y ∈ Icc (dyadT k / 2) (2 * dyadT k),
          (1 + dyadT k) / (576 * ((L : ℝ) + dyadT k) ^ 2) ≤
            (gammaPhase2 d L e (line constructionVarpi y) * Complex.I).re := by
        intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        have h1 := gammaPhase2_line_neg_im_ge d L e hd2 hL hy0
        have h2 := twistDiscreteShift_zero_le (L := L) hd2
        have h3 := twistDiscreteShift_ge_one (d := d) hL ⟨0, hd2⟩
        rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
        refine le_trans ?_ h1
        have hϖ : constructionVarpi = 1 / 1000 := rfl
        have hZ0 : 0 < constructionVarpi + twistDiscreteShift d L ⟨0, hd2⟩ + y := by
          rw [hϖ]; linarith
        have hZ : constructionVarpi + twistDiscreteShift d L ⟨0, hd2⟩ + y ≤ 3 * ((L : ℝ) + dyadT k) := by
          rw [hϖ]; linarith [hy.2]
        have hZ2 := pow_le_pow_left₀ hZ0.le hZ 2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : 1 + dyadT k ≤ 4 * y := by linarith [hy.1]
        calc (1 + dyadT k) * (16 * (constructionVarpi + twistDiscreteShift d L ⟨0, hd2⟩ + y) ^ 2)
            ≤ (4 * y) * (16 * (constructionVarpi + twistDiscreteShift d L ⟨0, hd2⟩ + y) ^ 2) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ ≤ (4 * y) * (16 * (3 * ((L : ℝ) + dyadT k)) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              linarith
          _ = y * (576 * ((L : ℝ) + dyadT k) ^ 2) := by ring
      have hΛ : 0 < (1 + dyadT k) / (576 * ((L : ℝ) + dyadT k) ^ 2) := by positivity
      have hvdc := vdc_core (u := Real.log v) (by linarith : dyadT k / 2 ≤ 2 * dyadT k)
        (mul_nonneg (hcg0 0) hQ0) hΛ (g := kernelAmp j k) (g' := deriv (kernelAmp j k))
        (χ := fun y => gammaPhase d L e (line constructionVarpi y))
        (χ' := fun y => gammaPhase2 d L e (line constructionVarpi y) * Complex.I) (W := kernelWave d L e v)
        (fun y => ((kernelAmp_contDiff j k).differentiable (by simp) y).hasDerivAt)
        ((kernelAmp_contDiff j k).continuous_deriv (by simp))
        (fun y => gammaPhase_line_hasDerivAt d L e y) (gammaPhase2_line_continuous d L e)
        (fun y => kernelWave_hasDerivAt d L e hv y) hMb hM1 hcurv
      have hsq : 1 / Real.sqrt ((1 + dyadT k) / (576 * ((L : ℝ) + dyadT k) ^ 2)) =
          24 * (((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.sqrt_div (by linarith), show (576 : ℝ) * ((L : ℝ) + dyadT k) ^ 2 =
          (24 * ((L : ℝ) + dyadT k)) ^ 2 by ring, Real.sqrt_sq (by linarith), one_div_div,
          Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
        ring
      have hba : (2 * dyadT k - dyadT k / 2) * ((1 + dyadT k)⁻¹) ≤ 3 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        linarith
      have hc1 : 0 ≤ (cg 1 + cg 0 * (2 * CI)) * ((1 + dyadT k) ^ j *
          (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) := by
        have := hcg0 0; have := hcg0 1; positivity
      have hnum : 10 * (cg 0 * ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k)))) +
          2 * ((2 * dyadT k - dyadT k / 2) * ((cg 1 + cg 0 * (2 * CI)) * (1 + dyadT k)⁻¹ *
            ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))))) ≤
          (10 * cg 0 + 3 * (cg 1 + cg 0 * (2 * CI))) *
            ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) := by
        have := mul_le_mul_of_nonneg_right hba hc1
        nlinarith
      have hvdc' : ‖kernelMoment d L e k j v‖ ≤ 48 * (10 * cg 0 + 3 * (cg 1 + cg 0 * (2 * CI))) *
          ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))) *
            (((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ))) := by
        refine hmom.trans ?_
        have he : ∫ y in (dyadT k / 2)..(2 * dyadT k), kernelIntegrand d L e k j v y =
            ∫ y in (dyadT k / 2)..(2 * dyadT k), kernelAmp j k y * kernelWave d L e v y := by
          simp_rw [kernelIntegrand_eq]
        rw [he]
        refine hvdc.trans ?_
        rw [div_eq_mul_one_div _ (Real.sqrt _), hsq]
        have := mul_le_mul_of_nonneg_right hnum
          (by positivity : (0 : ℝ) ≤ 24 * (((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ))))
        nlinarith
      have h := le_mul_min (x := ‖kernelMoment d L e k j v‖)
        (a := 4 * cg 0 * ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))))
        (b := 48 * (10 * cg 0 + 3 * (cg 1 + cg 0 * (2 * CI))) *
          ((1 + dyadT k) ^ j * (v ^ (-constructionVarpi) * (CG / kernelDen d L k))))
        (p := 1 + dyadT k) (q := ((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ)))
        (mul_nonneg (mul_nonneg (by norm_num) (hcg0 0)) hQ0) (mul_nonneg (by positivity) hQ0)
        (by linarith) hm0 htriv hvdc'
      refine h.trans_eq ?_
      ring
  rw [kernelPiece_vDeriv_eq d L e k j hv, kernelB_eq]
  refine hmain.trans_eq ?_
  ring

theorem kernelPiece_decay (d : ℕ) : ∃ K₀ : ℝ, ∀ j k₀ : ℕ, ∃ C : ℝ,
    ∀ L e : ℕ, 1 ≤ L → e ≤ 1 → ∀ k : ℕ, ∀ v : ℝ, 0 < v →
      K₀ ≤ |Real.log v - kernelC d L k| →
        ‖(vDeriv^[j]) (kernelPiece d L e k) v‖ ≤
          C * v ^ (-constructionVarpi) * (1 + dyadT k) ^ ((j : ℝ) + 3 / 2) * kernelB d L k *
            ((1 + dyadT k) * |Real.log v - kernelC d L k|) ^ (-(k₀ : ℝ)) := by
  obtain ⟨C0, hC0, hdisk⟩ := kernel_disk_bound d
  obtain ⟨CG, hCG, hG⟩ := gammaQuot_den_bound d
  refine ⟨2 * C0 + 1, fun j k₀ => ?_⟩
  obtain ⟨cg, hcg0, hcg⟩ := kernelAmp_bound j
  have hnc := nspConst_nonneg hcg0 (fun m => Nat.cast_nonneg (m.factorial)) k₀ 0
  refine ⟨4 * CG * nspConst cg (fun m => (m.factorial : ℝ)) k₀ 0 * 4000 ^ k₀,
    fun L e hL he k v hv hK => ?_⟩
  have hX0 : 0 < |Real.log v - kernelC d L k| := by linarith
  have hX : 2 * C0 ≤ |Real.log v - kernelC d L k| := by linarith
  have hT := dyadT_nonneg k
  have hD := kernelDen_pos d hL k
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hV : 0 ≤ v ^ (-constructionVarpi) := (Real.rpow_pos_of_pos hv _).le
  have hMW : ∀ y, (1 + dyadT k ≤ 8 * |y| ∨ dyadT k = 0) →
      ‖kernelWave d L e v y‖ ≤ v ^ (-constructionVarpi) * (CG / kernelDen d L k) := by
    intro y hy
    rw [kernelWave_norm d L e hv]
    exact mul_le_mul_of_nonneg_left (hG L e hL k y hy) hV
  have hMW0 : 0 ≤ v ^ (-constructionVarpi) * (CG / kernelDen d L k) := by positivity
  have hmain : ‖kernelMoment d L e k j v‖ ≤ 4 * (1 + dyadT k) *
      (v ^ (-constructionVarpi) * (CG / kernelDen d L k) *
        (nspConst cg (fun m => (m.factorial : ℝ)) k₀ 0 * (1 + dyadT k) ^ j *
          (4000 / ((1 + dyadT k) * |Real.log v - kernelC d L k|)) ^ k₀)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hT0 : dyadT 0 = 0 := rfl
      have hϖ : (0 : ℝ) < constructionVarpi / 2 := by norm_num [constructionVarpi]
      refine kernel_decay_core d L e 0 j hv (α := -2) (β := 2) (ρ := constructionVarpi / 2) (C0 := C0)
        (by norm_num) (V := {y | 1 < |y|}) (isOpen_lt continuous_const continuous_abs)
        (by norm_num) (by norm_num) ?_ hϖ ?_ ?_ hX0 hX ?_ hMW0 ?_ hcg0 ?_ ?_ k₀
      · intro y hy
        by_contra h
        have := omegaCut_zero_support h
        change 1 < |y| at hy
        linarith
      · rw [hT0]; norm_num [constructionVarpi]
      · rw [hT0]; norm_num
      · intro y hy w hw
        have hy4 : |y| ≤ 4 * (1 + dyadT 0) := by
          rw [hT0, abs_le]; constructor <;> linarith [hy.1, hy.2]
        exact hdisk L e hL he 0 y (constructionVarpi / 2) hy4 (Or.inr hT0) (Or.inl rfl) w hw
      · intro y _
        exact hMW y (Or.inr hT0)
      · intro y hy m
        have hy4 : |y| ≤ 4 * (1 + dyadT 0) := by
          rw [hT0, abs_le]; constructor <;> linarith [hy.1, hy.2]
        refine hcg 0 (1 / (constructionVarpi / 2)) ?_ y hy4 m
        rw [hT0]; norm_num [constructionVarpi]
      · have hsupp : ∀ y, kernelIntegrand d L e 0 j v y ≠ 0 → |y| < 2 := by
          intro y hy
          have := omegaCut_zero_support (kernelIntegrand_ne_zero hy)
          linarith
        rw [integral_eq_interval_of_support hsupp]
        have := norm_nonneg (∫ y in (-2 : ℝ)..2, kernelIntegrand d L e 0 j v y)
        linarith
    · have hT1 := dyadT_one_le hk
      refine kernel_decay_core d L e k j hv (α := dyadT k / 4) (β := 4 * dyadT k)
        (ρ := dyadT k / 8) (C0 := C0) (by linarith)
        (V := Ioo (dyadT k / 8) (dyadT k / 2) ∪ Ioo (2 * dyadT k) (8 * dyadT k))
        (isOpen_Ioo.union isOpen_Ioo) (Or.inl ⟨by linarith, by linarith⟩)
        (Or.inr ⟨by linarith, by linarith⟩) ?_ (by linarith) ?_ (by linarith) hX0 hX ?_ hMW0 ?_
        hcg0 ?_ ?_ k₀
      · intro y hy
        by_contra h
        have h2 := omegaCut_support_strict hk h
        rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [abs_of_pos (by linarith)] at h2; linarith [h2.1]
        · rw [abs_of_pos (by linarith)] at h2; linarith [h2.2]
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · intro y hy w hw
        have hy0 : 0 < y := by linarith [hy.1]
        have hy4 : |y| ≤ 4 * (1 + dyadT k) := by rw [abs_of_pos hy0]; linarith [hy.2]
        have hy8 : 1 + dyadT k ≤ 8 * |y| := by rw [abs_of_pos hy0]; linarith [hy.1]
        exact hdisk L e hL he k y (dyadT k / 8) hy4 (Or.inl hy8)
          (Or.inr ⟨by linarith, by linarith [hy.1]⟩) w hw
      · intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        exact hMW y (Or.inl (by rw [abs_of_pos hy0]; linarith [hy.1]))
      · intro y hy m
        have hy0 : 0 < y := by linarith [hy.1]
        have hy4 : |y| ≤ 4 * (1 + dyadT k) := by rw [abs_of_pos hy0]; linarith [hy.2]
        refine hcg k (1 / (dyadT k / 8)) ?_ y hy4 m
        rw [inv_le_comm₀ (by linarith) (by positivity), one_div, inv_inv]
        linarith
      · refine integral_symm_le (kernelIntegrand_continuous d L e k j hv)
          (kernelIntegrand_neg d L e k j hv) (by linarith) (by linarith) ?_
        intro y hy
        have := omegaCut_support_strict hk (kernelIntegrand_ne_zero hy)
        constructor <;> linarith [this.1, this.2]
  rw [kernelPiece_vDeriv_eq d L e k j hv]
  refine hmain.trans ?_
  rw [kernelB_eq]
  exact decay_arith j k₀ (by linarith) (by linarith) hD hV hCG.le hnc hX0

end Selberg
