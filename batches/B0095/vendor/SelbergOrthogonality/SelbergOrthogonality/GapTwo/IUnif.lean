module

public import SelbergOrthogonality.GapTwo.IParam

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

theorem norm_F1_le_zero (d κ : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) {Y X : ℝ} (hYX : 0 ≤ Y / X) (Λ : ℝ)
    (w : ℂ) (u θ : ℝ) (hc : 0 ≤ Real.cos (κ * θ)) :
    ‖F1 d κ S b Y X Λ w ((u : ℂ) + θ * I)‖ ≤ ‖F1 d κ S b 0 1 Λ w ((u : ℂ) + θ * I)‖ := by
  rw [norm_F1, norm_F1]
  apply Real.exp_le_exp.mpr
  have := mul_nonneg hYX (mul_nonneg (Real.exp_pos (κ * u)).le hc)
  simp only [zero_div, zero_mul, neg_zero, zero_sub]
  linarith

theorem diag_eq (t : ℝ) : (1 - I) * (t : ℂ) = (t : ℂ) + ((-t : ℝ) : ℂ) * I := by
  push_cast; ring

theorem rayI_unif {d : ℝ} (hd : 1 < d) {f : Phase} (hf : f.Good d) (Lr : ℝ) {α : ℂ} {σ : ℝ}
    (hp0 : 0 < α.re - d * σ) {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      ‖RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X)‖ ≤ C := by
  have hd0 : 0 < d := by linarith
  set w : ℂ := (α - d * σ) / d with hwdef
  have hw : 0 < w.re := by
    have : w.re = (α.re - d * σ) / d := by simp [w, Complex.div_ofReal_re]
    rw [this]; positivity
  have hκ : 0 < f.lexp := hf.lexp_pos
  have hκd : 1 / d < f.lexp := by rw [div_lt_iff₀ hd0]; linarith [hf.2.1, mul_comm d f.lexp]
  have hκS : f.lexp ∈ f.support := hf.lexp_mem
  have hS : ∀ e ∈ f.support, 0 < e ∧ e ≤ f.lexp := fun e he => ⟨hf.2.2.2 e he, hf.le_lexp he⟩
  set Λ := Real.exp ((Lr + Real.log n) / d) * Real.exp (1 / d * (0 : ℝ)) with hΛdef
  have hΛ : 0 < Λ := by positivity
  set b : ℝ → ℝ := fun e => 2 * π * f e * Real.exp (e * (0 : ℝ)) / Λ with hbdef
  have hbκ : 0 < b f.lexp := by
    have := hf.lead_pos
    simp only [b]
    exact div_pos (by unfold Phase.lead at this; positivity) hΛ
  set φ := min (1 / 2) (1 / (2 * f.lexp)) with hφdef
  have hφ : 0 < φ := lt_min (by norm_num) (by positivity)
  have hφ1 : φ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hκφ : f.lexp * φ ≤ 1 / 2 := by
    calc f.lexp * φ ≤ f.lexp * (1 / (2 * f.lexp)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
      _ = 1 / 2 := by field_simp
  have hcos : 0 ≤ Real.cos (f.lexp * φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsκ : 0 < Real.sin (f.lexp * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hsd : 0 < Real.sin (1 / d * φ) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have : 1 / d * φ ≤ 1 * 1 := mul_le_mul (by rw [div_le_one hd0]; linarith) hφ1 hφ.le zero_le_one
    linarith [Real.pi_gt_three]
  obtain ⟨C1, hC1⟩ := F1_bound_left d f.lexp hκS hS hd0 b 0 1 Λ w φ
  obtain ⟨C3, -, -, hC3⟩ := F1_bound hd0 hκd hκS hS b 0 1 Λ hw (c := Λ * b f.lexp * Real.sin (f.lexp * φ))
    (T := φ) (by positivity)
  obtain ⟨C4, -, -, hC4⟩ := F2_bound (Λ := Λ) hd0 hw (c := Λ * Real.sin (1 / d * φ)) (T := φ)
    (by positivity)
  have hcont0 := (F1_differentiable d f.lexp f.support b 0 1 Λ w).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -φ) (b := φ)).exists_bound_of_continuousOn
    (f := fun t : ℝ => F1 d f.lexp f.support b 0 1 Λ w ((1 - I) * t)) (by fun_prop)
  have hm : 0 < min 1 w.re := lt_min one_pos hw
  refine ⟨‖cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n))‖ * ‖cexp (w * ((0 : ℝ) : ℂ))‖ *
    ((∫ u in Iic (-φ), C1 * Real.exp (w.re * u)) + M * 2 * (φ - -φ) +
      (∫ u : ℝ, C3 * Real.exp (-(min 1 w.re * |u|))) +
      ∫ u : ℝ, C4 * Real.exp (-(min 1 w.re * |u|))), fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hYX : 0 ≤ Real.exp (f.lexp * 0) / X := by positivity
  have hψ := psiX_pos hf hX0
  have hψπ : |psiX f X| < π := by
    rw [abs_of_pos hψ]; linarith [psiX_le_one f X, Real.pi_gt_three]
  have hc1 : 0 < Real.exp (f.lexp * 0) * (1 / (2 * X)) := by positivity
  have hc2 : 0 < Λ * Real.sin (1 / d * min (psiX f X) φ) := by
    have hm0 : 0 < min (psiX f X) φ := lt_min hψ hφ
    have : 1 / d * min (psiX f X) φ ≤ 1 * 1 :=
      mul_le_mul (by rw [div_le_one hd0]; linarith) ((min_le_right _ _).trans hφ1) hm0.le zero_le_one
    exact mul_pos hΛ (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three]))
  have h1 := h1_psiX hf hX hκφ 0 hΛ.ne'
  have h2 := h2_psiX hd hf hX0 hφ hφ1 hΛ.le
  have hctr := iterm_contour hd0 hκd hκS hS b (Real.exp (f.lexp * 0)) X Λ hw hψ hφ (lt_min hc1 hc2)
    (fun θ hθ => (min_le_left _ _).trans (h1 θ hθ)) (fun θ hθ => (min_le_right _ _).trans (h2 θ hθ))
  have hRI := rayI_line f X hd0 Lr α σ hn hψπ 0
  rw [hRI, norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hctr]
  have e1 : ‖∫ u in Iic (-φ), F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w ((u : ℂ) + φ * I)‖ ≤
      ∫ u in Iic (-φ), C1 * Real.exp (w.re * u) := by
    refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hw (-φ)).const_mul C1)
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun u hu => ?_))
    exact (norm_F1_le_zero d f.lexp f.support b hYX Λ w u φ hcos).trans
      (hC1 u φ (le_trans hu (by linarith)) (by rw [abs_of_pos hφ]))
  have e2 : ‖∫ t in (-φ)..φ, F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w ((1 - I) * t) * (1 - I)‖ ≤
      M * 2 * |φ - -φ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have htI : t ∈ Icc (-φ) φ := ⟨ht.1.le, ht.2⟩
    have hct : 0 ≤ Real.cos (f.lexp * -t) := by
      have ht' := abs_le.mpr ⟨htI.1, htI.2⟩
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · nlinarith [abs_le.mp ht', Real.pi_gt_three]
      · nlinarith [abs_le.mp ht', Real.pi_gt_three]
    have hγ : ‖(1 : ℂ) - I‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, Complex.norm_I]; norm_num)
    rw [norm_mul, diag_eq]
    refine mul_le_mul ((norm_F1_le_zero d f.lexp f.support b hYX Λ w t (-t) hct).trans ?_) hγ
      (norm_nonneg _) ((norm_nonneg _).trans (hM t htI))
    have := hM t htI
    rwa [diag_eq] at this
  have e3 : ‖∫ u in Ioi φ, F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w
      ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)‖ ≤ ∫ u : ℝ, C3 * Real.exp (-(min 1 w.re * |u|)) := by
    refine setInt_norm_le measurableSet_Ioi ((integrable_exp_neg_abs hm).const_mul C3)
      (fun u => ?_) fun u _ => ?_
    · have := (norm_nonneg _).trans (hC3 0 (-φ) (by rw [abs_neg, abs_of_pos hφ])
        (by rw [mul_neg, Real.sin_neg, Real.cos_neg]; simp))
      have h0 : 0 ≤ C3 := by
        by_contra h; push Not at h
        have : C3 * Real.exp (-(min 1 w.re * |(0:ℝ)|)) < 0 := mul_neg_of_neg_of_pos h (Real.exp_pos _)
        linarith
      positivity
    · have hc' : 0 ≤ Real.cos (f.lexp * -φ) := by rw [mul_neg, Real.cos_neg]; exact hcos
      exact (norm_F1_le_zero d f.lexp f.support b hYX Λ w u (-φ) hc').trans
        (hC3 u (-φ) (by rw [abs_neg, abs_of_pos hφ]) (by rw [mul_neg, Real.sin_neg, Real.cos_neg]; simp))
  have e4 : ‖∫ u : ℝ, F2 d Λ w ((u : ℂ) + φ * I)‖ ≤ ∫ u : ℝ, C4 * Real.exp (-(min 1 w.re * |u|)) :=
    norm_integral_le_of_norm_le ((integrable_exp_neg_abs hm).const_mul C4)
      (Eventually.of_forall fun u => hC4 u φ (by rw [abs_of_pos hφ]) le_rfl)
  calc ‖(∫ u in Iic (-φ), F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w ((u : ℂ) + φ * I)) +
        (∫ t in (-φ)..φ, F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w ((1 - I) * t) * (1 - I)) +
        (∫ u in Ioi φ, F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w
          ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) - ∫ u : ℝ, F2 d Λ w ((u : ℂ) + φ * I)‖
      ≤ ‖∫ u in Iic (-φ), F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w ((u : ℂ) + φ * I)‖ +
        ‖∫ t in (-φ)..φ, F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w ((1 - I) * t) * (1 - I)‖ +
        ‖∫ u in Ioi φ, F1 d f.lexp f.support b (Real.exp (f.lexp * 0)) X Λ w
          ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)‖ + ‖∫ u : ℝ, F2 d Λ w ((u : ℂ) + φ * I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by
        rw [abs_of_nonneg (by linarith)] at e2
        linarith

end Selberg.GapTwo
