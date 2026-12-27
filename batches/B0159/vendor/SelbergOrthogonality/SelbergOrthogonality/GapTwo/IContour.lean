module

public import SelbergOrthogonality.GapTwo.LogBounds

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

theorem F1_bound_left (d κ : ℝ) {S : Finset ℝ} (hκS : κ ∈ S) (hS : ∀ e ∈ S, 0 < e ∧ e ≤ κ)
    (hd : 0 < d) (b : ℝ → ℝ) (Y X Λ : ℝ) (w : ℂ) (T : ℝ) :
    ∃ C : ℝ, ∀ u θ : ℝ, u ≤ 0 → |θ| ≤ T →
      ‖F1 d κ S b Y X Λ w ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (w.re * u) := by
  have hκ : 0 < κ := (hS κ hκS).1
  set M := |Y / X| + |Λ * b κ| + |Λ| + ∑ e ∈ S.erase κ, |Λ * b e| + |w.im| * T
  refine ⟨Real.exp M, fun u θ hu hθ => ?_⟩
  rw [norm_F1, Psi_im, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hE := F1_exponent_le d κ hκS b Y X Λ u θ
  have hwim : -(w.im * θ) ≤ |w.im| * T := by
    have := abs_mul w.im θ
    have := neg_abs_le (w.im * θ)
    have : |w.im| * |θ| ≤ |w.im| * T := by gcongr
    linarith
  have hk1 : Real.exp (κ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hk0 := Real.exp_pos (κ * u)
  have htop : -((Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ)) * Real.exp (κ * u)) ≤
      |Y / X| + |Λ * b κ| := by
    have h1 : |Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ)| ≤ |Y / X| + |Λ * b κ| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := Real.abs_cos_le_one (κ * θ)
      have := Real.abs_sin_le_one (κ * θ)
      have := abs_nonneg (Y / X)
      have := abs_nonneg (Λ * b κ)
      nlinarith
    have h2 := neg_abs_le ((Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ)) * Real.exp (κ * u))
    rw [abs_mul, abs_of_pos hk0] at h2
    have := abs_nonneg (Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ))
    nlinarith
  have hexp1 : Real.exp (1 / d * u) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ 1 / d := by positivity
    nlinarith)
  have hsum : ∑ e ∈ S.erase κ, |Λ * b e| * Real.exp (e * u) ≤ ∑ e ∈ S.erase κ, |Λ * b e| := by
    refine Finset.sum_le_sum fun e he => ?_
    have he0 := (hS e (Finset.mem_of_mem_erase he)).1
    have : Real.exp (e * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have := abs_nonneg (Λ * b e)
    nlinarith
  have hΛ : |Λ| * Real.exp (1 / d * u) ≤ |Λ| := by
    have := abs_nonneg Λ; nlinarith
  linarith

theorem exp_decay_le {C m ε x : ℝ} (hm : 0 < m) (hε : 0 < ε) (hx : |C| / (m * ε) ≤ x) :
    C * Real.exp (-(m * x)) ≤ ε := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h1 : C * Real.exp (-(m * x)) ≤ |C| * Real.exp (-(m * x)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  have h2 : Real.exp (-(m * x)) ≤ (1 + m * x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (m * x)])
  have h3 : |C| ≤ ε * (1 + m * x) := by
    rw [div_le_iff₀ (by positivity)] at hx
    nlinarith [abs_nonneg C]
  calc C * Real.exp (-(m * x)) ≤ |C| * (1 + m * x)⁻¹ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ ≤ ε * (1 + m * x) * (1 + m * x)⁻¹ := by gcongr
    _ = ε := by field_simp

theorem hlim_of_bound {F : ℂ → ℂ} {a b C m : ℝ} (hm : 0 < m)
    (h : ∀ u θ : ℝ, a ≤ θ → θ ≤ b → ‖F ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (-(m * |u|))) :
    ∀ ε > 0, ∃ R, ∀ z : ℂ, R ≤ |z.re| → a ≤ z.im → z.im ≤ b → ‖F z‖ ≤ ε := by
  intro ε hε
  refine ⟨|C| / (m * ε), fun z hz h1 h2 => ?_⟩
  have := h z.re z.im h1 h2
  rw [Complex.re_add_im] at this
  exact this.trans (exp_decay_le hm hε hz)

theorem hdec_of_bound {F : ℂ → ℂ} {a b C m : ℝ} (hm : 0 < m)
    (h : ∀ u θ : ℝ, u ≤ 0 → a ≤ θ → θ ≤ b → ‖F ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (m * u)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ u ≤ R, ∀ θ ∈ Icc a b, ‖F ((u : ℂ) + θ * I)‖ ≤ ε := by
  intro ε hε
  refine ⟨-(|C| / (m * ε)), fun u hu θ hθ => ?_⟩
  have hu0 : u ≤ 0 := hu.trans (by have : 0 ≤ |C| / (m * ε) := by positivity
                                   linarith)
  refine (h u θ hu0 hθ.1 hθ.2).trans ?_
  have := exp_decay_le (C := C) (x := -u) hm hε (by linarith)
  rwa [show -(m * -u) = m * u by ring] at this

theorem line_cont {F : ℂ → ℂ} (hF : Continuous F) (θ : ℝ) :
    Continuous fun u : ℝ => F ((u : ℂ) + θ * I) := by fun_prop

theorem hline_eq' {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b C m : ℝ} (hm : 0 < m)
    (h : ∀ u θ : ℝ, min a b ≤ θ → θ ≤ max a b → ‖F ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (-(m * |u|))) :
    ∫ u : ℝ, F ((u : ℂ) + a * I) = ∫ u : ℝ, F ((u : ℂ) + b * I) := by
  have hint : ∀ θ : ℝ, min a b ≤ θ → θ ≤ max a b → Integrable fun u : ℝ => F ((u : ℂ) + θ * I) :=
    fun θ h1 h2 => integrable_of_exp_abs (line_cont hF.continuous θ) hm fun u => h u θ h1 h2
  rcases le_total a b with hab | hab
  · have h' : ∀ u θ : ℝ, a ≤ θ → θ ≤ b → ‖F ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (-(m * |u|)) :=
      fun u θ h1 h2 => h u θ (by rw [min_eq_left hab]; exact h1) (by rw [max_eq_right hab]; exact h2)
    exact hline_eq hab (fun z _ _ => hF z) (hlim_of_bound hm h')
      (hint a (min_le_left _ _) (le_max_left _ _)) (hint b (min_le_right _ _) (le_max_right _ _))
  · have h' : ∀ u θ : ℝ, b ≤ θ → θ ≤ a → ‖F ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (-(m * |u|)) :=
      fun u θ h1 h2 => h u θ (by rw [min_eq_right hab]; exact h1) (by rw [max_eq_left hab]; exact h2)
    exact (hline_eq hab (fun z _ _ => hF z) (hlim_of_bound hm h')
      (hint b (min_le_right _ _) (le_max_right _ _)) (hint a (min_le_left _ _) (le_max_left _ _))).symm

theorem iterm_contour {d κ : ℝ} (hd : 0 < d) (hκd : 1 / d < κ) {S : Finset ℝ} (hκS : κ ∈ S)
    (hS : ∀ e ∈ S, 0 < e ∧ e ≤ κ) (b : ℝ → ℝ) (Y X Λ : ℝ) {w : ℂ} (hw : 0 < w.re)
    {ψ φ c : ℝ} (hψ : 0 < ψ) (hφ : 0 < φ) (hc : 0 < c)
    (h1 : ∀ θ ∈ Icc (-φ) ψ, c ≤ Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ))
    (h2 : ∀ θ ∈ Icc (min ψ φ) (max ψ φ), c ≤ Λ * Real.sin (1 / d * θ)) :
    ∫ u : ℝ, (F1 d κ S b Y X Λ w ((u : ℂ) + ψ * I) - F2 d Λ w ((u : ℂ) + ψ * I)) =
      (∫ u in Iic (-φ), F1 d κ S b Y X Λ w ((u : ℂ) + φ * I)) +
        (∫ t in (-φ)..φ, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I)) +
        (∫ u in Ioi φ, F1 d κ S b Y X Λ w ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) -
        ∫ u : ℝ, F2 d Λ w ((u : ℂ) + φ * I) := by
  set G1 := F1 d κ S b Y X Λ w
  set G2 := F2 d Λ w
  have hG1 : Differentiable ℂ G1 := F1_differentiable d κ S b Y X Λ w
  have hG2 : Differentiable ℂ G2 := F2_differentiable d Λ w
  set T := ψ + φ
  obtain ⟨C1, m1, hm1, hB1⟩ := F1_bound hd hκd hκS hS b Y X Λ hw (T := T) hc
  obtain ⟨C2, m2, hm2, hB2⟩ := F2_bound (Λ := Λ) hd hw (T := T) hc
  obtain ⟨C3, hB3⟩ := F1_bound_left d κ hκS hS hd b Y X Λ w T
  have hB1' : ∀ u θ : ℝ, min (-φ) ψ ≤ θ → θ ≤ max (-φ) ψ →
      ‖G1 ((u : ℂ) + θ * I)‖ ≤ C1 * Real.exp (-(min 1 w.re * |u|)) := by
    intro u θ ha hb
    rw [min_eq_left (by linarith)] at ha
    rw [max_eq_right (by linarith)] at hb
    exact hB1 u θ (abs_le.mpr ⟨by linarith, by linarith⟩) (h1 θ ⟨ha, hb⟩)
  have hB2' : ∀ u θ : ℝ, min ψ φ ≤ θ → θ ≤ max ψ φ →
      ‖G2 ((u : ℂ) + θ * I)‖ ≤ C2 * Real.exp (-(min 1 w.re * |u|)) := by
    intro u θ ha hb
    have hθ0 : 0 ≤ θ := le_trans (le_min hψ.le hφ.le) ha
    have hθT : θ ≤ T := hb.trans (max_le (by linarith) (by linarith))
    exact hB2 u θ (abs_le.mpr ⟨by linarith, hθT⟩) (h2 θ ⟨ha, hb⟩)
  have hm : 0 < min 1 w.re := lt_min one_pos hw
  have hI1 : ∀ θ : ℝ, -φ ≤ θ → θ ≤ ψ → Integrable fun u : ℝ => G1 ((u : ℂ) + θ * I) :=
    fun θ ha hb => integrable_of_exp_abs (line_cont hG1.continuous θ) hm fun u =>
      hB1' u θ (by rw [min_eq_left (by linarith)]; exact ha) (by rw [max_eq_right (by linarith)]; exact hb)
  have hI2 : Integrable fun u : ℝ => G2 ((u : ℂ) + ψ * I) :=
    integrable_of_exp_abs (line_cont hG2.continuous ψ) hm fun u =>
      hB2' u ψ (min_le_left _ _) (le_max_left _ _)
  rw [integral_sub (hI1 ψ (by linarith) le_rfl) hI2]
  rw [← hline_eq' hG1 hm hB1', hline_eq' hG2 hm hB2']
  have hIφ := hI1 (-φ) le_rfl (by linarith)
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := φ) (hIφ.integrableOn) (hIφ.integrableOn)]
  have hdec : ∀ ε > 0, ∃ R : ℝ, ∀ u ≤ R, ∀ θ ∈ Icc (-φ) φ, ‖G1 ((u : ℂ) + θ * I)‖ ≤ ε :=
    hdec_of_bound hw fun u θ hu ha hb => hB3 u θ hu (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hleft : IntegrableOn (fun u : ℝ => G1 ((u : ℂ) + φ * I)) (Iic (-φ)) := by
    refine ((integrableOn_exp_mul_Iic hw (-φ)).const_mul C3).mono'
      ((line_cont hG1.continuous φ).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : u ≤ 0 := le_trans hu (by linarith)
    exact hB3 u φ hu0 (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [saddle_contour hG1 hφ.le hIφ.integrableOn hleft hdec]

theorem K0_minus (Lr : ℝ) {d : ℝ} (hd : d ≠ 0) (n : ℕ) (_hn : n ≠ 0) :
    cexp (((Lr : ℂ) - I * π * d / 2 + Real.log n) / d) =
      -(I * (Real.exp ((Lr + Real.log n) / d) : ℝ)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [show ((Lr : ℂ) - I * π * d / 2 + Real.log n) / d =
      (((Lr + Real.log n) / d : ℝ) : ℂ) + (-(π / 2) : ℝ) * I by push_cast; field_simp; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  push_cast
  ring

theorem rayI_line (f : Phase) (X : ℝ) {d : ℝ} (hd : 0 < d) (Lr : ℝ) (α : ℂ) (σ : ℝ) {n : ℕ}
    (hn : n ≠ 0) {ψ : ℝ} (hψ : |ψ| < π) (L : ℝ) :
    RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n ψ =
      cexp ((α - d * σ) / d * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) *
        (cexp ((α - d * σ) / d * L) *
          ∫ u : ℝ, (F1 d f.lexp f.support
              (fun e => 2 * π * f e * Real.exp (e * L) /
                (Real.exp ((Lr + Real.log n) / d) * Real.exp (1 / d * L)))
              (Real.exp (f.lexp * L)) X (Real.exp ((Lr + Real.log n) / d) * Real.exp (1 / d * L))
              ((α - d * σ) / d) ((u : ℂ) + ψ * I) -
            F2 d (Real.exp ((Lr + Real.log n) / d) * Real.exp (1 / d * L)) ((α - d * σ) / d)
              ((u : ℂ) + ψ * I))) := by
  have hψ' : ψ ∈ Ioc (-π) π := ⟨by linarith [abs_lt.mp hψ], by linarith [abs_lt.mp hψ]⟩
  rw [rayInt_form f X _ α hd σ hn hψ', K0_minus Lr hd.ne' n hn]
  congr 1
  rw [← hline_ray, ← integral_const_mul]
  rw [← integral_add_right_eq_self (μ := volume) _ L]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hη : |((u : ℂ) + ψ * I).im| < π := by simpa using hψ
  have := hK_scaled f X hd.ne' L (Real.exp_pos ((Lr + Real.log n) / d)).ne' ((α - d * σ) / d) hη
  simp only at this ⊢
  rw [show ((u + L : ℝ) : ℂ) + ψ * I = (L : ℂ) + ((u : ℂ) + ψ * I) by push_cast; ring, this]

end Selberg.GapTwo
