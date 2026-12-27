module

public import SelbergOrthogonality.GapTwo.StdTiltUpper

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

theorem diff_setIntegral_bound {F : ℂ → ℝ → ℂ} {U : Set ℂ} (hU : IsOpen U) {E : Set ℝ} (hE : MeasurableSet E)
    {b : ℝ → ℝ} (hb : Integrable b) (hb0 : ∀ t, 0 ≤ b t)
    (hcont : ∀ s∈U, ContinuousOn (F s) E)
    (hdiff : ∀ t∈E, DifferentiableOn ℂ (fun s => F s t) U)
    (hbound : ∀ s∈U, ∀ t∈E, ‖F s t‖ ≤ b t) :
    DifferentiableOn ℂ (fun s => ∫ t in E, F s t) U := by
  simp_rw [← integral_indicator hE]
  refine differentiableOn_integral_of_dominated hU hb ?_ ?_ ?_
  · intro s hs
    exact (aestronglyMeasurable_indicator_iff hE).mpr ((hcont s hs).aestronglyMeasurable hE)
  · intro t
    by_cases ht : t∈E
    · simp only [Set.indicator_of_mem ht]; exact hdiff t ht
    · simp only [Set.indicator_of_notMem ht]; exact differentiableOn_const _
  · intro s hs t
    by_cases ht : t∈E
    · simpa [ht] using hbound s hs t ht
    · simpa [ht] using hb0 t

theorem norm_setIntegral_bound {F : ℝ → ℂ} {E : Set ℝ} (hE : MeasurableSet E) {b : ℝ → ℝ}
    (hb : Integrable b) (hb0 : ∀ t, 0 ≤ b t) (hcont : ContinuousOn F E)
    (hbound : ∀ t∈E, ‖F t‖ ≤ b t) : ‖∫ t in E, F t‖ ≤ ∫ t, b t := by
  have hmeas := hcont.aestronglyMeasurable (μ := volume) hE
  have hF : IntegrableOn F E := hb.integrableOn.mono' hmeas (by
    filter_upwards [ae_restrict_mem hE] with t ht
    exact hbound t ht)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_indicator hE]
  refine integral_mono_of_nonneg ?_ hb ?_
  · filter_upwards [] with t; by_cases ht : t∈E <;> simp [ht]
  · filter_upwards [] with t; by_cases ht : t∈E
    · simpa [ht] using hbound t ht
    · simpa [ht] using hb0 t

def tiltPiece (A : Archimedean) (α V : ℝ) (n : ℕ) (s Δ : ℂ) : ℂ :=
  (∫ t in Iic V, psiW A α Δ n s (wline t)) +
    (1 + (tilt (realTau A α n):ℂ)/I) * ∫ t in Ioi V, psiW A α Δ n s (upLine V (tilt (realTau A α n)) t)

theorem psiW_diff_s (A : Archimedean) (α : ℝ) (n : ℕ) (Δ : ℂ) {w : ℂ} (S : ℝ) (hD :
    ∀ s∈sStrip S, DifferentiableAt ℂ (fun s => PhiK A α s w) s) :
    DifferentiableOn ℂ (fun s => psiW A α Δ n s w) (sStrip S) := by
  intro s hs
  unfold psiW
  exact ((hD s hs).mul_const _).differentiableWithinAt

theorem psiW_diff_delta (A : Archimedean) (α : ℝ) (n : ℕ) (s w : ℂ) :
    Differentiable ℂ (fun Δ => psiW A α Δ n s w) := by unfold psiW; fun_prop

theorem psiW_diff_w (A : Archimedean) (α : ℝ) (n : ℕ) (s Δ : ℂ) {L : ℝ}
    (hD : ∀ w : ℂ, L < w.im → DifferentiableAt ℂ (fun w => PhiK A α s w) w) :
    DifferentiableOn ℂ (psiW A α Δ n s) {w : ℂ | L < w.im} := by
  intro w hw
  unfold psiW
  exact ((hD w hw).mul (by fun_prop)).differentiableWithinAt

theorem tiltPiece_data (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V r K : ℝ, 9 ≤ V ∧ 0 < r ∧ r ≤ π/2 ∧ 0 ≤ K ∧
      ∀ n : ℕ, ε ≤ |realTau A α n| →
        (∀ Δ ∈ Metric.ball (0:ℂ) r, DifferentiableOn ℂ (fun s => tiltPiece A α V n s Δ) (sStrip S)) ∧
        (∀ s∈sStrip S, DifferentiableOn ℂ (tiltPiece A α V n s) (Metric.ball 0 r)) ∧
        (∀ s∈sStrip S, ∀ Δ∈Metric.ball 0 r, ‖tiltPiece A α V n s Δ‖ ≤ K*eN A α n) ∧
        (∀ s∈sStrip S, ∀ Δ∈Metric.ball 0 r, Δ.im < 0 →
          tiltPiece A α V n s Δ = ∫ t : ℝ, Psi A α Δ n s t) := by
  set r := min (ε/16) (π/2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r ≤ ε/16 := min_le_left _ _
  have hrπ : r ≤ π/2 := min_le_right _ _
  obtain ⟨L,hL,hD⟩ := phi_diff_at_s_of_im A hd S α
  obtain ⟨V₁,hV₁,hlo⟩ := tilt_lower_bound A hθ hd hd2 hα S hr0 hrπ
  obtain ⟨V₂,hV₂,hup⟩ := tilt_upper_bound A hθ hd hα S hε hr0 hrε
  obtain ⟨V₃,hV₃,hh⟩ := tilt_horizontal_bound A hθ hd hα S hε hr0 hrε
  set V := max (max V₁ V₂) (max V₃ (L+1)) with hV
  have hV1 : V₁ ≤ V := (le_max_left _ _).trans (le_max_left _ _)
  have hV2 : V₂ ≤ V := (le_max_right _ _).trans (le_max_left _ _)
  have hV3 : V₃ ≤ V := (le_max_left _ _).trans (le_max_right _ _)
  have hVL : L < V := by linarith [(le_max_right V₃ (L+1)).trans (le_max_right (max V₁ V₂) (max V₃ (L+1)))]
  have hV9 := hV₂.trans hV2
  obtain ⟨b₁,hb₁,hb₁0,hb₁bd⟩ := hlo V hV1
  obtain ⟨b₂,hb₂,hb₂0,hb₂bd⟩ := hup V hV2
  obtain ⟨M,B,hM,hB,hhor⟩ := hh V hV3
  set K := (∫ t, b₁ t) + 2 * ∫ t, b₂ t with hK
  have hK0 : 0 ≤ K := add_nonneg (integral_nonneg (f := b₁) hb₁0) (mul_nonneg (by norm_num) (integral_nonneg (f := b₂) hb₂0))
  refine ⟨V,r,K,hV9,hr0,hrπ,hK0,fun n hn => ?_⟩
  have hEn : 0 ≤ eN A α n := (Real.exp_pos _).le
  have hb₁i : Integrable fun t => eN A α n * b₁ t := hb₁.const_mul _
  have hb₂i : Integrable fun t => eN A α n * b₂ t := hb₂.const_mul _
  have hτ : ‖(1:ℂ)+(tilt (realTau A α n):ℂ)/I‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_real,Real.norm_eq_abs,abs_tilt,norm_I,div_one]
    norm_num
  have hcont₁ : ∀ s∈sStrip S, ∀ Δ:ℂ, ContinuousOn (fun t => psiW A α Δ n s (wline t)) (Iic V) := by
    intro s hs Δ
    rw [show (fun t => psiW A α Δ n s (wline t)) = Psi A α Δ n s by funext t; exact psiW_eq _ _ _ _ _ _]
    exact (continuous_psi_t A hd hd2 α Δ n (sStrip_bound hs).2).continuousOn
  have hcont₂ : ∀ s∈sStrip S, ∀ Δ:ℂ, ContinuousOn (fun t => psiW A α Δ n s (upLine V (tilt (realTau A α n)) t)) (Ioi V) := by
    intro s hs Δ
    refine ((psiW_diff_w A α n s Δ (fun w hw => (hD s w (sStrip_bound hs).1 hw).2)).continuousOn.comp
      (continuous_upLine _ _).continuousOn (fun t ht => ?_))
    show L < (upLine V (tilt (realTau A α n)) t).im
    rw [upLine_im]
    exact hVL.trans ht
  have hDeltaNorm : ∀ Δ∈Metric.ball (0:ℂ) r, ‖Δ‖ ≤ r := fun Δ hΔ => by
    simpa [dist_zero_right] using (Metric.mem_ball.mp hΔ).le
  have hlow : ∀ Δ∈Metric.ball (0:ℂ) r, DifferentiableOn ℂ (fun s => ∫ t in Iic V, psiW A α Δ n s (wline t)) (sStrip S) := by
    intro Δ hΔ
    refine diff_setIntegral_bound (isOpen_sStrip S) measurableSet_Iic hb₁i (fun t => mul_nonneg hEn (hb₁0 t))
      (fun s hs => hcont₁ s hs Δ) (fun t _ => psiW_diff_s A α n Δ S fun s hs => ?_)
      (fun s hs t ht => hb₁bd n s Δ t hs (hDeltaNorm Δ hΔ) ht)
    exact differentiableAt_phi A hd hd2 α (sStrip_bound hs).2 t
  have hupp : ∀ Δ∈Metric.ball (0:ℂ) r, DifferentiableOn ℂ (fun s => ∫ t in Ioi V, psiW A α Δ n s (upLine V (tilt (realTau A α n)) t)) (sStrip S) := by
    intro Δ hΔ
    refine diff_setIntegral_bound (isOpen_sStrip S) measurableSet_Ioi hb₂i (fun t => mul_nonneg hEn (hb₂0 t))
      (fun s hs => hcont₂ s hs Δ) (fun t ht => psiW_diff_s A α n Δ S fun s hs => ?_)
      (fun s hs t ht => hb₂bd n s Δ t hs hn (hDeltaNorm Δ hΔ) ht.le)
    apply (hD s _ (sStrip_bound hs).1 ?_).1
    rw [upLine_im]
    exact hVL.trans ht
  have hlowD : ∀ s∈sStrip S, DifferentiableOn ℂ (fun Δ => ∫ t in Iic V, psiW A α Δ n s (wline t)) (Metric.ball 0 r) := by
    intro s hs
    exact diff_setIntegral_bound Metric.isOpen_ball measurableSet_Iic hb₁i (fun t => mul_nonneg hEn (hb₁0 t))
      (fun Δ _ => hcont₁ s hs Δ) (fun t _ => (psiW_diff_delta A α n s (wline t)).differentiableOn)
      (fun Δ hΔ t ht => hb₁bd n s Δ t hs (hDeltaNorm Δ hΔ) ht)
  have huppD : ∀ s∈sStrip S, DifferentiableOn ℂ (fun Δ => ∫ t in Ioi V, psiW A α Δ n s (upLine V (tilt (realTau A α n)) t)) (Metric.ball 0 r) := by
    intro s hs
    exact diff_setIntegral_bound Metric.isOpen_ball measurableSet_Ioi hb₂i (fun t => mul_nonneg hEn (hb₂0 t))
      (fun Δ _ => hcont₂ s hs Δ) (fun t _ => (psiW_diff_delta A α n s _).differentiableOn)
      (fun Δ hΔ t ht => hb₂bd n s Δ t hs hn (hDeltaNorm Δ hΔ) ht.le)
  refine ⟨fun Δ hΔ => (hlow Δ hΔ).add ((hupp Δ hΔ).const_mul _),
    fun s hs => (hlowD s hs).add ((huppD s hs).const_mul _),fun s hs Δ hΔ => ?_,fun s hs Δ hΔ hΔim => ?_⟩
  · have h₁ := norm_setIntegral_bound measurableSet_Iic hb₁i (fun t => mul_nonneg hEn (hb₁0 t))
      (hcont₁ s hs Δ) (fun t ht => hb₁bd n s Δ t hs (hDeltaNorm Δ hΔ) ht)
    have h₂ := norm_setIntegral_bound measurableSet_Ioi hb₂i (fun t => mul_nonneg hEn (hb₂0 t))
      (hcont₂ s hs Δ) (fun t ht => hb₂bd n s Δ t hs hn (hDeltaNorm Δ hΔ) ht.le)
    rw [integral_const_mul] at h₁ h₂
    unfold tiltPiece
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ eN A α n * (∫ t, b₁ t) + 2*(eN A α n*(∫ t, b₂ t)) :=
        add_le_add h₁ (mul_le_mul hτ h₂ (norm_nonneg _) (by norm_num))
      _ = _ := by rw [hK]; ring
  · set F := psiW A α Δ n s
    have hF : DifferentiableOn ℂ F {w : ℂ | L<w.im} := psiW_diff_w A α n s Δ fun w hw => (hD s w (sStrip_bound hs).1 hw).2
    have hU' : IntegrableOn (fun t => F (upLine V (tilt (realTau A α n)) t)) (Ioi V) :=
      hb₂i.integrableOn.mono' ((hcont₂ s hs Δ).aestronglyMeasurable measurableSet_Ioi) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hb₂bd n s Δ t hs hn (hDeltaNorm Δ hΔ) ht.le)
    have hL' : IntegrableOn (fun t => F (wline t)) (Iic V) :=
      hb₁i.integrableOn.mono' ((hcont₁ s hs Δ).aestronglyMeasurable measurableSet_Iic) (by
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        exact hb₁bd n s Δ t hs (hDeltaNorm Δ hΔ) ht)
    have hhor' : ∀ t≥V, ∀ u∈Set.Icc (0:ℝ) 1, ‖F (upLine V (u*tilt (realTau A α n)) t)‖ ≤
          eN A α n * M*(1+|t|)^B * Real.exp (-((-Δ.im)*|t|)) := by
      intro t ht u hu
      rw [abs_of_nonneg (by linarith : 0 ≤ t),show -(-Δ.im*t) = t*Δ.im by ring]
      simpa [abs_of_nonneg (show 0 ≤ t by linarith)] using hhor n s Δ t u hs hn (hDeltaNorm Δ hΔ) ht hu
    have hV' : IntegrableOn (fun t => F (wline t)) (Ioi V) := by
      refine ((std_integrable_poly_exp (B:=B) (c := -Δ.im) (by linarith)).const_mul (eN A α n*M)).integrableOn.mono'
        ((show Continuous (fun t => F (wline t)) from by
          rw [show (fun t => F (wline t)) = Psi A α Δ n s by funext t; exact psiW_eq _ _ _ _ _ _]
          exact continuous_psi_t A hd hd2 α Δ n (sStrip_bound hs).2).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [zero_mul,upLine,wline,mul_assoc] using hhor' t ht.le 0 (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    have hTail : ∀ η : ℝ, 0<η → ∀ᶠ t : ℝ in atTop, ∀ u∈Set.Icc (0:ℝ) 1,
        (t-V)*‖F (upLine V (u*tilt (realTau A α n)) t)‖ ≤ η := by
      intro η hη
      obtain ⟨C,hC,hCbd⟩ := poly_le_exp (B:=B+1) (c := -Δ.im/2) (by linarith)
      have hlim : Tendsto (fun t : ℝ => (eN A α n*M*C) * Real.exp (Δ.im/2*t)) atTop (𝓝 0) := by
        have ht := Real.tendsto_exp_atBot.comp ((tendsto_id (α:=ℝ)).const_mul_atTop_of_neg (by linarith : Δ.im/2<0))
        simpa using ht.const_mul (eN A α n*M*C)
      filter_upwards [eventually_ge_atTop V,hlim.eventually (gt_mem_nhds hη)] with t ht htlim u hu
      have h₀ : 0≤t := by linarith
      have hbig := hhor' t ht u hu
      rw [abs_of_nonneg h₀] at hbig
      have hP : (t-V)*(1+t)^B ≤ (1+t)^(B+1) := by
        rw [Real.rpow_add (by positivity),Real.rpow_one]
        calc _ ≤ (1+t)*(1+t)^B := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      calc _ ≤ (t-V)*(eN A α n*M*(1+t)^B*Real.exp (-(-Δ.im*t))) := mul_le_mul_of_nonneg_left hbig (by linarith)
        _ ≤ (eN A α n*M)*(1+t)^(B+1)*Real.exp (-(-Δ.im*t)) := by nlinarith [mul_le_mul_of_nonneg_right hP (show 0≤(eN A α n*M)*Real.exp (-(-Δ.im*t)) by positivity)]
        _ ≤ (eN A α n*M)*(C*Real.exp (-Δ.im/2*t))*Real.exp (-(-Δ.im*t)) := by gcongr; exact hCbd t h₀
        _ = _ := by
          rw [show eN A α n*M*(C*Real.exp (-Δ.im/2*t))*Real.exp (-(-Δ.im*t)) = eN A α n*M*C*(Real.exp (-Δ.im/2*t)*Real.exp (-(-Δ.im*t))) by ring,← Real.exp_add]
          congr 1
          ring_nf
        _ ≤ η := htlim.le
    have hDef := upper_deform hVL (le_of_eq (abs_tilt (realTau A α n))) hF hV' hU' hTail
    have hInt : Integrable (fun t => F (wline t)) := by
      rw [← integrableOn_univ,← Set.Iic_union_Ioi]
      exact hL'.union hV'
    have hp := integral_add_compl (s := Iic V) measurableSet_Iic hInt
    rw [compl_Iic] at hp
    unfold tiltPiece
    rw [← hDef,hp]
    exact integral_congr_ae (Eventually.of_forall fun t => psiW_eq A α Δ n s t)

end Selberg.GapTwo.Std
