module

public import SelbergOrthogonality.GapTwo.Smooth
public import SelbergOrthogonality.GapTwo.GammaMB

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

def LamR (Lm : ℂ) (n : ℕ) (ψ ρ : ℝ) : ℂ := Lm + Real.log n + Real.log ρ + ψ * I

theorem exp_mul_LamR (Lm : ℂ) {n : ℕ} (hn : n ≠ 0) (ψ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    cexp (w * Lm) * (n : ℂ) ^ w * cexp (ψ * I * w) * (ρ : ℂ) ^ w = cexp (w * LamR Lm n ψ ρ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [Complex.cpow_def_of_ne_zero hn', Complex.cpow_def_of_ne_zero hρ']
  rw [show Complex.log (n : ℂ) = (Real.log n : ℂ) by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]]
  rw [show Complex.log (ρ : ℂ) = (Real.log ρ : ℂ) by rw [Complex.ofReal_log hρ.le]]
  simp only [← Complex.exp_add]
  congr 1
  unfold LamR
  ring

theorem norm_exp_LamR (Lm : ℂ) (n : ℕ) (ψ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (c v : ℝ) :
    ‖cexp ((c + v * I) * LamR Lm n ψ ρ)‖ =
      Real.exp (c * (Lm.re + Real.log n)) * ρ ^ c * Real.exp (-(v * (Lm.im + ψ))) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hρ, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold LamR
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im]
  ring

theorem gamma_line_eq (d σ c : ℝ) (α : ℂ) (v : ℝ) :
    α - d * (σ + (c + v * I)) = ((α.re - d * σ - d * c : ℝ) : ℂ) + ((α.im - d * v : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp; ring
  · simp

theorem gamma_line_continuous {d σ c : ℝ} {α : ℂ} (hσ₀ : 0 < α.re - d * σ - d * c) :
    Continuous fun v : ℝ => Complex.Gamma (α - d * (σ + (c + v * I))) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt.comp
    (f := fun v : ℝ => α - d * (σ + (c + v * I))) (by fun_prop)
  have := congrArg Complex.re hm
  rw [gamma_line_eq] at this
  simp at this
  linarith [show (0:ℝ) ≤ m by positivity]

theorem gamma_weight_integrable {d : ℝ} (hd : 0 < d) {σ c : ℝ} {α : ℂ}
    (hσ₀ : 0 < α.re - d * σ - d * c) {B : ℝ} (hB : |B| < d * (π / 2)) :
    Integrable fun v : ℝ => ‖Complex.Gamma (α - d * (σ + (c + v * I)))‖ * Real.exp (-(v * B)) := by
  set σ₀ := α.re - d * σ - d * c
  set u : ℂ := cexp ((B / d : ℝ) * I)
  have hbd : |B / d| < π / 2 := by
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith
  have hu : 0 < u.re := by
    rw [Complex.exp_ofReal_mul_I_re]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> · rw [abs_lt] at hbd; linarith [hbd.1, hbd.2]
  have hvi := Selberg.DegreeOne.verticalIntegrable_gamma_cpow hu hσ₀
  unfold Complex.VerticalIntegrable at hvi
  have hlog : Complex.log u = (B / d : ℝ) * I := by
    rw [Complex.log_exp] <;> simp <;> · rw [abs_lt] at hbd; linarith [hbd.1, hbd.2, Real.pi_pos]
  have hnorm : ∀ t : ℝ, ‖Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I))‖ =
      ‖Complex.Gamma (σ₀ + t * I)‖ * Real.exp (t * (B / d)) := by
    intro t
    rw [norm_mul, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog, Complex.norm_exp]
    congr 2
    simp
    ring
  have h1 := (hvi.norm.comp_sub_left α.im).comp_mul_left' hd.ne'
  refine (h1.const_mul (Real.exp (-(α.im * B / d)))).congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [hnorm, gamma_line_eq]
  rw [show Real.exp (-(v * B)) = Real.exp (-(α.im * B / d)) * Real.exp ((α.im - d * v) * (B / d)) by
    rw [← Real.exp_add]; congr 1; field_simp; ring]
  ring

theorem main_to_ray {d : ℝ} (hd : 0 < d) {f : Phase} {dd : ℝ} (hf : f.Good dd) {X : ℝ}
    (hX : 0 < X) {c : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) {σ : ℝ} {Lm α : ℂ}
    (hσ₀ : 0 < α.re - d * σ - d * c) {ψ : ℝ} (hψ : |ψ| ≤ psiX f X)
    (hΛ : |Lm.im + ψ| < d * (π / 2)) {n : ℕ} (hn : n ≠ 0) :
    ∫ v : ℝ, cexp ((σ + (c + v * I)) * Lm) * Complex.Gamma (α - d * (σ + (c + v * I))) *
        (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I) =
      (2 * π / d) * ((n : ℂ) ^ ((σ : ℂ) - 1) * cexp (σ * Lm)) *
        ∫ ρ : ℝ in Ioi 0, (EC f X (ρ * cexp (ψ * I)) - 1) * (ρ : ℂ)⁻¹ *
          (cexp ((α - d * σ) * LamR Lm n ψ ρ / d) * cexp (-cexp (LamR Lm n ψ ρ / d))) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  set K : ℂ := (n : ℂ) ^ ((σ : ℂ) - 1) * cexp (σ * Lm)
  set H : ℝ → ℂ := fun ρ => (EC f X (ρ * cexp (ψ * I)) - 1) * (ρ : ℂ)⁻¹
  set G : ℝ → ℝ → ℂ := fun v ρ =>
    Complex.Gamma (α - d * (σ + (c + v * I))) * cexp ((c + v * I) * LamR Lm n ψ ρ) * H ρ
  have hw : ∀ v : ℝ, -f.lowexp < ((c : ℂ) + v * I).re := fun v => by simpa using hc
  have hw' : ∀ v : ℝ, ((c : ℂ) + v * I).re < 0 := fun v => by simpa using hc'
  have stepA : ∀ v : ℝ, cexp ((σ + (c + v * I)) * Lm) * Complex.Gamma (α - d * (σ + (c + v * I))) *
      (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I) =
      K * ∫ ρ : ℝ in Ioi 0, G v ρ := by
    intro v
    set w : ℂ := c + v * I
    have hrot := MX_rotate hf hX hψ (hw v) (hw' v)
    rw [hrot]
    rw [show K * ∫ ρ : ℝ in Ioi 0, G v ρ = ∫ ρ : ℝ in Ioi 0, K * G v ρ from
      (MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0:ℝ))) K _).symm]
    rw [show cexp ((σ + w) * Lm) * Complex.Gamma (α - d * (σ + w)) * (n : ℂ) ^ ((σ : ℂ) + w - 1) *
        (cexp (ψ * I * w) * ∫ ρ : ℝ in Ioi 0, (EC f X (ρ * cexp (ψ * I)) - 1) * (ρ : ℂ) ^ (w - 1)) =
        ∫ ρ : ℝ in Ioi 0, cexp ((σ + w) * Lm) * Complex.Gamma (α - d * (σ + w)) *
          (n : ℂ) ^ ((σ : ℂ) + w - 1) * cexp (ψ * I * w) *
          ((EC f X (ρ * cexp (ψ * I)) - 1) * (ρ : ℂ) ^ (w - 1)) by
      rw [← MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0:ℝ))),
        ← MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0:ℝ)))]
      congr 1
      funext ρ
      ring]
    have e1 : cexp ((σ + w) * Lm) = cexp (σ * Lm) * cexp (w * Lm) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : (n : ℂ) ^ ((σ : ℂ) + w - 1) = (n : ℂ) ^ ((σ : ℂ) - 1) * (n : ℂ) ^ w := by
      rw [← Complex.cpow_add _ _ hn']; ring_nf
    simp_rw [e1, e2]
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0:ℝ))) fun ρ hρ => ?_
    have hρ0 : (0:ℝ) < ρ := hρ
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    have e3 : (ρ : ℂ) ^ (w - 1) = (ρ : ℂ) ^ w * (ρ : ℂ)⁻¹ := by
      rw [Complex.cpow_sub _ _ hρ', Complex.cpow_one, div_eq_mul_inv]
    have e4 := exp_mul_LamR Lm hn ψ hρ0 w
    simp only [G, H, K]
    rw [e3, ← e4]
    ring
  simp_rw [stepA]
  rw [integral_const_mul]
  have hP := gamma_weight_integrable hd hσ₀ (B := Lm.im + ψ) hΛ
  have hQ : IntegrableOn (fun ρ : ℝ => ‖EC f X (ρ * cexp (ψ * I)) - 1‖ * ρ ^ (c - 1))
      (Ioi (0:ℝ)) := by
    have h0 : IntegrableOn (fun ρ : ℝ => ‖(ρ : ℂ) ^ ((c : ℂ) - 1) •
        (EC f X (ρ * cexp (ψ * I)) - 1)‖) (Ioi (0:ℝ)) :=
      (ray_mconv hf hX hψ (w := c) (by simpa using hc) (by simpa using hc')).norm
    refine h0.congr_fun (fun ρ hρ => ?_) measurableSet_Ioi
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hρ, mul_comm]
    simp
  have hnormG : ∀ v ρ : ℝ, 0 < ρ → ‖G v ρ‖ =
      Real.exp (c * (Lm.re + Real.log n)) *
        ((‖Complex.Gamma (α - d * (σ + (c + v * I)))‖ * Real.exp (-(v * (Lm.im + ψ)))) *
          (‖EC f X (ρ * cexp (ψ * I)) - 1‖ * ρ ^ (c - 1))) := by
    intro v ρ hρ
    simp only [G, H]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_LamR Lm n ψ hρ, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ, Real.rpow_sub_one hρ.ne']
    field_simp
  have e : (volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ))) =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi 0) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      (((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
    rintro ⟨v, ρ⟩ ⟨-, hρ⟩
    have hρ0 : (0 : ℝ) < ρ := hρ
    have hψ1 : |ψ| ≤ 1 := hψ.trans (psiX_le_one f X)
    have h1 : ContinuousAt (fun p : ℝ × ℝ => Complex.Gamma (α - d * (σ + (c + p.1 * I))))
        (v, ρ) := (gamma_line_continuous hσ₀).continuousAt.comp continuous_fst.continuousAt
    have h2 : ContinuousAt (fun p : ℝ × ℝ => cexp ((c + p.1 * I) * LamR Lm n ψ p.2)) (v, ρ) := by
      unfold LamR
      have hl : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) (v, ρ) :=
        ContinuousAt.comp (g := Real.log) (f := Prod.snd) (x := (v, ρ))
          (Real.continuousAt_log hρ0.ne') continuous_snd.continuousAt
      have ha : ContinuousAt (fun p : ℝ × ℝ => (c : ℂ) + (p.1 : ℂ) * I) (v, ρ) := by fun_prop
      have hb : ContinuousAt (fun p : ℝ × ℝ => Lm + (Real.log n : ℂ) + (Real.log p.2 : ℂ) + ψ * I)
          (v, ρ) := by
        have := Complex.continuous_ofReal.continuousAt.comp hl
        exact ((continuousAt_const.add continuousAt_const).add this).add continuousAt_const
      exact (ha.mul hb).cexp
    have h3 : ContinuousAt (fun p : ℝ × ℝ => H p.2) (v, ρ) := by
      have hd3 := EC_differentiableAt f X (ray_mem_slitPlane hρ0 hψ1)
      refine ContinuousAt.mul ?_ ?_
      · exact ContinuousAt.comp (g := fun z => EC f X z - 1)
          (f := fun p : ℝ × ℝ => (p.2 : ℂ) * cexp (ψ * I)) (x := (v, ρ))
          ((hd3.sub_const 1).continuousAt)
          (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).continuousAt)
      · refine ((Complex.continuous_ofReal.comp continuous_snd).continuousAt (x := (v, ρ))).inv₀ ?_
        simp only [Function.comp_apply]
        exact_mod_cast hρ0.ne'
    exact ((h1.mul h2).mul h3).continuousWithinAt
  have hPQ := (hP.mul_prod hQ).const_mul (Real.exp (c * (Lm.re + Real.log n)))
  rw [e] at hPQ
  have hG' : Integrable (Function.uncurry G)
      (((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi 0)) := by
    refine hPQ.mono' hmeas ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr
      (Eventually.of_forall fun p hp => ?_))
    obtain ⟨v, ρ⟩ := p
    have hρ0 : (0:ℝ) < ρ := hp.2
    simp only [Function.uncurry_apply_pair]
    rw [hnormG v ρ hρ0]
  have hG : Integrable (Function.uncurry G)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [e]; exact hG'
  rw [integral_integral_swap hG]
  have hinner : ∀ ρ : ℝ, ∫ v : ℝ, G v ρ = H ρ * ((2 * π / d) *
      cexp ((α - d * σ) * LamR Lm n ψ ρ / d) * cexp (-cexp (LamR Lm n ψ ρ / d))) := by
    intro ρ
    have him : |(LamR Lm n ψ ρ).im| < d * (π / 2) := by
      unfold LamR
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, add_zero]
      exact hΛ
    rw [← inner_eval hd him hσ₀, ← integral_const_mul]
    congr 1
    funext v
    simp only [G]
    ring
  simp_rw [hinner]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Ioi (a := (0:ℝ))) fun ρ _ => ?_
  simp only [H]
  ring

end Selberg.GapTwo
