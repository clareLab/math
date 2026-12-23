module

public import SelbergOrthogonality.GapTwo.GaussN
public import SelbergOrthogonality.GapTwo.XMain
public import SelbergOrthogonality.GapTwo.ImBounds

@[expose] public section

noncomputable section
open Real Complex Filter Topology MeasureTheory Set
open scoped Interval

namespace Selberg.GapTwo

variable {d Lr : ℝ} {f : Phase}

def rr (d Lr : ℝ) (f : Phase) (ξ : ℝ) : ℝ := Lam d Lr f ξ ^ (-(2 / 5 : ℝ))

def Yv (d Lr : ℝ) (f : Phase) (ξ : ℝ) : ℝ := Real.exp (f.lexp * Lsd d Lr f ξ)

theorem tendsto_rr (hd : 1 < d) (hf : f.Good d) : Tendsto (rr d Lr f) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2 / 5)).comp (tendsto_Lam hd hf)

theorem tendsto_Lsd (hd : 1 < d) (hf : f.Good d) : Tendsto (Lsd d Lr f) atTop atTop := by
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq (by linarith) hf
  have hlow : Tendsto (fun ξ : ℝ => Real.exp (-Lr) * (C₀ d (Real.exp (-Lr)) f / 2) *
      ξ ^ (1 / (d * f.lexp - 1))) atTop atTop :=
    (tendsto_rpow_atTop (div_pos one_pos (by linarith))).const_mul_atTop
      (by positivity)
  have hy : Tendsto (fun ξ => Real.exp (-Lr) * critPt d (Real.exp (-Lr)) f ξ / ξ) atTop atTop :=
    tendsto_atTop_mono' atTop ((ev_x0 hq hd hf).mono fun ξ h => h.2.2.2) hlow
  exact Real.tendsto_log_atTop.comp hy

theorem cos_ge_half {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  have := Real.pi_gt_three
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) (by linarith)

theorem exp_ge_half {x : ℝ} (hx : -(1 / 2) ≤ x) : 1 / 2 ≤ Real.exp x := by
  have := Real.add_one_le_exp x
  linarith

theorem ev_diag (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) :
    ∀ᶠ ξ in atTop, rr d Lr f ξ ≤ 1 ∧ f.lexp * rr d Lr f ξ ≤ 1 / 2 ∧ 6 ≤ Yv d Lr f ξ ∧
      ∀ t : ℝ, |t| ≤ rr d Lr f ξ → 0 ≤ (Psi d f.support (bsd d Lr f ξ) ((1 - I) * t)).im := by
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  set q := Real.exp (-Lr) with hqdef
  set S := f.support
  have hκ := hf.lexp_pos
  set B : ℝ := 1 / (d * f.lexp) + 1
  set Mb : ℝ := |1 / d| ^ 3 * Real.exp (|1 / d| * 2) + ∑ e ∈ S, B * (|e| ^ 3 * Real.exp (|e| * 2))
  have hd0 : 0 < d := by linarith
  have hB : 0 ≤ B := by positivity
  have hMb : 0 ≤ Mb := by positivity
  set a₀ : ℝ := aInf d f / 2
  have ha₀ : 0 < a₀ := by have := aInf_pos hd hf; positivity
  set ρ : ℝ := min (min 1 (a₀ / (8 * (Mb + 1)))) (1 / (2 * f.lexp))
  have hρ : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hlim := (hasExp_aCrit hq hd hf).2
  have ha : ∀ᶠ ξ in atTop, a₀ ≤ aCrit d q f ξ :=
    hlim.eventually (eventually_ge_nhds (by have := aInf_pos hd hf; show aInf d f / 2 < aInf d f; linarith))
  have hY : ∀ᶠ ξ in atTop, 6 ≤ Yv d Lr f ξ := by
    have : Tendsto (Yv d Lr f) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_Lsd hd hf).const_mul_atTop hκ)
    exact this.eventually_ge_atTop 6
  filter_upwards [ev_bsd hd hf Lr, crit_sum hq hd hf, ev_bc_bound hd hf q hq, ha, hY,
    (tendsto_rr hd hf).eventually (Iic_mem_nhds hρ)] with ξ hb hsum hBnd haξ hYξ hr
  have hr' : rr d Lr f ξ ≤ ρ := hr
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ a₀ / (8 * (Mb + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hρk : ρ ≤ 1 / (2 * f.lexp) := min_le_right _ _
  refine ⟨hr'.trans hρ1, ?_, hYξ, fun t ht => ?_⟩
  · calc f.lexp * rr d Lr f ξ ≤ f.lexp * (1 / (2 * f.lexp)) := by gcongr; exact hr'.trans hρk
      _ = 1 / 2 := by field_simp
  set b := bsd d Lr f ξ
  have hBb : ∀ e ∈ S, |b e| ≤ B := fun e he => by rw [hb]; exact hBnd e he
  have h1 : Dk d S b 1 = 0 := by
    unfold Dk
    rw [hb]
    simp only [pow_one]
    rw [← hsum.1]
    simp only [mul_comm, sub_self, S, q]
  have h2 : Dk d S b 2 = -aCrit d q f ξ := by
    unfold Dk aCrit
    rw [hb]
    ring
  have htt : |t| ≤ 1 := ht.trans (hr'.trans hρ1)
  have hI := ImD_bound d S b h1 h2 htt
  have hMt : Mtay d S b (2 * 1) ≤ Mb := Mtay_le hBb (by norm_num)
  have hta : |t| ≤ a₀ / (8 * (Mb + 1)) := ht.trans (hr'.trans hρa)
  have hk : 8 * Mtay d S b (2 * 1) * |t| ≤ aCrit d q f ξ := by
    have e1 : 8 * Mtay d S b (2 * 1) * |t| ≤ 8 * Mb * |t| := by
      gcongr
    have e2 : 8 * Mb * |t| ≤ 8 * Mb * (a₀ / (8 * (Mb + 1))) := by gcongr
    have e3 : 8 * Mb * (a₀ / (8 * (Mb + 1))) ≤ a₀ := by
      rw [show 8 * Mb * (a₀ / (8 * (Mb + 1))) = a₀ * (Mb / (Mb + 1)) by field_simp]
      calc a₀ * (Mb / (Mb + 1)) ≤ a₀ * 1 := by
            gcongr; exact (div_le_one (by linarith)).2 (by linarith)
        _ = a₀ := mul_one _
    linarith
  have hpos : 0 ≤ aCrit d q f ξ * t ^ 2 - 8 * Mtay d S b (2 * 1) * |t| ^ 3 := by
    have : aCrit d q f ξ * t ^ 2 - 8 * Mtay d S b (2 * 1) * |t| ^ 3 =
        |t| ^ 2 * (aCrit d q f ξ - 8 * Mtay d S b (2 * 1) * |t|) := by
      rw [← sq_abs t]; ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem norm_G_le {d Λ : ℝ} {S : Finset ℝ} {b : ℝ → ℝ} (w : ℂ) {t : ℝ} (hΛ : 0 ≤ Λ)
    (hIm : 0 ≤ (Psi d S b ((1 - I) * t)).im) (ht : |t| ≤ 1) :
    ‖cexp (I * Λ * Psi d S b ((1 - I) * t) + w * ((1 - I) * t))‖ ≤ Real.exp (2 * ‖w‖) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (I * (Λ : ℂ) * Psi d S b ((1 - I) * t)).re = -(Λ * (Psi d S b ((1 - I) * t)).im) := by
    simp [Complex.mul_re]
  rw [Complex.add_re, hre]
  have h1 : (w * ((1 - I) * t)).re ≤ ‖w‖ * (2 * |t|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_diag t) (norm_nonneg _)
  have h2 : ‖w‖ * (2 * |t|) ≤ ‖w‖ * 2 := by
    gcongr; linarith
  have h3 : 0 ≤ Λ * (Psi d S b ((1 - I) * t)).im := mul_nonneg hΛ hIm
  linarith

theorem norm_kerX_le {κ Y X t : ℝ} (hY : 0 ≤ Y) (hX : 0 < X) (h : |κ * t| ≤ 1 / 2) :
    ‖cexp (-((Y : ℂ) * cexp (κ * ((1 - I) * t))) / X)‖ ≤ Real.exp (-(Y / (6 * X))) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (-((Y : ℂ) * cexp (κ * ((1 - I) * t))) / X).re =
      -(Y * (Real.exp (κ * t) * Real.cos (κ * t))) / X := by
    rw [Complex.div_ofReal_re, Complex.neg_re, At_re]
  rw [hre]
  have hc := cos_ge_half (show |κ * t| ≤ 1 by linarith)
  have he := exp_ge_half (show -(1 / 2) ≤ κ * t from (abs_le.1 h).1)
  have hp : 1 / 6 ≤ Real.exp (κ * t) * Real.cos (κ * t) := by nlinarith
  have key : Y / (6 * X) ≤ Y * (Real.exp (κ * t) * Real.cos (κ * t)) / X := by
    rw [div_le_div_iff₀ (by positivity) hX]
    have h6 : 1 ≤ 6 * (Real.exp (κ * t) * Real.cos (κ * t)) := by linarith
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hY hX.le)
    linarith
  rw [neg_div]
  linarith

theorem ev_Eterm_bound (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w : ℂ) :
    ∀ᶠ ξ in atTop, ∀ X : ℝ, 0 < X →
      ‖Eterm d Lr f X w ξ‖ ≤ 4 * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / (6 * X))) := by
  have hκ := hf.lexp_pos
  filter_upwards [ev_diag hd hf Lr] with ξ ⟨hr1, hκr, hY6, hIm⟩ X hX
  have hr0 : 0 ≤ rr d Lr f ξ := by unfold rr; have := Lam_pos d Lr f ξ; positivity
  have hb : ∀ t ∈ Ι (-(rr d Lr f ξ)) (rr d Lr f ξ),
      ‖F1 d f.lexp f.support (bsd d Lr f ξ) (Yv d Lr f ξ) X (Lam d Lr f ξ) w ((1 - I) * t) * (1 - I)‖ ≤
        2 * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / (6 * X))) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have hta : |t| ≤ rr d Lr f ξ := abs_le.2 ⟨ht.1.le, ht.2⟩
    have hkt : |f.lexp * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hκ]
      calc f.lexp * |t| ≤ f.lexp * rr d Lr f ξ := by gcongr
        _ ≤ 1 / 2 := hκr
    rw [F1_split, norm_mul, norm_mul]
    have hγ : ‖(1 : ℂ) - I‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      norm_num
    have e1 := norm_kerX_le (Y := Yv d Lr f ξ) (by unfold Yv; positivity) hX hkt
    have e2 := norm_G_le (d := d) (S := f.support) (b := bsd d Lr f ξ) w
      (Lam_pos d Lr f ξ).le (hIm t hta) (hta.trans hr1)
    calc ‖cexp (-((Yv d Lr f ξ : ℂ) * cexp (f.lexp * ((1 - I) * t))) / X)‖ *
          ‖cexp (I * (Lam d Lr f ξ) * Psi d f.support (bsd d Lr f ξ) ((1 - I) * t) +
            w * ((1 - I) * t))‖ * ‖(1 : ℂ) - I‖
        ≤ Real.exp (-(Yv d Lr f ξ / (6 * X))) * Real.exp (2 * ‖w‖) * 2 := by gcongr
      _ = 2 * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / (6 * X))) := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |rr d Lr f ξ - -rr d Lr f ξ| ≤ 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖Eterm d Lr f X w ξ‖ ≤ 2 * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / (6 * X))) *
        |rr d Lr f ξ - -rr d Lr f ξ| := this
    _ ≤ 2 * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / (6 * X))) * 2 := by gcongr
    _ = _ := by ring

theorem Elow_bound (B : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℂ, u.re ≤ B → ∀ A : ℂ, 1 ≤ A.re →
    ‖Elow u A‖ ≤ M * Real.exp (-(A.re / 2)) := by
  obtain ⟨M, hM0, hM⟩ := xker_low_le (B := B) one_pos
  refine ⟨M, hM0, fun u hu A hA => ?_⟩
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
    (f := fun X : ℝ => (X : ℂ) ^ (-u - 1) * cexp (-A / X)) (by simp) (hM u hu A hA)
  rw [Elow]
  refine this.trans (le_of_eq ?_)
  simp

def Etail (d Lr : ℝ) (f : Phase) (w : ℂ) (ξ : ℝ) (u : ℂ) : ℂ :=
  ∫ t in (-(rr d Lr f ξ))..(rr d Lr f ξ),
    Elow u (Yv d Lr f ξ * cexp (f.lexp * ((1 - I) * t))) *
      (cexp (I * Lam d Lr f ξ * Psi d f.support (bsd d Lr f ξ) ((1 - I) * t) + w * ((1 - I) * t)) *
        (1 - I))

theorem ev_Etail_bound (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w : ℂ) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ξ in atTop, ∀ u : ℂ, u.re ≤ B →
      ‖Etail d Lr f w ξ u‖ ≤ M * Real.exp (-(Yv d Lr f ξ / 12)) := by
  have hκ := hf.lexp_pos
  obtain ⟨M, hM0, hM⟩ := Elow_bound B
  refine ⟨4 * M * Real.exp (2 * ‖w‖), by positivity, ?_⟩
  filter_upwards [ev_diag hd hf Lr] with ξ ⟨hr1, hκr, hY6, hIm⟩ u hu
  have hr0 : 0 ≤ rr d Lr f ξ := by unfold rr; have := Lam_pos d Lr f ξ; positivity
  have hb : ∀ t ∈ Ι (-(rr d Lr f ξ)) (rr d Lr f ξ),
      ‖Elow u (Yv d Lr f ξ * cexp (f.lexp * ((1 - I) * t))) *
        (cexp (I * Lam d Lr f ξ * Psi d f.support (bsd d Lr f ξ) ((1 - I) * t) + w * ((1 - I) * t)) *
          (1 - I))‖ ≤ 2 * M * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / 12)) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have hta : |t| ≤ rr d Lr f ξ := abs_le.2 ⟨ht.1.le, ht.2⟩
    have hkt : |f.lexp * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hκ]
      calc f.lexp * |t| ≤ f.lexp * rr d Lr f ξ := by gcongr
        _ ≤ 1 / 2 := hκr
    have hre : Yv d Lr f ξ / 6 ≤ ((Yv d Lr f ξ : ℂ) * cexp (f.lexp * ((1 - I) * t))).re := by
      rw [At_re]
      have hc := cos_ge_half (show |f.lexp * t| ≤ 1 by linarith)
      have he := exp_ge_half (show -(1 / 2) ≤ f.lexp * t from (abs_le.1 hkt).1)
      have hp : 1 / 6 ≤ Real.exp (f.lexp * t) * Real.cos (f.lexp * t) := by nlinarith
      have hY0 : 0 ≤ Yv d Lr f ξ := by linarith
      nlinarith
    have hE := hM u hu _ (by linarith)
    have hE' : ‖Elow u (Yv d Lr f ξ * cexp (f.lexp * ((1 - I) * t)))‖ ≤
        M * Real.exp (-(Yv d Lr f ξ / 12)) := by
      refine hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0)
      linarith
    have hγ : ‖(1 : ℂ) - I‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      norm_num
    have e2 := norm_G_le (d := d) (S := f.support) (b := bsd d Lr f ξ) w
      (Lam_pos d Lr f ξ).le (hIm t hta) (hta.trans hr1)
    rw [norm_mul, norm_mul]
    calc _ ≤ M * Real.exp (-(Yv d Lr f ξ / 12)) * (Real.exp (2 * ‖w‖) * 2) := by gcongr
      _ = _ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |rr d Lr f ξ - -rr d Lr f ξ| ≤ 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  unfold Etail
  calc _ ≤ 2 * M * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / 12)) *
        |rr d Lr f ξ - -rr d Lr f ξ| := this
    _ ≤ 2 * M * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f ξ / 12)) * 2 := by gcongr
    _ = _ := by ring

theorem ev_xm_Eterm (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w : ℂ) :
    ∀ᶠ ξ in atTop, ∀ u : ℂ, 0 < u.re →
      ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Eterm d Lr f X w ξ =
        Complex.Gamma u * cexp (-u * (f.lexp * Lsd d Lr f ξ)) * Gn d Lr f ξ (w - f.lexp * u) -
          Etail d Lr f w ξ u := by
  have hκ := hf.lexp_pos
  filter_upwards [ev_diag hd hf Lr] with ξ ⟨hr1, hκr, hY6, hIm⟩ u hu
  have hr0 : 0 ≤ rr d Lr f ξ := by unfold rr; have := Lam_pos d Lr f ξ; positivity
  have hκr' : |f.lexp| * rr d Lr f ξ ≤ 1 := by rw [abs_of_pos hκ]; linarith
  obtain ⟨h1, h2, -⟩ := xm_F1 (d := d) (κ := f.lexp) f.support (bsd d Lr f ξ) (Y := Yv d Lr f ξ)
    (Λ := Lam d Lr f ξ) w (Real.exp_pos _) hr0 hκr' hu
  set G : ℝ → ℂ := fun t => cexp (I * Lam d Lr f ξ * Psi d f.support (bsd d Lr f ξ) ((1 - I) * t) +
    w * ((1 - I) * t)) * (1 - I) with hGdef
  have hP : Continuous fun t : ℝ => Complex.Gamma u *
      cexp (-u * ((Real.log (Yv d Lr f ξ) : ℂ) + f.lexp * ((1 - I) * t))) * G t := by
    have := (Psi_differentiable d f.support (bsd d Lr f ξ)).continuous
    rw [hGdef]; fun_prop
  have hPi : IntervalIntegrable (fun t : ℝ => Complex.Gamma u *
      cexp (-u * ((Real.log (Yv d Lr f ξ) : ℂ) + f.lexp * ((1 - I) * t))) * G t) volume
      (-(rr d Lr f ξ)) (rr d Lr f ξ) := hP.intervalIntegrable _ _
  have hEi : IntervalIntegrable (fun t : ℝ => Elow u (Yv d Lr f ξ * cexp (f.lexp * ((1 - I) * t))) *
      G t) volume (-(rr d Lr f ξ)) (rr d Lr f ξ) := by
    refine (hPi.sub h2).congr ?_
    intro t _
    simp only [hGdef]
    ring
  have hlogY : Real.log (Yv d Lr f ξ) = f.lexp * Lsd d Lr f ξ := by unfold Yv; rw [Real.log_exp]
  have hpt : ∀ t : ℝ, Complex.Gamma u *
      cexp (-u * ((Real.log (Yv d Lr f ξ) : ℂ) + f.lexp * ((1 - I) * t))) * G t =
      Complex.Gamma u * cexp (-u * (f.lexp * Lsd d Lr f ξ)) *
        (cexp (I * Lam d Lr f ξ * Psi d f.support (bsd d Lr f ξ) ((1 - I) * t) +
          (w - f.lexp * u) * ((1 - I) * t)) * (1 - I)) := by
    intro t
    simp only [hGdef]
    rw [hlogY]
    have e1 : -u * (((f.lexp * Lsd d Lr f ξ : ℝ) : ℂ) + f.lexp * ((1 - I) * t)) =
        -u * (f.lexp * Lsd d Lr f ξ) + -u * (f.lexp * ((1 - I) * t)) := by push_cast; ring
    have e2 : I * Lam d Lr f ξ * Psi d f.support (bsd d Lr f ξ) ((1 - I) * t) +
        (w - f.lexp * u) * ((1 - I) * t) = -u * (f.lexp * ((1 - I) * t)) +
          (I * Lam d Lr f ξ * Psi d f.support (bsd d Lr f ξ) ((1 - I) * t) + w * ((1 - I) * t)) := by
      ring
    rw [e1, e2, Complex.exp_add (-u * (f.lexp * Lsd d Lr f ξ)),
      Complex.exp_add (-u * (f.lexp * ((1 - I) * t)))]
    ring
  calc ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Eterm d Lr f X w ξ
      = ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * ∫ t in (-(rr d Lr f ξ))..(rr d Lr f ξ),
          F1 d f.lexp f.support (bsd d Lr f ξ) (Yv d Lr f ξ) X (Lam d Lr f ξ) w ((1 - I) * t) *
            (1 - I) := rfl
    _ = _ := h1
    _ = (∫ t in (-(rr d Lr f ξ))..(rr d Lr f ξ), Complex.Gamma u *
          cexp (-u * ((Real.log (Yv d Lr f ξ) : ℂ) + f.lexp * ((1 - I) * t))) * G t) -
        ∫ t in (-(rr d Lr f ξ))..(rr d Lr f ξ),
          Elow u (Yv d Lr f ξ * cexp (f.lexp * ((1 - I) * t))) * G t := by
        rw [← intervalIntegral.integral_sub hPi hEi]
        congr 1
        funext t
        ring
    _ = _ := by
        congr 1
        unfold Gn
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        exact hpt t

theorem ev_Eterm_int (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w : ℂ) :
    ∀ᶠ ξ in atTop, ∀ u : ℂ, 0 < u.re →
      Integrable (fun X : ℝ => (X : ℂ) ^ (-u - 1) * Eterm d Lr f X w ξ) (volume.restrict (Ioi (1:ℝ))) := by
  have hκ := hf.lexp_pos
  filter_upwards [ev_diag hd hf Lr] with ξ ⟨hr1, hκr, hY6, hIm⟩ u hu
  have hr0 : 0 ≤ rr d Lr f ξ := by unfold rr; have := Lam_pos d Lr f ξ; positivity
  have hκr' : |f.lexp| * rr d Lr f ξ ≤ 1 := by rw [abs_of_pos hκ]; linarith
  exact (xm_F1 (d := d) (κ := f.lexp) f.support (bsd d Lr f ξ) (Y := Yv d Lr f ξ)
    (Λ := Lam d Lr f ξ) w (Real.exp_pos _) hr0 hκr' hu).2.2

theorem ev_Eterm_meas (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w : ℂ) :
    ∀ᶠ ξ in atTop, AEStronglyMeasurable (fun X : ℝ => Eterm d Lr f X w ξ)
      (volume.restrict (Ioi (1:ℝ))) := by
  filter_upwards [ev_Eterm_int hd hf Lr w] with ξ h
  have h1 := (h 1 (by norm_num)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun X : ℝ => (X : ℂ) ^ ((1:ℂ) + 1))
      (volume.restrict (Ioi (1:ℝ))) :=
    (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable
  refine (h2.mul h1).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  have hX0 : (X : ℂ) ≠ 0 := by
    have : (0:ℝ) < X := lt_trans one_pos hX
    exact_mod_cast this.ne'
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.cpow_add _ _ hX0, show (1:ℂ) + 1 + (-1 - 1) = 0 by ring,
    Complex.cpow_zero, one_mul]

end Selberg.GapTwo
