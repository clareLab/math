module

public import SelbergDefinitions.Recovery.Basic
public import SelbergOrthogonality.TwistGammaRatio
public import SelbergOrthogonality.TwistKernelDecay
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import SelbergOrthogonality.Prescription.Local

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

def recPsi (d L e : ℕ) (y x : ℝ) : ℂ := twistGammaProfile d L e (x * y)

def recTestMinus (d L e : ℕ) (w : ℂ) (y x : ℝ) : ℂ :=
  recPsi d L e y x - w * (y⁻¹ : ℝ) * recPsi d L e y⁻¹ x

def recTestPlus (d L e : ℕ) (w : ℂ) (y x : ℝ) : ℂ :=
  Complex.I * (recPsi d L e y x + w * (y⁻¹ : ℝ) * recPsi d L e y⁻¹ x)

theorem gammaQuot_bound (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ L e : ℕ, 1 ≤ L → ∀ t : ℝ,
    ‖gammaQuot d L e (line constructionVarpi t)‖ ≤
      C * (1 + |t|) ^ (-((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) *
        ((L : ℝ) + |t|) ^ (-2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) := by
  obtain ⟨C, hC, h⟩ := twistGamma_ratio_bound d (a := constructionVarpi) (by norm_num [constructionVarpi])
    (by norm_num [constructionVarpi])
  exact ⟨C, hC, h⟩

theorem gammaQuot_conj (d L e : ℕ) (s : ℂ) :
    gammaQuot d L e (conj s) = conj (gammaQuot d L e s) := by
  unfold gammaQuot
  rw [map_div₀, ← twistGamma_conj, ← twistGamma_conj, map_sub, map_one]

theorem recKernel_ofReal (d L e : ℕ) {v : ℝ} (hv : 0 < v) :
    (recKernel d L e v : ℂ) = mellinInv constructionVarpi (gammaQuot d L e) v := by
  apply Complex.conj_eq_iff_re.mp
  unfold mellinInv
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj, ← integral_neg_eq_self]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have harg : (v : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hv.le]
    exact pi_pos.ne
  have hs : (constructionVarpi : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = conj ((constructionVarpi : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  change conj ((v : ℂ) ^ (-((constructionVarpi : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) •
      gammaQuot d L e ((constructionVarpi : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) =
    (v : ℂ) ^ (-((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)) • gammaQuot d L e ((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)
  have hpow (z : ℂ) : conj ((v : ℂ) ^ (-conj z)) = (v : ℂ) ^ (-z) := by
    rw [← map_neg, Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_ofReal]
  rw [hs, smul_eq_mul, smul_eq_mul, map_mul, gammaQuot_conj, Complex.conj_conj, hpow]

theorem integral_twoPower_bound {p q : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (hpq : 1 < p + q) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      Integrable (fun t : ℝ => (1 + |t|) ^ (-p) * (L + |t|) ^ (-q)) ∧
      ∫ t : ℝ, (1 + |t|) ^ (-p) * (L + |t|) ^ (-q) ≤ C * L ^ (1 - p - q) := by
  refine ⟨2 * (1 / (1 - p) + 1 / (p + q - 1)), by
    have : 0 < 1 - p := by linarith
    have : 0 < p + q - 1 := by linarith
    positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-p) * (L + |t|) ^ (-q)) := by
    apply Continuous.mul
    · exact (continuous_const.add continuous_abs).rpow_const
        (fun t => Or.inl (show (1 : ℝ) + |t| ≠ 0 by positivity))
    · exact (continuous_const.add continuous_abs).rpow_const
        (fun t => Or.inl (show L + |t| ≠ 0 from ne_of_gt (by have := abs_nonneg t; linarith)))
  have hdom : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(p + q))) :=
    integrable_one_add_norm (by simpa using hpq)
  have hint : Integrable (fun t : ℝ => (1 + |t|) ^ (-p) * (L + |t|) ^ (-q)) := by
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have h1 : 0 < 1 + |t| := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, neg_add, rpow_add h1]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)) (by positivity)
  refine ⟨hint, ?_⟩
  let f : ℝ → ℝ := fun x => (1 + x) ^ (-p) * (L + x) ^ (-q)
  have habs : (fun t : ℝ => (1 + |t|) ^ (-p) * (L + |t|) ^ (-q)) = fun t => f |t| := rfl
  rw [habs, integral_comp_abs]
  have hfi : IntegrableOn f (Ioi 0) := by
    have h := hint.integrableOn (s := Ioi 0)
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [f, abs_of_pos (mem_Ioi.mp hx)]
  rw [← Ioc_union_Ioi_eq_Ioi hL0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hfi.mono_set Ioc_subset_Ioi_self) (hfi.mono_set (Ioi_subset_Ioi hL0.le))]
  have h1p : -1 < -p := by linarith
  have hA : ∫ x in Ioc 0 L, f x ≤ L ^ (-q) * (L ^ (1 - p) / (1 - p)) := by
    have hg : IntegrableOn (fun x : ℝ => L ^ (-q) * x ^ (-p)) (Ioc 0 L) :=
      ((intervalIntegral.intervalIntegrable_rpow' h1p).1.const_mul _)
    refine (setIntegral_mono_on (hfi.mono_set Ioc_subset_Ioi_self) hg measurableSet_Ioc
      (fun x hx => ?_)).trans_eq ?_
    · have hx0 : 0 < x := hx.1
      rw [mul_comm (L ^ (-q))]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
      · exact rpow_le_rpow_of_nonpos hL0 (by linarith [hx0]) (by linarith)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hL0.le,
        integral_rpow (Or.inl h1p), zero_rpow (by linarith), sub_zero,
        show -p + 1 = 1 - p by ring]
  have hB : ∫ x in Ioi L, f x ≤ L ^ (1 - p - q) / (p + q - 1) := by
    have hr : -(p + q) < -1 := by linarith
    refine (setIntegral_mono_on (hfi.mono_set (Ioi_subset_Ioi hL0.le))
      (integrableOn_Ioi_rpow_of_lt hr hL0) measurableSet_Ioi (fun x hx => ?_)).trans_eq ?_
    · have hx0 : 0 < x := hL0.trans hx
      rw [neg_add, rpow_add hx0]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
      · exact rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    · rw [integral_Ioi_rpow_of_lt hr hL0, show -(p + q) + 1 = 1 - p - q by ring,
        show p + q - 1 = -(1 - p - q) by ring, div_neg, neg_div]
  have hLq : L ^ (-q) * (L ^ (1 - p) / (1 - p)) = L ^ (1 - p - q) / (1 - p) := by
    rw [mul_div_assoc', ← rpow_add hL0]
    ring_nf
  calc 2 * ((∫ x in Ioc 0 L, f x) + ∫ x in Ioi L, f x)
      ≤ 2 * (L ^ (1 - p - q) / (1 - p) + L ^ (1 - p - q) / (p + q - 1)) := by
        rw [← hLq]; linarith
    _ = 2 * (1 / (1 - p) + 1 / (p + q - 1)) * L ^ (1 - p - q) := by ring

theorem recKernel_bound {d : ℕ} (hd : 3 ≤ d) : ∃ B : ℝ, 0 < B ∧ ∀ L e : ℕ, 1 ≤ L → ∀ v : ℝ, 0 < v →
    ‖mellinInv constructionVarpi (gammaQuot d L e) v‖ ≤ B * (L : ℝ) ^ (1 - constructionEll d) * v ^ (-constructionVarpi) := by
  obtain ⟨C, hC, hG⟩ := gammaQuot_bound d
  have ha : (0 : ℝ) < 1 / 2 - constructionVarpi := by norm_num [constructionVarpi]
  have hd2 : ((d % 2 : ℕ) : ℝ) + 2 * ((d / 2 : ℕ) : ℝ) = d := by
    exact_mod_cast (show d % 2 + 2 * (d / 2) = d by omega)
  have hδ : ((d % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show d % 2 ≤ 1 by omega)
  have hpq : 1 < ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) + 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have : ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) + 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) =
        d * (1 / 2 - constructionVarpi) := by rw [← hd2]; ring
    rw [this]
    norm_num [constructionVarpi]
    linarith
  obtain ⟨K, hK, hI⟩ := integral_twoPower_bound (p := ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi))
    (q := 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) (by positivity)
    (by nlinarith [show (1 / 2 - constructionVarpi) < 1 by norm_num [constructionVarpi]]) hpq
  refine ⟨1 / (2 * π) * C * K, by positivity, fun L e hL v hv => ?_⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨hint, hval⟩ := hI L hL
  have hexp : 1 - ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) - 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) =
      1 - constructionEll d := by
    unfold constructionEll; rw [← hd2]; ring
  rw [hexp] at hval
  unfold mellinInv
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hb : ‖∫ t : ℝ, (v : ℂ) ^ (-((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)) •
      gammaQuot d L e ((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∫ t : ℝ, v ^ (-constructionVarpi) * C * ((1 + |t|) ^ (-(((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi))) *
        ((L : ℝ) + |t|) ^ (-(2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)))) := by
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hv]
    have hre : (-((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)).re = -constructionVarpi := by simp
    rw [hre, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := hG L e (by exact_mod_cast hL) t
    simp only [line] at this
    refine this.trans_eq ?_
    rw [neg_mul, neg_mul, neg_mul]
    ring_nf
  calc 1 / (2 * π) * ‖∫ t : ℝ, (v : ℂ) ^ (-((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)) •
      gammaQuot d L e ((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 1 / (2 * π) * (v ^ (-constructionVarpi) * C * (K * (L : ℝ) ^ (1 - constructionEll d))) := by
        gcongr
        refine hb.trans ?_
        rw [integral_const_mul]
        gcongr
    _ = 1 / (2 * π) * C * K * (L : ℝ) ^ (1 - constructionEll d) * v ^ (-constructionVarpi) := by ring

theorem recR_bound {d : ℕ} (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L e : ℕ, 1 ≤ L → ∀ w : ℂ,
    ‖w‖ = 1 → ∀ f : ℝ → ℂ, IntegrableOn (fun y => ‖f y‖ * y ^ (-constructionVarpi)) (Ioi 0) →
      ∀ x : ℝ, 0 < x →
        ‖recR d L e w f x‖ ≤ C * (L : ℝ) ^ (1 - constructionEll d) * x ^ (-constructionVarpi) * testNorm constructionVarpi f := by
  obtain ⟨B, hB, hK⟩ := recKernel_bound hd
  refine ⟨B, hB, fun L e hL w hw f hf x hx => ?_⟩
  unfold recR testNorm
  rw [norm_mul, hw, one_mul]
  have hb : ‖∫ y in Ioi 0, (recKernel d L e (x * y) : ℂ) * conj (f y)‖ ≤
      ∫ y in Ioi 0, B * (L : ℝ) ^ (1 - constructionEll d) * x ^ (-constructionVarpi) * (‖f y‖ * y ^ (-constructionVarpi)) := by
    refine norm_integral_le_of_norm_le (hf.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hxy : 0 < x * y := mul_pos hx hy0
    rw [norm_mul, Complex.norm_conj, Complex.norm_real]
    have h1 : ‖recKernel d L e (x * y)‖ ≤ B * (L : ℝ) ^ (1 - constructionEll d) * (x * y) ^ (-constructionVarpi) := by
      rw [← Complex.norm_real, recKernel_ofReal d L e hxy]
      exact hK L e hL _ hxy
    rw [mul_rpow hx.le hy0.le] at h1
    calc ‖recKernel d L e (x * y)‖ * ‖f y‖
        ≤ B * (L : ℝ) ^ (1 - constructionEll d) * (x ^ (-constructionVarpi) * y ^ (-constructionVarpi)) * ‖f y‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by ring
  refine hb.trans_eq ?_
  rw [integral_const_mul]

theorem twistGamma_inv_continuous (d L e : ℕ) : Continuous (fun s => (twistGamma d L e s)⁻¹) := by
  have h : (fun s => (twistGamma d L e s)⁻¹) = fun s =>
      (Complex.Gammaℝ (s + e))⁻¹ ^ (d % 2) *
        ∏ j : Fin (d / 2), (Complex.Gammaℂ (s + (twistDiscreteShift d L j : ℂ)))⁻¹ := by
    funext s
    simp only [twistGamma, mul_inv, inv_pow, Finset.prod_inv_distrib]
  rw [h]
  apply Continuous.mul
  · exact ((Complex.differentiable_Gammaℝ_inv.continuous.comp (continuous_id.add continuous_const)).pow _)
  · exact continuous_finsetProd _ (fun j _ =>
      Complex.differentiable_Gammaℂ_inv.continuous.comp (continuous_id.add continuous_const))

theorem twistGamma_ne_zero (d L e : ℕ) {s : ℂ} (hs : 0 < s.re) : twistGamma d L e s ≠ 0 := by
  unfold twistGamma
  apply mul_ne_zero
  · exact pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; positivity))
  · rw [Finset.prod_ne_zero_iff]
    intro j _
    have hre : 0 < (s + (twistDiscreteShift d L j : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [twistDiscreteShift_nonneg d L j]
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (by intro h; rw [neg_eq_zero] at h; rw [h] at hre; simp at hre) |>.mpr (by
        exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0))))
      (Complex.Gamma_ne_zero_of_re_pos hre)

theorem twistGamma_continuousAt (d L e : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt (twistGamma d L e) s := by
  have h := ((twistGamma_inv_continuous d L e).continuousAt (x := s)).inv₀
    (inv_ne_zero (twistGamma_ne_zero d L e hs))
  have he : twistGamma d L e = fun z => ((twistGamma d L e z)⁻¹)⁻¹ := by
    funext z
    rw [inv_inv]
  rw [he]
  exact h

theorem norm_Gamma_le_re {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx), Complex.sub_re, Complex.one_re]

theorem norm_Gammaℝ_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gammaℝ z‖ ≤ π ^ (-z.re / 2) * Real.Gamma (z.re / 2) := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos pi_pos]
  have h1 : (-z / 2).re = -z.re / 2 := by simp
  have h2 : (z / 2).re = z.re / 2 := by simp
  rw [h1]
  gcongr
  rw [← h2]
  exact norm_Gamma_le_re (by rw [h2]; positivity)

theorem norm_Gammaℂ_le {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gammaℂ z‖ ≤ 2 * (2 * π) ^ (-z.re) * Real.Gamma z.re := by
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two]
  have h2π : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [h2π, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
  gcongr
  exact norm_Gamma_le_re hz

theorem twistGamma_line_bounded (d L e : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖twistGamma d L e (line σ t)‖ ≤ C := by
  refine ⟨(π ^ (-(σ + e) / 2) * Real.Gamma ((σ + e) / 2)) ^ (d % 2) *
    ∏ j : Fin (d / 2), (2 * (2 * π) ^ (-(σ + twistDiscreteShift d L j)) *
      Real.Gamma (σ + twistDiscreteShift d L j)), fun t => ?_⟩
  unfold twistGamma
  rw [norm_mul, norm_pow, norm_prod]
  have he : 0 < (line σ t + (e : ℂ)).re := by simp; positivity
  have hre : (line σ t + (e : ℂ)).re = σ + e := by simp
  apply mul_le_mul
  · gcongr
    have := norm_Gammaℝ_le he
    rwa [hre] at this
  · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j _
    have hj : 0 < (line σ t + (twistDiscreteShift d L j : ℂ)).re := by
      simp only [Complex.add_re, line_re, Complex.ofReal_re]
      linarith [twistDiscreteShift_nonneg d L j]
    have := norm_Gammaℂ_le hj
    simpa only [Complex.add_re, line_re, Complex.ofReal_re] using this
  · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  · apply pow_nonneg
    exact mul_nonneg (rpow_nonneg pi_pos.le _) (Real.Gamma_pos_of_pos (by positivity)).le

theorem gammaQuot_line_continuous (d L e : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    Continuous (fun t : ℝ => gammaQuot d L e (line σ t)) := by
  have hl : Continuous (fun t : ℝ => line σ t) := by unfold line; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold gammaQuot
  apply ContinuousAt.div
  · exact (twistGamma_continuousAt d L e (by simpa using hσ)).comp hl.continuousAt
  · exact (twistGamma_continuousAt d L e (by simp; linarith)).comp
      (continuous_const.sub hl).continuousAt
  · exact twistGamma_ne_zero d L e (by simp; linarith)

theorem gammaQuot_integrable {d : ℕ} (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) :
    Integrable (fun t : ℝ => gammaQuot d L e (line constructionVarpi t)) := by
  obtain ⟨C, hC, hG⟩ := gammaQuot_bound d
  have hd2 : ((d % 2 : ℕ) : ℝ) + 2 * ((d / 2 : ℕ) : ℝ) = d := by
    exact_mod_cast (show d % 2 + 2 * (d / 2) = d by omega)
  have hδ : ((d % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show d % 2 ≤ 1 by omega)
  have hpq : 1 < ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) + 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have : ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) + 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) =
        d * (1 / 2 - constructionVarpi) := by rw [← hd2]; ring
    rw [this]
    norm_num [constructionVarpi]
    linarith
  have ha0 : (0 : ℝ) ≤ 1 / 2 - constructionVarpi := by norm_num [constructionVarpi]
  have ha1 : (1 / 2 - constructionVarpi : ℝ) < 1 := by norm_num [constructionVarpi]
  obtain ⟨K, -, hI⟩ := integral_twoPower_bound (p := ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi))
    (q := 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) (by positivity)
    (lt_of_le_of_lt (mul_le_of_le_one_left ha0 hδ) ha1) hpq
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ((hI L hLr).1.const_mul C).mono'
    (gammaQuot_line_continuous d L e (by norm_num [constructionVarpi]) (by norm_num [constructionVarpi])).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  refine (hG L e hL t).trans_eq ?_
  rw [neg_mul, neg_mul, neg_mul]
  ring

theorem mellinInv_congr_line {σ : ℝ} {f g : ℂ → ℂ} (h : ∀ t : ℝ, f (line σ t) = g (line σ t)) (x : ℝ) :
    mellinInv σ f x = mellinInv σ g x := by
  unfold mellinInv
  congr 2
  funext t
  rw [show (σ : ℂ) + (t : ℂ) * Complex.I = line σ t from rfl, h]

theorem recPsi_kernel_integral {d : ℕ} (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) {y x : ℝ}
    (hy : 0 < y) (hx : 0 < x) :
    IntegrableOn (fun u => (recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y) : ℂ))
      (Ioi 0) ∧
    ∫ u in Ioi 0, (recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y) : ℂ) =
      (y⁻¹ : ℝ) * (twistGammaProfile d L e (x * y⁻¹) : ℂ) := by
  let a : ℝ := constructionVarpi
  let g : ℝ → ℂ := fun u => (twistGammaProfile d L e u : ℂ)
  let Q : ℝ → ℂ := fun t => gammaQuot d L e (line a t)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let P : ℝ → ℝ → ℂ := fun u t => ((x * u : ℝ) : ℂ) ^ (-line a t) * Q t * g (u * y)
  have hd2 : 2 ≤ d := by omega
  have ha0 : 0 < a := by norm_num [a, constructionVarpi]
  have ha1 : a < 1 := by norm_num [a, constructionVarpi]
  have hQ : Integrable Q := gammaQuot_integrable hd hL e
  have hgm : MellinConvergent (fun u => g (y * u)) ((1 - a : ℝ) : ℂ) :=
    (MellinConvergent.comp_mul_left hy).mpr
      (twistGammaProfile_hasMellin hd2 L e (s := ((1 - a : ℝ) : ℂ)) (by simp; linarith)).1
  have hgi : Integrable (fun u : ℝ => u ^ (-a) * ‖g (u * y)‖) μ := by
    apply hgm.norm.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hp : 0 < u := mem_Ioi.mp hu
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hp, mul_comm y u]
    congr 2
    simp
  have hPi : Integrable (Function.uncurry P) (μ.prod volume) := by
    refine ((hgi.mul_prod hQ.norm).const_mul (x ^ (-a))).mono' ?_ ?_
    · have hline : Measurable (fun p : ℝ × ℝ => -line a p.2) := by unfold line; fun_prop
      have hQm : Measurable Q :=
        (gammaQuot_line_continuous d L e ha0 ha1).measurable
      have hp : Measurable (Function.uncurry P) := by
        unfold P Function.uncurry g
        exact ((((measurable_const.mul measurable_fst).complex_ofReal).pow hline).mul
          (hQm.comp measurable_snd)).mul
            ((twistGammaProfile_measurable d L e).comp (measurable_fst.mul_const y)).complex_ofReal
      exact hp.aestronglyMeasurable
    · have hs : ∀ᵐ u ∂μ, u ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      have ht := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := volume)
        (measurable_fst measurableSet_Ioi)).mpr (hs.mono (fun u hu =>
        Eventually.of_forall fun _ : ℝ => hu))
      filter_upwards [ht] with z hz
      have hz0 : 0 < z.1 := hz
      unfold P Function.uncurry
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hx hz0), Complex.neg_re,
        line_re, mul_rpow hx.le hz0.le]
      apply le_of_eq
      ring
  have hK (u : ℝ) (hu : 0 < u) : (recKernel d L e (x * u) : ℂ) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, ((x * u : ℝ) : ℂ) ^ (-line a t) * Q t := by
    rw [recKernel_ofReal d L e (mul_pos hx hu), mellinInv, Complex.real_smul]
    rfl
  have hinner (t : ℝ) : ∫ u in Ioi 0, P u t =
      (x : ℂ) ^ (-line a t) * Q t * ((y : ℂ) ^ (line a t - 1) * twistGamma d L e (1 - line a t)) := by
    have hm := (twistGammaProfile_hasMellin hd2 L e (s := 1 - line a t) (by simp; linarith)).2
    have he : ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (-line a t) * g (u * y) =
        mellin (fun u => g (y * u)) (1 - line a t) := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      simp only [smul_eq_mul]
      rw [mul_comm y u, show (1 : ℂ) - line a t - 1 = -line a t by ring]
    have hm' : mellin (fun u => g (y * u)) (1 - line a t) =
        (y : ℂ) ^ (line a t - 1) * twistGamma d L e (1 - line a t) := by
      rw [mellin_comp_mul_left _ _ hy, smul_eq_mul]
      change (y : ℂ) ^ (-(1 - line a t)) * mellin (fun u => (twistGammaProfile d L e u : ℂ)) _ = _
      rw [hm, neg_sub]
    rw [← hm', ← he, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    dsimp only
    change ((x * u : ℝ) : ℂ) ^ (-line a t) * Q t * g (u * y) = _
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hu0.le]
    ring
  have hmain : ∫ t : ℝ, ∫ u in Ioi 0, P u t =
      ((y⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, ((x * y⁻¹ : ℝ) : ℂ) ^ (-line a t) * twistGamma d L e (line a t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    change ∫ u in Ioi 0, P u t = ((y⁻¹ : ℝ) : ℂ) * (((x * y⁻¹ : ℝ) : ℂ) ^ (-line a t) *
      twistGamma d L e (line a t))
    rw [hinner]
    have hne : twistGamma d L e (1 - line a t) ≠ 0 := twistGamma_ne_zero d L e (by simp; linarith)
    have hQt : Q t * twistGamma d L e (1 - line a t) = twistGamma d L e (line a t) := by
      unfold Q gammaQuot
      field_simp
    have hxy : ((x * y⁻¹ : ℝ) : ℂ) ^ (-line a t) = (x : ℂ) ^ (-line a t) * (y : ℂ) ^ (line a t) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (inv_pos.mpr hy).le,
        Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hy.le, ← Complex.cpow_neg, neg_neg]
    have hy1 : (y : ℂ) ^ (line a t - 1) = (y : ℂ) ^ (line a t) * (y : ℂ)⁻¹ := by
      rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one, div_eq_mul_inv]
    rw [hxy, hy1, ← hQt, Complex.ofReal_inv]
    ring
  have hinv : mellinInv a (twistGamma d L e) (x * y⁻¹) = g (x * y⁻¹) := by
    have hxy0 : 0 < x * y⁻¹ := mul_pos hx (inv_pos.mpr hy)
    have hcongr : mellinInv a (twistGamma d L e) (x * y⁻¹) = mellinInv a (mellin g) (x * y⁻¹) :=
      mellinInv_congr_line (fun t => ((twistGammaProfile_hasMellin hd2 L e (s := line a t)
        (by simpa using ha0)).2).symm) _
    rw [hcongr]
    refine mellinInv_mellin_eq a g hxy0
      (twistGammaProfile_hasMellin hd2 L e (s := (a : ℂ)) (by simpa using ha0)).1 ?_ ?_
    · obtain ⟨B, hB⟩ := twistGamma_line_bounded d L e (σ := 1 - a) (by linarith)
      have hbd : Integrable (fun t : ℝ => B * ‖Q t‖) := hQ.norm.const_mul B
      refine hbd.mono' ?_ (Eventually.of_forall fun t => ?_)
      · have hc : Continuous (fun t : ℝ => twistGamma d L e (line a t)) := by
          apply continuous_iff_continuousAt.mpr
          intro t
          exact (twistGamma_continuousAt d L e (by simpa using ha0)).comp
            (by unfold line; fun_prop)
        refine (hc.aestronglyMeasurable).congr (Eventually.of_forall fun t => ?_)
        exact ((twistGammaProfile_hasMellin hd2 L e (s := line a t) (by simpa using ha0)).2).symm
      · change ‖mellin g ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * ‖Q t‖
        rw [show (a : ℂ) + (t : ℂ) * Complex.I = line a t from rfl,
          (twistGammaProfile_hasMellin hd2 L e (s := line a t) (by simpa using ha0)).2]
        have hQt : twistGamma d L e (line a t) = Q t * twistGamma d L e (1 - line a t) := by
          unfold Q gammaQuot
          field_simp [twistGamma_ne_zero d L e (show 0 < (1 - line a t).re by simp; linarith)]
        have hc : 1 - line a t = conj (line (1 - a) t) := by
          apply Complex.ext <;> simp
        rw [hQt, norm_mul, mul_comm B, hc, twistGamma_conj, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
    · have hc := (twistGammaProfile_decay hd2 L e).1
      exact Complex.continuous_ofReal.continuousAt.comp ((hc.continuousAt (Ioi_mem_nhds hxy0)))
  have hcongr : ∀ u ∈ Ioi (0 : ℝ), (recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y) : ℂ) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, P u t := by
    intro u hu
    rw [hK u hu, mul_assoc, ← integral_mul_const]
  refine ⟨IntegrableOn.congr_fun (hPi.integral_prod_left.const_mul ((1 / (2 * π) : ℝ) : ℂ))
    (fun u hu => (hcongr u hu).symm) measurableSet_Ioi, ?_⟩
  calc ∫ u in Ioi 0, (recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y) : ℂ)
      = ∫ u in Ioi 0, ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, P u t := by
        exact setIntegral_congr_fun measurableSet_Ioi hcongr
    _ = ((1 / (2 * π) : ℝ) : ℂ) * (((y⁻¹ : ℝ) : ℂ) *
          ∫ t : ℝ, ((x * y⁻¹ : ℝ) : ℂ) ^ (-line a t) * twistGamma d L e (line a t)) := by
        rw [integral_const_mul, integral_integral_swap hPi, hmain]
    _ = ((y⁻¹ : ℝ) : ℂ) * mellinInv a (twistGamma d L e) (x * y⁻¹) := by
        rw [mellinInv, Complex.real_smul]
        simp only [line, smul_eq_mul]
        ring
    _ = _ := by rw [hinv]

theorem recR_testMinus {d : ℕ} (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) {w : ℂ}
    (hw : w = 1 ∨ w = -1) {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    recR d L e w (recTestMinus d L e w y) x = -recTestMinus d L e w y x := by
  have hwc : conj w = w := by rcases hw with h | h <;> simp [h]
  obtain ⟨hA, hIA⟩ := recPsi_kernel_integral hd hL e hy hx
  obtain ⟨hB, hIB⟩ := recPsi_kernel_integral hd hL e (inv_pos.mpr hy) hx
  unfold recR recTestMinus recPsi
  have hpt : (fun u => (recKernel d L e (x * u) : ℂ) * conj ((twistGammaProfile d L e (u * y) : ℂ) -
      w * ((y⁻¹ : ℝ) : ℂ) * (twistGammaProfile d L e (u * y⁻¹) : ℂ))) =
      fun u => (recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y) : ℂ) -
        (w * ((y⁻¹ : ℝ) : ℂ)) * ((recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y⁻¹) : ℂ)) := by
    funext u
    simp only [map_sub, map_mul, Complex.conj_ofReal, hwc]
    ring
  rw [hpt, integral_sub hA (hB.const_mul _), integral_const_mul, hIA, hIB, inv_inv]
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  simp only [Complex.ofReal_inv]
  rcases hw with rfl | rfl <;> field_simp <;> ring

theorem recR_testPlus {d : ℕ} (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) {w : ℂ}
    (hw : w = 1 ∨ w = -1) {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    recR d L e w (recTestPlus d L e w y) x = -recTestPlus d L e w y x := by
  have hwc : conj w = w := by rcases hw with h | h <;> simp [h]
  obtain ⟨hA, hIA⟩ := recPsi_kernel_integral hd hL e hy hx
  obtain ⟨hB, hIB⟩ := recPsi_kernel_integral hd hL e (inv_pos.mpr hy) hx
  unfold recR recTestPlus recPsi
  have hpt : (fun u => (recKernel d L e (x * u) : ℂ) * conj (Complex.I * ((twistGammaProfile d L e (u * y) : ℂ) +
      w * ((y⁻¹ : ℝ) : ℂ) * (twistGammaProfile d L e (u * y⁻¹) : ℂ)))) =
      fun u => -Complex.I * ((recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y) : ℂ) +
        (w * ((y⁻¹ : ℝ) : ℂ)) * ((recKernel d L e (x * u) : ℂ) * (twistGammaProfile d L e (u * y⁻¹) : ℂ))) := by
    funext u
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, hwc]
    ring
  rw [hpt, integral_const_mul, integral_add hA (hB.const_mul _), integral_const_mul, hIA, hIB, inv_inv]
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  simp only [Complex.ofReal_inv]
  rcases hw with rfl | rfl <;> field_simp <;> ring

theorem recKernel_continuousOn {d : ℕ} (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) :
    ContinuousOn (recKernel d L e) (Ioi 0) := by
  have hq := gammaQuot_line_continuous d L e (σ := constructionVarpi) (by norm_num [constructionVarpi]) (by norm_num [constructionVarpi])
  have hc : ContinuousOn (fun v : ℝ => mellinInv constructionVarpi (gammaQuot d L e) v) (Ioi 0) := by
    intro v hv
    have hv0 : 0 < v := hv
    apply ContinuousAt.continuousWithinAt
    unfold mellinInv
    apply ContinuousAt.const_smul
    refine continuousAt_of_dominated
      (bound := fun t : ℝ => (v / 2) ^ (-constructionVarpi) * ‖gammaQuot d L e (line constructionVarpi t)‖) ?_ ?_
      ((gammaQuot_integrable hd hL e).norm.const_mul _) ?_
    · filter_upwards [lt_mem_nhds (half_lt_self hv0)] with x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.smul (Continuous.const_cpow (by fun_prop) (Or.inl hx0)) ?_
      exact hq
    · filter_upwards [lt_mem_nhds (half_lt_self hv0)] with x hx
      refine Eventually.of_forall (fun t => ?_)
      have hx0 : 0 < x := by linarith
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (-((constructionVarpi : ℂ) + (t : ℂ) * Complex.I)).re = -constructionVarpi := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_nonpos (by linarith) hx.le (by norm_num [constructionVarpi])) (norm_nonneg _)
    · refine Eventually.of_forall (fun t => ?_)
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ)) v := Complex.continuous_ofReal.continuousAt
      exact (h1.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hv0)).smul continuousAt_const
  exact Complex.continuous_re.comp_continuousOn hc

end Selberg
