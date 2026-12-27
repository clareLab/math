module

public import SelbergOrthogonality.GapTwo.MellinBarnes
public import SelbergOrthogonality.GapTwo.XMellin

@[expose] public section

noncomputable section

open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo.FXM

theorem integrable_tsum_of {μ : Measure ℝ} {F : ℕ → ℝ → ℂ} (hF : ∀ n, Integrable (F n) μ)
    (hs : Summable fun n => ∫ x, ‖F n x‖ ∂μ)
    (hm : AEStronglyMeasurable (fun x => ∑' n, F n x) μ) :
    Integrable (fun x => ∑' n, F n x) μ := by
  refine ⟨hm, ?_⟩
  show ∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ < ⊤
  calc ∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ :=
        lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ := lintegral_tsum fun n => (hF n).aestronglyMeasurable.enorm
    _ = ∑' n, ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
        congr 1
        funext n
        rw [ofReal_integral_norm_eq_lintegral_enorm (hF n)]
    _ = ENNReal.ofReal (∑' n, ∫ x, ‖F n x‖ ∂μ) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem EC_nat (f : Phase) (X : ℝ) (n : ℕ) :
    EC f X n = cexp (-(2 * π * I) * (f.eval n : ℂ)) *
      cexp (-(((n : ℝ) ^ f.lexp : ℝ) : ℂ) / X) := by
  unfold EC uX
  rw [← Complex.exp_add, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    fC_ofReal f (Nat.cast_nonneg n), ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
  congr 1
  ring

def cN (a : Coeff) (f : Phase) (σ₀ : ℝ) (n : ℕ) : ℂ :=
  LSeries.term (fun n => a n * cexp (-(2 * π * I) * (f.eval n : ℂ))) σ₀ n

theorem term_EC (a : Coeff) (f : Phase) (X σ₀ : ℝ) (n : ℕ) :
    LSeries.term (fun n => a n * EC f X n) σ₀ n =
      cN a f σ₀ n * cexp (-(((n : ℝ) ^ f.lexp : ℝ) : ℂ) / X) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cN]
  rw [cN, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, EC_nat]
  ring

def Fn (a : Coeff) (f : Phase) (σ₀ : ℝ) (u : ℂ) (n : ℕ) (X : ℝ) : ℂ :=
  (X : ℂ) ^ (-u - 1) * LSeries.term (fun n => a n * EC f X n) σ₀ n

theorem Fn_eq (a : Coeff) (f : Phase) (σ₀ : ℝ) (u : ℂ) (n : ℕ) (X : ℝ) :
    Fn a f σ₀ u n X =
      cN a f σ₀ n * ((X : ℂ) ^ (-u - 1) * cexp (-(((n : ℝ) ^ f.lexp : ℝ) : ℂ) / X)) := by
  rw [Fn, term_EC]
  ring

theorem natPow_re_pos (f : Phase) {n : ℕ} (hn : n ≠ 0) :
    0 < ((((n : ℝ) ^ f.lexp : ℝ)) : ℂ).re := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  simp only [Complex.ofReal_re]
  positivity

theorem integrable_Fn (f : Phase) (a : Coeff) (σ₀ : ℝ) {u : ℂ}
    (hu : 0 < u.re) (n : ℕ) : Integrable (Fn a f σ₀ u n) (volume.restrict (Ioi 0)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : Fn a f σ₀ u 0 = fun _ => 0 := by funext X; simp [Fn]
    rw [this]
    exact integrable_zero _ _ _
  have := (XM.integrableOn_xm (natPow_re_pos f hn) hu).const_mul (cN a f σ₀ n)
  exact IntegrableOn.congr_fun this (fun X _ => (Fn_eq a f σ₀ u n X).symm) measurableSet_Ioi

theorem integral_Fn (f : Phase) (a : Coeff) (σ₀ : ℝ) {u : ℂ}
    (hu : 0 < u.re) (n : ℕ) :
    ∫ X in Ioi (0:ℝ), Fn a f σ₀ u n X = Complex.Gamma u *
      LSeries.term (fun n => a n * cexp (-(2 * π * I) * (f.eval n : ℂ))) (σ₀ + f.lexp * u) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Fn]
  have hnpos : (0:ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  simp_rw [Fn_eq]
  rw [integral_const_mul, xmellin_gamma (natPow_re_pos f hn) hu, cN, LSeries.term_of_ne_zero hn,
    LSeries.term_of_ne_zero hn, ← Complex.cpow_mul_ofReal_nonneg hnpos.le, Complex.ofReal_natCast,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn),
    show (f.lexp : ℂ) * -u = -((f.lexp : ℂ) * u) by ring, Complex.cpow_neg,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem integral_norm_Fn (f : Phase) (a : Coeff) (σ₀ : ℝ) {u : ℂ}
    (hu : 0 < u.re) (n : ℕ) :
    ∫ X in Ioi (0:ℝ), ‖Fn a f σ₀ u n X‖ =
      ‖Complex.Gamma u.re‖ * ‖LSeries.term a (σ₀ + f.lexp * u.re) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Fn]
  have hnpos : (0:ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hA := natPow_re_pos f hn
  have hpt : ∀ X ∈ Ioi (0:ℝ), ‖Fn a f σ₀ u n X‖ =
      ‖cN a f σ₀ n‖ * (X ^ (-u.re - 1) * Real.exp (-((n : ℝ) ^ f.lexp) / X)) := by
    intro X hX
    have hX0 : (0:ℝ) < X := hX
    rw [Fn_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, Complex.norm_exp,
      Complex.div_ofReal_re, Complex.neg_re, Complex.ofReal_re]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  obtain ⟨J, hJdef⟩ : ∃ J, J = ∫ X in Ioi (0:ℝ), X ^ (-u.re - 1) *
      Real.exp (-((n : ℝ) ^ f.lexp) / X) := ⟨_, rfl⟩
  rw [← hJdef]
  have hJ : (J : ℂ) = Complex.Gamma (u.re : ℂ) * ((((n : ℝ) ^ f.lexp : ℝ)) : ℂ) ^ (-(u.re : ℂ)) := by
    rw [← xmellin_gamma hA (by simpa using hu), hJdef, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
    have hX0 : (0:ℝ) < X := hX
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hX0.le, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg]
    push_cast
    ring_nf
  have hJ0 : 0 ≤ J := hJdef ▸ setIntegral_nonneg measurableSet_Ioi fun X hX => by
    have hX0 : (0:ℝ) < X := hX
    positivity
  have hJ' : J = ‖Complex.Gamma (u.re : ℂ)‖ * ((n : ℝ) ^ f.lexp) ^ (-u.re) := by
    have := congrArg norm hJ
    rw [Complex.norm_real, Real.norm_of_nonneg hJ0, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)] at this
    simpa using this
  rw [hJ', cN, LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  rw [norm_mul, Complex.norm_exp]
  have hre1 : (-(2 * π * I) * ((f.eval n : ℝ) : ℂ)).re = 0 := by simp
  have hre2 : ((σ₀ : ℂ) + f.lexp * u.re).re = σ₀ + f.lexp * u.re := by simp
  rw [hre1, hre2, Real.exp_zero, mul_one, Complex.ofReal_re, ← Real.rpow_mul hnpos.le,
    Real.rpow_add hnpos, mul_neg, Real.rpow_neg hnpos.le]
  field_simp

theorem FX_aesm {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g) {d : ℝ}
    {f : Phase} (hf : f.Good d) (σ₀ : ℝ) :
    AEStronglyMeasurable (fun X => FX a f X σ₀) (volume.restrict (Ioi 0)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N X => ∑ n ∈ Finset.range N, LSeries.term (fun n => a n * EC f X n) (σ₀ : ℂ) n)
    (fun N => ?_) ?_
  · have e : (fun X => ∑ n ∈ Finset.range N, LSeries.term (fun n => a n * EC f X n) (σ₀ : ℂ) n) =
        ∑ n ∈ Finset.range N, fun X : ℝ =>
          cN a f σ₀ n * cexp (-(((n : ℝ) ^ f.lexp : ℝ) : ℂ) / X) := by
      funext X
      simp only [Finset.sum_apply, term_EC]
    rw [e]
    exact Finset.aestronglyMeasurable_sum _ fun n _ =>
      (by fun_prop : Measurable fun X : ℝ =>
        cN a f σ₀ n * cexp (-(((n : ℝ) ^ f.lexp : ℝ) : ℂ) / X)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact (FX_summable h hf hX (σ₀ : ℂ)).hasSum.tendsto_sum_nat

theorem fx_low_bound {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g) {d : ℝ}
    {f : Phase} (hf : f.Good d) (σ₀ : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ X : ℝ, 0 < X → X ≤ 1 →
      ‖FX a f X σ₀‖ ≤ S * Real.exp (-((1 / 2) * X⁻¹)) := by
  refine ⟨∑' n, ‖LSeries.term (fun n => a n * EC f 2 n) (σ₀ : ℂ) n‖,
    tsum_nonneg fun _ => norm_nonneg _, fun X hX hX1 => ?_⟩
  have h2 := (FX_summable h hf two_pos (σ₀ : ℂ)).norm
  have hX' := (FX_summable h hf hX (σ₀ : ℂ)).norm
  have hz1 : 1 ≤ X⁻¹ := (one_le_inv₀ hX).2 hX1
  calc ‖FX a f X σ₀‖ ≤ ∑' n, ‖LSeries.term (fun n => a n * EC f X n) (σ₀ : ℂ) n‖ :=
        norm_tsum_le_tsum_norm hX'
    _ ≤ ∑' n, ‖LSeries.term (fun n => a n * EC f 2 n) (σ₀ : ℂ) n‖ *
          Real.exp (-((1 / 2) * X⁻¹)) := by
        refine Summable.tsum_le_tsum (fun n => ?_) hX' (h2.mul_right _)
        rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
        split_ifs with hn
        · simp
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
        have hy1 : 1 ≤ (n : ℝ) ^ f.lexp := Real.one_le_rpow hn1 hf.lexp_pos.le
        rw [norm_mul, norm_mul, norm_EC_nat, norm_EC_nat, div_mul_eq_mul_div, mul_assoc,
          ← Real.exp_add]
        gcongr
        rw [div_eq_mul_inv, div_eq_mul_inv]
        nlinarith [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hz1)]
    _ = _ := tsum_mul_right

end Selberg.GapTwo.FXM

namespace Selberg.GapTwo

open Selberg.GapTwo.FXM

theorem fx_xmellin {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g) {d : ℝ}
    {f : Phase} (hf : f.Good d) (σ₀ : ℝ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ u : ℂ, 0 < u.re → 1 < σ₀ + f.lexp * u.re →
      Complex.Gamma u * twist a f.eval (σ₀ + f.lexp * u) =
        E u + g σ₀ / u + ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * (FX a f X σ₀ - g σ₀) := by
  obtain ⟨S, hS0, hS⟩ := fx_low_bound h hf σ₀
  have hFXm := FX_aesm h hf σ₀
  refine ⟨fun u => ∫ X in Ioc (0:ℝ) 1, cexp (Complex.log X * (-u - 1)) * FX a f X σ₀, ?_, ?_⟩
  · intro u₀
    obtain ⟨M, hM0, hM⟩ := XM.low_bound (c := 1 / 2) (τ := |u₀.re| + 1) (by norm_num)
    have hV : IsOpen {u : ℂ | u.re < |u₀.re| + 1} :=
      isOpen_lt Complex.continuous_re continuous_const
    have hd := Std.differentiableOn_integral_of_dominated_ae
      (μ := volume.restrict (Ioc (0:ℝ) 1)) hV
      (F := fun u (X : ℝ) => cexp (Complex.log X * (-u - 1)) * FX a f X σ₀) (b := fun _ => M * S)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (fun u _ => (by fun_prop : Measurable fun X : ℝ =>
        cexp (Complex.log X * (-u - 1))).aestronglyMeasurable.mul
          (hFXm.mono_set Ioc_subset_Ioi_self))
      (fun X => (by fun_prop : Differentiable ℂ fun u : ℂ =>
        cexp (Complex.log X * (-u - 1)) * FX a f X σ₀).differentiableOn)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX u hu
        rw [norm_mul]
        calc ‖cexp (Complex.log X * (-u - 1))‖ * ‖FX a f X σ₀‖
            ≤ ‖cexp (Complex.log X * (-u - 1))‖ * (S * Real.exp (-((1 / 2) * X⁻¹))) := by
              gcongr
              exact hS X hX.1 hX.2
          _ = S * (‖cexp (Complex.log X * (-u - 1))‖ * Real.exp (-((1 / 2) * X⁻¹))) := by ring
          _ ≤ S * M := by gcongr; exact hM X hX.1 hX.2 u hu
          _ = M * S := by ring)
    have hu₀V : u₀ ∈ {u : ℂ | u.re < |u₀.re| + 1} := by
      change u₀.re < |u₀.re| + 1; linarith [le_abs_self u₀.re]
    exact (hd u₀ hu₀V).differentiableAt (hV.mem_nhds hu₀V)
  · intro u hu hs
    have hFint := integrable_Fn f a σ₀ hu
    have hFsum : Summable fun n => ∫ X in Ioi (0:ℝ), ‖Fn a f σ₀ u n X‖ := by
      simp_rw [integral_norm_Fn f a σ₀ hu]
      have hser := (h.series ((σ₀ : ℂ) + f.lexp * u.re) (by simpa using hs)).LSeriesSummable
      exact hser.norm.mul_left _
    have htsum : ∀ X : ℝ, ∑' n, Fn a f σ₀ u n X = (X : ℂ) ^ (-u - 1) * FX a f X σ₀ :=
      fun X => tsum_mul_left
    have hint : IntegrableOn (fun X : ℝ => (X : ℂ) ^ (-u - 1) * FX a f X σ₀) (Ioi 0) := by
      have hm : AEStronglyMeasurable (fun X => ∑' n, Fn a f σ₀ u n X) (volume.restrict (Ioi 0)) := by
        rw [show (fun X => ∑' n, Fn a f σ₀ u n X) = fun X : ℝ => (X : ℂ) ^ (-u - 1) * FX a f X σ₀
          from funext htsum]
        exact (by fun_prop : Measurable fun X : ℝ => (X : ℂ) ^ (-u - 1)).aestronglyMeasurable.mul
          hFXm
      have := integrable_tsum_of hFint hFsum hm
      rw [show (fun X => ∑' n, Fn a f σ₀ u n X) = fun X : ℝ => (X : ℂ) ^ (-u - 1) * FX a f X σ₀
        from funext htsum] at this
      exact this
    have hval : ∫ X in Ioi (0:ℝ), (X : ℂ) ^ (-u - 1) * FX a f X σ₀ =
        Complex.Gamma u * twist a f.eval (σ₀ + f.lexp * u) := by
      simp_rw [← htsum]
      rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
      simp_rw [integral_Fn f a σ₀ hu]
      rw [tsum_mul_left]
      rfl
    have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx')
    have hsplit := setIntegral_union hdisj measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one))
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one, hval] at hsplit
    have hE : ∫ X in Ioc (0:ℝ) 1, (X : ℂ) ^ (-u - 1) * FX a f X σ₀ =
        ∫ X in Ioc (0:ℝ) 1, cexp (Complex.log X * (-u - 1)) * FX a f X σ₀ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX.1.ne')]
    have hcp : IntegrableOn (fun X : ℝ => (X : ℂ) ^ (-u - 1)) (Ioi 1) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
    have hsub : IntegrableOn (fun X : ℝ => (X : ℂ) ^ (-u - 1) * (FX a f X σ₀ - g σ₀)) (Ioi 1) :=
      ((hint.mono_set (Ioi_subset_Ioi zero_le_one)).sub (hcp.const_mul (g σ₀))).congr_fun
        (fun X _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hI1 : ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * FX a f X σ₀ =
        (∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * (FX a f X σ₀ - g σ₀)) + g σ₀ / u := by
      have e : ∀ X : ℝ, (X : ℂ) ^ (-u - 1) * FX a f X σ₀ =
          (X : ℂ) ^ (-u - 1) * (FX a f X σ₀ - g σ₀) + g σ₀ * (X : ℂ) ^ (-u - 1) := fun X => by
        ring
      simp_rw [e]
      rw [integral_add hsub (hcp.const_mul _), integral_const_mul,
        integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow,
        show -u - 1 + 1 = -u by ring, neg_div_neg_eq, mul_one_div]
    rw [hsplit, hE, hI1]
    ring

end Selberg.GapTwo
