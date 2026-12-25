module

public import SelbergOrthogonality.DensityUpper.Bump
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory intervalIntegral Complex
open scoped Topology Interval
namespace Selberg

theorem I_hasDerivAt (j : ℕ) (z₀ : ℂ) :
    HasDerivAt (Ib j) (∫ t in (1:ℝ)..2, (Db j t : ℂ) * ((t : ℂ) ^ z₀ * Complex.log t)) z₀ := by
  obtain ⟨M, hM0, hM⟩ := D_bound j
  have hIoc : Ι (1:ℝ) 2 = Ioc 1 2 := uIoc_of_le (by norm_num)
  have hmeas : ∀ (F : ℝ → ℂ), ContinuousOn F (Icc 1 2) →
      AEStronglyMeasurable F (volume.restrict (Ι (1:ℝ) 2)) := fun F hF => by
    rw [hIoc]; exact (hF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hlogc : ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) (Icc 1 2) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).comp
      Complex.continuous_ofReal.continuousAt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := (1:ℝ)) (b := 2)
    (F := fun z t => (Db j t : ℂ) * (t : ℂ) ^ z)
    (F' := fun z t => (Db j t : ℂ) * ((t : ℂ) ^ z * Complex.log t))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (bound := fun _ => M * 2 ^ (|z₀.re| + 1))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => hmeas _ (integrand_continuousOn j z))
    ((integrand_continuousOn j z₀).intervalIntegrable_of_Icc (by norm_num))
    (hmeas _ (((Complex.continuous_ofReal.comp (D_continuous j)).continuousOn).mul
      ((cpow_continuousOn z₀).mul hlogc)))
    (ae_of_all _ fun t ht z hz => by
      rw [hIoc] at ht
      have ht' : t ∈ Icc (1:ℝ) 2 := ⟨ht.1.le, ht.2⟩
      have hre : |z.re| ≤ |z₀.re| + 1 := by
        have h1 : |z.re - z₀.re| ≤ 1 := by
          have := Complex.abs_re_le_norm (z - z₀)
          rw [Complex.sub_re] at this
          have h2 : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact hz
          linarith
        calc |z.re| = |(z.re - z₀.re) + z₀.re| := by ring_nf
          _ ≤ |z.re - z₀.re| + |z₀.re| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hlog : ‖Complex.log (t : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_log (by linarith [ht.1]), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg ht.1.le)]
        have := Real.log_le_sub_one_of_pos (show 0 < t by linarith [ht.1])
        linarith [ht.2]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |Db j t| * (‖(t : ℂ) ^ z‖ * ‖Complex.log (t : ℂ)‖) ≤ M * (2 ^ |z.re| * 1) := by
            gcongr
            · exact hM t ht'
            · exact cpow_norm_le ht' z
        _ ≤ M * 2 ^ (|z₀.re| + 1) := by
            rw [mul_one]
            gcongr
            norm_num)
    intervalIntegrable_const
    (ae_of_all _ fun t ht z _ => by
      rw [hIoc] at ht
      have ht0 : (t : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; linarith [ht.1]
      have := (hasDerivAt_id z).const_cpow (c := (t : ℂ)) (Or.inl ht0)
      simp only [id, mul_one] at this
      exact this.const_mul _)
  exact key.2

theorem W_differentiable : Differentiable ℂ Wb := fun z =>
  ((I_hasDerivAt 1 z).neg).differentiableAt

theorem W_continuous : Continuous Wb := W_differentiable.continuous

def V0c (t : ℝ) : ℂ := (V0 t : ℂ)

theorem V0c_continuous : Continuous V0c :=
  Complex.continuous_ofReal.comp (V0_contDiff 0).continuous

theorem cpow_sub_one_intervalIntegrable {z : ℂ} (hz : 0 < z.re) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (z - 1)) volume a b :=
  intervalIntegrable_cpow' (by rw [Complex.sub_re, Complex.one_re]; linarith)

theorem mellin_V0 {z : ℂ} (hz : 0 < z.re) : mellin V0c z = Wb z / z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hII : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (z - 1) • V0c t) volume 0 2 :=
    (cpow_sub_one_intervalIntegrable hz 0 2).mul_continuousOn V0c_continuous.continuousOn
  have h1 : mellin V0c z = ∫ t in (0:ℝ)..2, (t : ℂ) ^ (z - 1) • V0c t := by
    unfold mellin
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht
    have ht2 : 2 < t := by
      rcases ht with ⟨h0, hn⟩
      by_contra hc
      exact hn ⟨h0, le_of_not_gt hc⟩
    simp only [V0c, V0_zero (show 2 ≤ |t| by rw [abs_of_pos (by linarith)]; linarith),
      Complex.ofReal_zero, smul_zero]
  have h01 : ∫ t in (0:ℝ)..1, (t : ℂ) ^ (z - 1) • V0c t = 1 / z := by
    have : ∫ t in (0:ℝ)..1, (t : ℂ) ^ (z - 1) • V0c t = ∫ t in (0:ℝ)..1, (t : ℂ) ^ (z - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [V0c, V0_one (show |t| ≤ 1 by rw [abs_of_nonneg ht.1]; exact ht.2),
        Complex.ofReal_one, smul_eq_mul, mul_one]
    rw [this, integral_cpow (Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith))]
    simp [Complex.zero_cpow hz0]
  have h12 : ∫ t in (1:ℝ)..2, (t : ℂ) ^ (z - 1) • V0c t = -1 / z - Ib 1 z / z := by
    have hmain := integral_mul_deriv_eq_deriv_mul (a := (1:ℝ)) (b := 2)
      (u := V0c) (u' := fun t => (Db 1 t : ℂ))
      (v := fun t => (t : ℂ) ^ (z - 1 + 1) / (z - 1 + 1)) (v' := fun t => (t : ℂ) ^ (z - 1))
      (fun x _ => by
        have e : (fun y => ((Db 0 y : ℝ) : ℂ)) = V0c := by
          funext y; simp [Db, V0c]
        have := (D_hasDerivAt 0 x).ofReal_comp
        rwa [e] at this)
      (fun x hx => by
        have hx1 : (1:ℝ) ≤ x := by rw [uIcc_of_le (by norm_num)] at hx; exact hx.1
        exact hasDerivAt_ofReal_cpow_const' (by linarith) (fun h => hz0 (by
          rw [show z = z - 1 + 1 by ring, h]; ring)))
      ((Complex.continuous_ofReal.comp (D_continuous 1)).intervalIntegrable _ _)
      (cpow_sub_one_intervalIntegrable hz 1 2)
    simp only [sub_add_cancel] at hmain
    have e1 : ∫ t in (1:ℝ)..2, (t : ℂ) ^ (z - 1) • V0c t =
        ∫ t in (1:ℝ)..2, V0c t * (t : ℂ) ^ (z - 1) := by
      congr 1; funext t; rw [smul_eq_mul, mul_comm]
    have e2 : ∫ t in (1:ℝ)..2, (Db 1 t : ℂ) * ((t : ℂ) ^ z / z) = Ib 1 z / z := by
      unfold Ib
      rw [← intervalIntegral.integral_div]
      congr 1; funext t; ring
    rw [e1, hmain, e2]
    simp only [V0c, V0_zero (show (2:ℝ) ≤ |2| by norm_num), V0_one (show |(1:ℝ)| ≤ 1 by norm_num),
      Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_cpow, one_mul]
    ring
  have hs1 : [[(0:ℝ), 1]] ⊆ [[(0:ℝ), 2]] := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hs2 : [[(1:ℝ), 2]] ⊆ [[(0:ℝ), 2]] := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hII.mono_set hs1) (hII.mono_set hs2), h01, h12]
  unfold Wb
  field_simp
  ring

theorem V0c_mellinConvergent {c : ℝ} (hc : 0 < c) : MellinConvergent V0c (c : ℂ) := by
  unfold MellinConvergent
  have hz : 0 < (c : ℂ).re := by simpa using hc
  have hII : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) • V0c t) volume 0 2 :=
    (cpow_sub_one_intervalIntegrable hz 0 2).mul_continuousOn V0c_continuous.continuousOn
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) • V0c t) (Ioc 0 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hII
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) • V0c t) (Ioi 2) := by
    apply (integrableOn_zero (s := Ioi (2:ℝ)) (μ := volume)).congr_fun _ measurableSet_Ioi
    intro t ht
    have ht2 : (2:ℝ) < t := ht
    have ha : 2 ≤ |t| := by rw [abs_of_pos (by linarith)]; exact ht2.le
    simp only [V0c, V0_zero ha, Complex.ofReal_zero, smul_zero]
  have : Ioi (0:ℝ) = Ioc 0 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [this]
  exact hA.union hB

theorem W_div_bound (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, |z.re| ≤ B → ‖Wb z‖ ≤ K * (1 + z.im ^ 2)⁻¹ := by
  obtain ⟨K, hK, hb⟩ := W_decay 2 B
  refine ⟨K, hK, fun z hz => ?_⟩
  have h1 : 0 < 1 + z.im ^ 2 := by positivity
  have h2 : 1 + z.im ^ 2 ≤ (1 + |z.im|) ^ 2 := by
    nlinarith [abs_nonneg z.im, sq_abs z.im]
  have h3 := hb z hz
  rw [le_mul_inv_iff₀ h1]
  calc ‖Wb z‖ * (1 + z.im ^ 2) ≤ ‖Wb z‖ * (1 + |z.im|) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ K := h3

theorem V0c_verticalIntegrable {c : ℝ} (hc : 0 < c) : VerticalIntegrable (mellin V0c) c := by
  unfold VerticalIntegrable
  have hne : ∀ y : ℝ, (c : ℂ) + y * Complex.I ≠ 0 := fun y h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : (fun y : ℝ => mellin V0c ((c : ℂ) + y * Complex.I)) =
      fun y : ℝ => Wb ((c : ℂ) + y * Complex.I) / ((c : ℂ) + y * Complex.I) := by
    funext y
    exact mellin_V0 (by simpa using hc)
  rw [heq]
  obtain ⟨K, hK, hb⟩ := W_div_bound c
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (K / c)) ?_ ?_
  · exact (Continuous.div (W_continuous.comp (by fun_prop)) (by fun_prop) hne).aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    have hre : |((c : ℂ) + y * Complex.I).re| ≤ c := by simp [abs_of_pos hc]
    have him : ((c : ℂ) + y * Complex.I).im = y := by simp
    have hW := hb _ hre
    rw [him] at hW
    have hz : c ≤ ‖(c : ℂ) + y * Complex.I‖ := by
      have := Complex.abs_re_le_norm ((c : ℂ) + y * Complex.I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at this
      rwa [abs_of_pos hc] at this
    rw [norm_div]
    calc ‖Wb ((c : ℂ) + y * Complex.I)‖ / ‖(c : ℂ) + y * Complex.I‖
        ≤ (K * (1 + y ^ 2)⁻¹) / c := div_le_div₀ (by positivity) hW hc hz
      _ = K / c * (1 + y ^ 2)⁻¹ := by ring

theorem V0_mellinInv {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * π)) • ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + y * Complex.I)) •
      (Wb ((c : ℂ) + y * Complex.I) / ((c : ℂ) + y * Complex.I)) = V0c x := by
  have := mellinInv_mellin_eq c V0c hx (V0c_mellinConvergent hc) (V0c_verticalIntegrable hc)
    V0c_continuous.continuousAt
  rw [← this]
  unfold mellinInv
  congr 2
  funext y
  rw [mellin_V0 (by simpa using hc)]

end Selberg
