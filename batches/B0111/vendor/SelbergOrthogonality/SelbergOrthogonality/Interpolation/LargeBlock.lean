module

public import SelbergOrthogonality.Interpolation.SmallBlock
public import SelbergOrthogonality.Interpolation.Abel

@[expose] public section

noncomputable section

open Finset Real MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Interpolation

theorem norm_le_of_le_rpow {f : ℝ → ℂ} {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    ‖f t‖ ≤ R ^ constructionVarpi * (‖f t‖ * t ^ (-constructionVarpi)) := by
  have hv : (0 : ℝ) ≤ constructionVarpi := by norm_num [constructionVarpi]
  have h1 : t ^ constructionVarpi ≤ R ^ constructionVarpi := rpow_le_rpow ht.le htR hv
  have h2 : t ^ constructionVarpi * t ^ (-constructionVarpi) = 1 := by
    rw [← rpow_add ht]; simp
  calc ‖f t‖ = t ^ constructionVarpi * (‖f t‖ * t ^ (-constructionVarpi)) := by
        rw [mul_left_comm, h2, mul_one]
    _ ≤ R ^ constructionVarpi * (‖f t‖ * t ^ (-constructionVarpi)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

theorem kap_window_integrable {m B y : ℝ} (hB : 0 < B) (hy : 0 < y) (hmB : 0 < m + B)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) :
    IntegrableOn (fun t => (kap ((t / y - m) / B) : ℂ) * f t) (Set.Ioi 0) := by
  refine Integrable.mono' (hf.const_mul (9 * ((m + B) * y) ^ constructionVarpi)) ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ hfm
    exact (Complex.continuous_ofReal.measurable.comp (kap_measurable.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hk : kap ((t / y - m) / B) = 0
    · rw [hk, abs_zero, zero_mul]; positivity
    · have htR : t ≤ (m + B) * y := by
        by_contra h
        push Not at h
        apply hk
        apply kap_eq_zero_of
        right
        rw [lt_div_iff₀ hB, lt_sub_iff_add_lt, lt_div_iff₀ hy]
        linarith
      have := norm_le_of_le_rpow (f := f) ht0 htR
      calc |kap ((t / y - m) / B)| * ‖f t‖ ≤ 9 * (((m + B) * y) ^ constructionVarpi * (‖f t‖ * t ^ (-constructionVarpi))) :=
            mul_le_mul (abs_kap_le _) this (norm_nonneg _) (by norm_num)
        _ = _ := by ring

theorem large_first (A : ℕ → ℂ) {M : ℕ} (hM : 0 < M) {B : ℝ} (hB : 1 ≤ B) (hBM : B ≤ M)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hS : ∀ a h : ℕ, M ≤ a → a + h ≤ 2 * M → (h : ℝ) ≤ B + 1 → ‖∑ m ∈ Ico a (a + h), A m‖ ≤ Q)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {y : ℝ} (hy : 0 < y) :
    ‖∑ m ∈ Ico M (2 * M), A m *
        ((∫ t in Set.Ioi 0, (kap ((t / y - m) / B) : ℂ) * f t) / (B * y))‖ ≤
      kapWindowBound * Q * (3 * M * y) ^ constructionVarpi / (B * y) * testNorm constructionVarpi f := by
  have hWin := kapWindowBound_nonneg
  have hB0 : 0 < B := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hint : ∀ m ∈ Ico M (2 * M), IntegrableOn
      (fun t => A m * ((kap ((t / y - m) / B) : ℂ) * f t)) (Set.Ioi 0) := by
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact (kap_window_integrable hB0 hy (by linarith) hf hfm).const_mul (A m)
  have hrw : ∑ m ∈ Ico M (2 * M), A m *
      ((∫ t in Set.Ioi 0, (kap ((t / y - m) / B) : ℂ) * f t) / (B * y)) =
      (∫ t in Set.Ioi 0, (∑ m ∈ Ico M (2 * M), (kap ((t / y - m) / B) : ℂ) * A m) * f t) /
        ((B * y : ℝ) : ℂ) := by
    have e1 : (fun t => (∑ m ∈ Ico M (2 * M), (kap ((t / y - m) / B) : ℂ) * A m) * f t) =
        fun t => ∑ m ∈ Ico M (2 * M), A m * ((kap ((t / y - m) / B) : ℂ) * f t) := by
      funext t; rw [sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e1, integral_finsetSum (Ico M (2 * M)) hint, sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]
    push_cast
    ring
  rw [hrw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hB0 hy)]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hB0 hy).le
  unfold testNorm
  calc ‖∫ t in Set.Ioi 0, (∑ m ∈ Ico M (2 * M), (kap ((t / y - m) / B) : ℂ) * A m) * f t‖
      ≤ ∫ t in Set.Ioi 0, kapWindowBound * Q * (3 * M * y) ^ constructionVarpi * (‖f t‖ * t ^ (-constructionVarpi)) := by
        refine norm_integral_le_of_norm_le (hf.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [norm_mul]
        by_cases htR : t ≤ 3 * M * y
        · have h1 := kap_sum_window A (s := t / y) hB hQ hS
          have h2 := norm_le_of_le_rpow (f := f) ht0 htR
          calc _ ≤ kapWindowBound * Q * ((3 * M * y) ^ constructionVarpi * (‖f t‖ * t ^ (-constructionVarpi))) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = _ := by ring
        · push Not at htR
          have hz : ∑ m ∈ Ico M (2 * M), (kap ((t / y - m) / B) : ℂ) * A m = 0 := by
            refine sum_eq_zero fun m hm => ?_
            have hm2 : (m : ℝ) < 2 * M := by exact_mod_cast (mem_Ico.mp hm).2
            rw [kap_eq_zero_of (Or.inr ?_)]
            · simp
            rw [lt_div_iff₀ hB0, lt_sub_iff_add_lt, lt_div_iff₀ hy]
            nlinarith
          rw [hz, norm_zero, zero_mul]
          positivity
    _ = kapWindowBound * Q * (3 * M * y) ^ constructionVarpi * ∫ t in Set.Ioi 0, ‖f t‖ * t ^ (-constructionVarpi) :=
        integral_const_mul _ _

theorem fubini_integrable {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) {m B y : ℝ} (hm : 0 < m)
    (hB : 0 ≤ B) (hy : 0 < y)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) :
    Integrable (Function.uncurry fun (z t : ℝ) =>
        (kap z : ℂ) * (((recKernel d L e (((m + B * z) * y) * t) : ℝ) : ℂ) * conj (f t)))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioi 0))) := by
  obtain ⟨Bk, hBk, hK⟩ := recKernel_bound hd
  have hv : (0 : ℝ) ≤ constructionVarpi := by norm_num [constructionVarpi]
  set c := 9 * (Bk * (L : ℝ) ^ (1 - constructionEll d) * (m * y) ^ (-constructionVarpi)) with hc
  have hdom : Integrable (fun p : ℝ × ℝ => (fun _ : ℝ => c) p.1 * (fun t => ‖f t‖ * t ^ (-constructionVarpi)) p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioi 0))) :=
    Integrable.mul_prod (integrable_const c) hf
  refine Integrable.mono' hdom ?_ ?_
  · rw [Measure.prod_restrict]
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ((recKernel d L e (((m + B * p.1) * y) * p.2) : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi 0) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine (recKernel_continuousOn hd hL e).comp (by fun_prop) ?_
      rintro ⟨z, t⟩ ⟨hz, ht⟩
      have hz0 : 0 ≤ z := hz.1
      have ht0 : 0 < t := ht
      show 0 < ((m + B * z) * y) * t
      have : 0 < m + B * z := by nlinarith
      positivity
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((recKernel d L e (((m + B * p.1) * y) * p.2) : ℝ) : ℂ))
        ((volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi 0)) :=
      hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Ioi)
    have h0 : AEStronglyMeasurable (fun p : ℝ × ℝ => (kap p.1 : ℂ))
        ((volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi 0)) :=
      (Complex.continuous_ofReal.measurable.comp (kap_measurable.comp measurable_fst)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => conj (f p.2))
        ((volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi 0)) := by
      rw [← Measure.prod_restrict]
      exact Complex.continuous_conj.comp_aestronglyMeasurable
        (hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact h0.mul (h1.mul h2)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with p hp
    obtain ⟨z, t⟩ := p
    obtain ⟨hz, ht⟩ := hp
    have hz0 : 0 ≤ z := hz.1
    have ht0 : 0 < t := ht
    simp only [Function.uncurry_apply_pair]
    have hmz : m ≤ m + B * z := by nlinarith
    have harg : 0 < ((m + B * z) * y) * t := by
      have : 0 < m + B * z := by linarith
      positivity
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖((recKernel d L e (((m + B * z) * y) * t) : ℝ) : ℂ)‖ ≤
        Bk * (L : ℝ) ^ (1 - constructionEll d) * (((m + B * z) * y) * t) ^ (-constructionVarpi) := by
      rw [recKernel_ofReal d L e harg]
      exact hK L e hL _ harg
    have hmono : (((m + B * z) * y) * t) ^ (-constructionVarpi) ≤ (m * y) ^ (-constructionVarpi) * t ^ (-constructionVarpi) := by
      rw [← mul_rpow (by positivity) ht0.le]
      exact rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    have hk' : ‖((recKernel d L e (((m + B * z) * y) * t) : ℝ) : ℂ)‖ ≤
        Bk * (L : ℝ) ^ (1 - constructionEll d) * ((m * y) ^ (-constructionVarpi) * t ^ (-constructionVarpi)) :=
      hk.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    calc |kap z| * (‖((recKernel d L e (((m + B * z) * y) * t) : ℝ) : ℂ)‖ * ‖f t‖)
        ≤ 9 * ((Bk * (L : ℝ) ^ (1 - constructionEll d) * ((m * y) ^ (-constructionVarpi) * t ^ (-constructionVarpi))) * ‖f t‖) :=
          mul_le_mul (abs_kap_le z) (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))
            (by positivity) (by norm_num)
      _ = c * (‖f t‖ * t ^ (-constructionVarpi)) := by rw [hc]; ring

theorem large_second_term {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) (w : ℂ) {m B y : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hy : 0 < y)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) :
    (∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) * recR d L e w f ((m + B * z) * y)) - recR d L e w f (m * y) =
      w * ∫ t in Set.Ioi 0, delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m * conj (f t) ∧
    IntegrableOn (fun t => delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m * conj (f t))
      (Set.Ioi 0) := by
  have hF := fubini_integrable hd hL e hm hB hy hf hfm
  have hswap := integral_integral_swap hF
  have hR : (fun t => ∫ z in Set.Icc (0 : ℝ) 1,
      (kap z : ℂ) * (((recKernel d L e (((m + B * z) * y) * t) : ℝ) : ℂ) * conj (f t))) =
      fun t => (∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) *
        ((recKernel d L e ((y * t) * (m + B * z)) : ℝ) : ℂ)) * conj (f t) := by
    funext t
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [show ((m + B * z) * y) * t = (y * t) * (m + B * z) by ring]
    ring
  have hint1 : IntegrableOn (fun t => (∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) *
      ((recKernel d L e ((y * t) * (m + B * z)) : ℝ) : ℂ)) * conj (f t)) (Set.Ioi 0) := by
    have := hF.integral_prod_right
    simp only [Function.uncurry_apply_pair] at this
    rw [hR] at this
    exact this
  have hint2 : IntegrableOn (fun t => ((recKernel d L e ((m * y) * t) : ℝ) : ℂ) * conj (f t))
      (Set.Ioi 0) := kc_integrable hd hL e (mul_pos hm hy) hf hfm
  have hpt : ∀ t, delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m * conj (f t) =
      (∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) *
        ((recKernel d L e ((y * t) * (m + B * z)) : ℝ) : ℂ)) * conj (f t) -
      ((recKernel d L e ((m * y) * t) : ℝ) : ℂ) * conj (f t) := by
    intro t
    simp only [delK]
    rw [show y * t * m = m * y * t by ring]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hpt]
    rw [integral_sub hint1 hint2]
    have hz : ∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) * recR d L e w f ((m + B * z) * y) =
        w * ∫ z in Set.Icc (0 : ℝ) 1, ∫ t in Set.Ioi 0,
          (kap z : ℂ) * (((recKernel d L e (((m + B * z) * y) * t) : ℝ) : ℂ) * conj (f t)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [recR]
      rw [integral_const_mul]
      ring
    rw [hz, hswap, hR]
    simp only [recR]
    ring
  · simp_rw [hpt]
    exact hint1.sub hint2

theorem large_second {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) (w : ℂ) (hw : ‖w‖ = 1)
    (A : ℕ → ℂ) {M : ℕ} (hM : 0 < M) {B : ℝ} (hB : 0 ≤ B)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {y G : ℝ} (hy : 0 < y)
    (hks : ∀ t : ℝ, 0 < t →
      ‖∑ m ∈ Ico M (2 * M), A m * delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m‖ ≤
        G * t ^ (-constructionVarpi)) :
    ‖∑ m ∈ Ico M (2 * M), A m *
        ((∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) * recR d L e w f ((m + B * z) * y)) -
          recR d L e w f (m * y))‖ ≤ G * testNorm constructionVarpi f := by
  have hm : ∀ m ∈ Ico M (2 * M), (0 : ℝ) < m := fun m hm => by
    have := hM.trans_le (mem_Ico.mp hm).1
    exact_mod_cast this
  have hrw : ∑ m ∈ Ico M (2 * M), A m *
      ((∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) * recR d L e w f ((m + B * z) * y)) -
        recR d L e w f (m * y)) =
      w * ∫ t in Set.Ioi 0, (∑ m ∈ Ico M (2 * M),
        A m * delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m) * conj (f t) := by
    have e1 : (fun t => (∑ m ∈ Ico M (2 * M),
        A m * delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m) * conj (f t)) =
        fun t => ∑ m ∈ Ico M (2 * M),
          A m * (delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m * conj (f t)) := by
      funext t; rw [sum_mul]; simp only [mul_assoc]
    rw [e1, integral_finsetSum (Ico M (2 * M))
      (fun m hmem => ((large_second_term hd hL e w (hm m hmem) hB hy hf hfm).2).const_mul (A m)),
      mul_sum]
    refine Finset.sum_congr rfl fun m hmem => ?_
    rw [(large_second_term hd hL e w (hm m hmem) hB hy hf hfm).1, integral_const_mul]
    ring
  rw [hrw, norm_mul, hw, one_mul]
  unfold testNorm
  calc ‖∫ t in Set.Ioi 0, (∑ m ∈ Ico M (2 * M),
        A m * delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) B (y * t) m) * conj (f t)‖
      ≤ ∫ t in Set.Ioi 0, G * (‖f t‖ * t ^ (-constructionVarpi)) := by
        refine norm_integral_le_of_norm_le (hf.const_mul G) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Complex.norm_conj]
        calc _ ≤ G * t ^ (-constructionVarpi) * ‖f t‖ :=
              mul_le_mul_of_nonneg_right (hks t ht) (norm_nonneg _)
          _ = _ := by ring
    _ = G * ∫ t in Set.Ioi 0, ‖f t‖ * t ^ (-constructionVarpi) := integral_const_mul _ _

end Selberg.Interpolation
