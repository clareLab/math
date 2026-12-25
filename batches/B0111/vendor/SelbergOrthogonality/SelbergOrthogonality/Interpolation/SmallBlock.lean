module

public import SelbergOrthogonality.Interpolation.LocalErr
public import SelbergOrthogonality.Interpolation.KernelFull

@[expose] public section

noncomputable section

open Finset Real MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Interpolation

theorem kc_aesm {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) {c : ℝ} (hc : 0 < c) :
    AEStronglyMeasurable (fun t : ℝ => ((recKernel d L e (c * t) : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := by
  have h1 : ContinuousOn (fun t : ℝ => recKernel d L e (c * t)) (Set.Ioi 0) :=
    (recKernel_continuousOn hd hL e).comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mul_pos hc ht)
  exact (Complex.continuous_ofReal.comp_continuousOn h1).aestronglyMeasurable measurableSet_Ioi

theorem kc_integrable {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) {c : ℝ} (hc : 0 < c)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) :
    IntegrableOn (fun t => ((recKernel d L e (c * t) : ℝ) : ℂ) * conj (f t)) (Set.Ioi 0) := by
  obtain ⟨B, hB, hK⟩ := recKernel_bound hd
  refine Integrable.mono' (hf.const_mul (B * (L : ℝ) ^ (1 - constructionEll d) * c ^ (-constructionVarpi)))
    ((kc_aesm hd hL e hc).mul (Complex.continuous_conj.comp_aestronglyMeasurable hfm)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hct : 0 < c * t := mul_pos hc ht0
  rw [norm_mul, Complex.norm_conj]
  have h1 : ‖((recKernel d L e (c * t) : ℝ) : ℂ)‖ ≤
      B * (L : ℝ) ^ (1 - constructionEll d) * (c * t) ^ (-constructionVarpi) := by
    rw [recKernel_ofReal d L e hct]
    exact hK L e hL _ hct
  rw [mul_rpow hc.le ht0.le] at h1
  calc ‖((recKernel d L e (c * t) : ℝ) : ℂ)‖ * ‖f t‖
      ≤ B * (L : ℝ) ^ (1 - constructionEll d) * (c ^ (-constructionVarpi) * t ^ (-constructionVarpi)) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

theorem secant_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (X H y : ℝ) :
    secant (fun x => ∑ i ∈ s, g i x) X H y = ∑ i ∈ s, secant (g i) X H y := by
  simp only [secant, sum_add_distrib, ← sum_sub_distrib, smul_sum]

theorem secant_neg (g : ℝ → ℂ) (X H y : ℝ) : secant (fun x => -g x) X H y = -secant g X H y := by
  simp only [secant, smul_sub, smul_neg]; ring

theorem secant_mul (a : ℂ) (g : ℝ → ℂ) (X H y : ℝ) :
    secant (fun x => a * g x) X H y = a * secant g X H y := by
  simp only [secant, Complex.real_smul]; ring

theorem secK_mul_conj (d L e : ℕ) (f : ℝ → ℂ) (X H t y m : ℝ) :
    secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t) =
      ((recKernel d L e ((m * y) * t) : ℝ) : ℂ) * conj (f t) -
        ((recKernel d L e ((m * X) * t) : ℝ) : ℂ) * conj (f t) -
        (((y - X) / H : ℝ) : ℂ) * (((recKernel d L e ((m * (X + H)) * t) : ℝ) : ℂ) * conj (f t) -
          ((recKernel d L e ((m * X) * t) : ℝ) : ℂ) * conj (f t)) := by
  simp only [secK, Complex.real_smul]
  rw [mul_right_comm m t y, mul_right_comm m t X, mul_right_comm m t (X + H)]
  ring

theorem secK_integrable {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) {m : ℝ} (hm0 : 0 < m)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {X H y : ℝ} (hX : 0 < X)
    (hH : 0 < H) (hy : 0 < y) :
    IntegrableOn (fun t => secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t))
      (Set.Ioi 0) := by
  have hint : ∀ c : ℝ, 0 < c → IntegrableOn
      (fun t => ((recKernel d L e (c * t) : ℝ) : ℂ) * conj (f t)) (Set.Ioi 0) :=
    fun c hc => kc_integrable hd hL e hc hf hfm
  have i1 := hint (m * y) (mul_pos hm0 hy)
  have i2 := hint (m * X) (mul_pos hm0 hX)
  have i3 := hint (m * (X + H)) (mul_pos hm0 (by linarith))
  simp_rw [secK_mul_conj]
  exact (i1.sub i2).sub ((i3.sub i2).const_mul _)

theorem recR_sub_secant {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) (w : ℂ) {m : ℝ} (hm0 : 0 < m)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {X H y : ℝ} (hX : 0 < X) (hH : 0 < H)
    (hy : 0 < y) :
    recR d L e w f (m * y) - secant (fun x => recR d L e w f (m * x)) X H y =
      w * ∫ t in Set.Ioi 0, secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t) := by
  have hint : ∀ c : ℝ, 0 < c → IntegrableOn
      (fun t => ((recKernel d L e (c * t) : ℝ) : ℂ) * conj (f t)) (Set.Ioi 0) :=
    fun c hc => kc_integrable hd hL e hc hf hfm
  have i1 := hint (m * y) (mul_pos hm0 hy)
  have i2 := hint (m * X) (mul_pos hm0 hX)
  have i3 := hint (m * (X + H)) (mul_pos hm0 (by linarith))
  set F : ℝ → ℝ → ℂ := fun c t => ((recKernel d L e (c * t) : ℝ) : ℂ) * conj (f t) with hF
  have j12 : Integrable (fun t => F (m * y) t - F (m * X) t) (volume.restrict (Set.Ioi 0)) :=
    i1.sub i2
  have j32 : Integrable (fun t => F (m * (X + H)) t - F (m * X) t) (volume.restrict (Set.Ioi 0)) :=
    i3.sub i2
  have j : Integrable (fun t => (((y - X) / H : ℝ) : ℂ) * (F (m * (X + H)) t - F (m * X) t))
      (volume.restrict (Set.Ioi 0)) := j32.const_mul _
  have hpt : ∀ t, secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t) =
      (F (m * y) t - F (m * X) t) - (((y - X) / H : ℝ) : ℂ) * (F (m * (X + H)) t - F (m * X) t) :=
    fun t => secK_mul_conj d L e f X H t y m
  simp_rw [hpt]
  rw [integral_sub j12 j, integral_sub i1 i2, integral_const_mul, integral_sub i3 i2]
  simp only [secant, recR, Complex.real_smul]
  ring

theorem small_block_secant {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) (w : ℂ) (hw : ‖w‖ = 1)
    (A : ℕ → ℂ) {M : ℕ} (hM : 0 < M)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {X H G : ℝ} (hX : 0 < X)
    (hH : 0 < H) (_hG : 0 ≤ G)
    (hks : ∀ t y : ℝ, 0 < t → y ∈ Set.Icc X (X + H) →
      ‖∑ m ∈ Ico M (2 * M), A m * secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m‖ ≤
        G * t ^ (-constructionVarpi))
    {y : ℝ} (hy : y ∈ Set.Icc X (X + H)) :
    ‖(fun x => -∑ m ∈ Ico M (2 * M), A m * recR d L e w f (m * x)) y -
      secant (fun x => -∑ m ∈ Ico M (2 * M), A m * recR d L e w f (m * x)) X H y‖ ≤
      G * testNorm constructionVarpi f := by
  have hy0 : 0 < y := hX.trans_le hy.1
  rw [secant_neg, secant_sum]
  simp_rw [secant_mul]
  have hrw : (-∑ m ∈ Ico M (2 * M), A m * recR d L e w f (m * y)) -
      -∑ m ∈ Ico M (2 * M), A m * secant (fun x => recR d L e w f (m * x)) X H y =
      -(w * ∫ t in Set.Ioi 0, (∑ m ∈ Ico M (2 * M),
        A m * secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m) * conj (f t)) := by
    have hm : ∀ m ∈ Ico M (2 * M), (0 : ℝ) < m := fun m hm => by
      have := hM.trans_le (mem_Ico.mp hm).1
      exact_mod_cast this
    have hsK : ∀ m ∈ Ico M (2 * M), IntegrableOn
        (fun t => A m * (secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t)))
          (Set.Ioi 0) := fun m hmem =>
      (secK_integrable hd hL e (hm m hmem) hf hfm hX hH hy0).const_mul (A m)
    have e1 : (fun t => (∑ m ∈ Ico M (2 * M),
        A m * secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m) * conj (f t)) =
        fun t => ∑ m ∈ Ico M (2 * M),
          A m * (secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t)) := by
      funext t; rw [sum_mul]; simp only [mul_assoc]
    have hterm : ∀ m ∈ Ico M (2 * M), A m * recR d L e w f (m * y) -
        A m * secant (fun x => recR d L e w f (m * x)) X H y =
        w * ∫ t in Set.Ioi 0,
          A m * (secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t)) := by
      intro m hmem
      rw [integral_const_mul, ← mul_sub, recR_sub_secant hd hL e w (hm m hmem) hf hfm hX hH hy0]
      ring
    calc (-∑ m ∈ Ico M (2 * M), A m * recR d L e w f (m * y)) -
          -∑ m ∈ Ico M (2 * M), A m * secant (fun x => recR d L e w f (m * x)) X H y
        = -∑ m ∈ Ico M (2 * M), (A m * recR d L e w f (m * y) -
          A m * secant (fun x => recR d L e w f (m * x)) X H y) := by
          rw [sum_sub_distrib]; ring
      _ = -∑ m ∈ Ico M (2 * M), w * ∫ t in Set.Ioi 0,
          A m * (secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m * conj (f t)) := by
          rw [Finset.sum_congr rfl hterm]
      _ = _ := by
          rw [e1, integral_finsetSum (Ico M (2 * M)) hsK, mul_sum]
  rw [hrw, norm_neg, norm_mul, hw, one_mul]
  unfold testNorm
  calc ‖∫ t in Set.Ioi 0, (∑ m ∈ Ico M (2 * M),
        A m * secK (fun v => ((recKernel d L e v : ℝ) : ℂ)) X H t y m) * conj (f t)‖
      ≤ ∫ t in Set.Ioi 0, G * (‖f t‖ * t ^ (-constructionVarpi)) := by
        refine norm_integral_le_of_norm_le (hf.const_mul G) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Complex.norm_conj]
        calc _ ≤ G * t ^ (-constructionVarpi) * ‖f t‖ :=
              mul_le_mul_of_nonneg_right (hks t y ht hy) (norm_nonneg _)
          _ = _ := by ring
    _ = G * ∫ t in Set.Ioi 0, ‖f t‖ * t ^ (-constructionVarpi) := integral_const_mul _ _

end Selberg.Interpolation
