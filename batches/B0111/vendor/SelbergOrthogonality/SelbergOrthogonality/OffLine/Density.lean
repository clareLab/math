module

public import SelbergOrthogonality.OffLine.Cluster
public import SelbergOrthogonality.OffLine.Primitive
public import SelbergOrthogonality.DensityUpper.Main

@[expose] public section

noncomputable section

open Metric Set Filter Complex MeasureTheory

namespace Selberg

theorem measure_lower {F : ℝ → ℝ} (hF : Continuous F) {a₁ b₁ a₂ b₂ lam X Y : ℝ}
    (h₁ : a₂ ≤ a₁) (h₂ : a₁ ≤ b₁) (h₃ : b₁ ≤ b₂) (hlam : 0 ≤ lam) (hY : 0 < Y)
    (hX : X ≤ ∫ t in a₁..b₁, F t) (hYb : ∫ t in a₂..b₂, F t ^ 2 ≤ Y)
    (hXl : 0 < X - lam * (b₁ - a₁)) :
    (X - lam * (b₁ - a₁)) ^ 2 / Y ≤ volume.real (Ioc a₁ b₁ ∩ {t | lam ≤ F t}) := by
  have hEm : MeasurableSet {t | lam ≤ F t} := measurableSet_le measurable_const hF.measurable
  have hint : IntegrableOn F (Ioc a₁ b₁) := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit := integral_inter_add_sdiff hEm hint
  rw [intervalIntegral.integral_of_le h₂] at hX
  have hfinIoc : volume (Ioc a₁ b₁) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hdiff : ∫ t in Ioc a₁ b₁ \ {t | lam ≤ F t}, F t ≤ lam * (b₁ - a₁) := by
    have hfin : volume (Ioc a₁ b₁ \ {t | lam ≤ F t}) ≠ ⊤ :=
      ne_top_of_le_ne_top hfinIoc (measure_mono sdiff_subset)
    calc ∫ t in Ioc a₁ b₁ \ {t | lam ≤ F t}, F t
        ≤ ∫ t in Ioc a₁ b₁ \ {t | lam ≤ F t}, lam :=
          setIntegral_mono_on (hint.mono_set sdiff_subset) (integrableOn_const hfin)
            (measurableSet_Ioc.diff hEm) (fun t ht => (not_le.mp ht.2).le)
      _ = volume.real (Ioc a₁ b₁ \ {t | lam ≤ F t}) * lam := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ volume.real (Ioc a₁ b₁) * lam := by
          gcongr
          exact sdiff_subset
      _ = lam * (b₁ - a₁) := by rw [Real.volume_real_Ioc_of_le h₂, mul_comm]
  set E := Ioc a₁ b₁ ∩ {t | lam ≤ F t} with hEdef
  set X' := X - lam * (b₁ - a₁) with hX'def
  have hE : X' ≤ ∫ t in E, F t := by linarith
  have hEsub : E ⊆ Ioc a₂ b₂ := fun t ht => ⟨h₁.trans_lt ht.1.1, ht.1.2.trans h₃⟩
  have hfinE : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono hEsub)
  have hEmeas : MeasurableSet E := measurableSet_Ioc.inter hEm
  have hint2 : IntegrableOn (fun t => F t ^ 2) (Ioc a₂ b₂) :=
    (hF.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  set μ := Y / X' with hμdef
  have hμ : 0 < μ := div_pos hY hXl
  have hE2 : ∫ t in E, F t ≤ μ / 2 * volume.real E + (∫ t in E, F t ^ 2) / (2 * μ) := by
    calc ∫ t in E, F t ≤ ∫ t in E, (μ / 2 + F t ^ 2 / (2 * μ)) := by
          apply setIntegral_mono_on (hint.mono_set inter_subset_left) _ hEmeas
          · intro t _
            have h0 : 0 ≤ (F t - μ) ^ 2 := sq_nonneg _
            rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
            nlinarith
          · exact (integrableOn_const hfinE).add ((hint2.mono_set hEsub).div_const _)
      _ = μ / 2 * volume.real E + (∫ t in E, F t ^ 2) / (2 * μ) := by
          rw [integral_add (integrableOn_const hfinE) ((hint2.mono_set hEsub).div_const _),
            setIntegral_const, smul_eq_mul, integral_div]
          ring
  have hE3 : ∫ t in E, F t ^ 2 ≤ Y := by
    calc ∫ t in E, F t ^ 2 ≤ ∫ t in Ioc a₂ b₂, F t ^ 2 :=
          setIntegral_mono_set hint2 (ae_of_all _ fun t => sq_nonneg (F t))
            (ae_of_all _ hEsub)
      _ = ∫ t in a₂..b₂, F t ^ 2 :=
          (intervalIntegral.integral_of_le (h₁.trans (h₂.trans h₃))).symm
      _ ≤ Y := hYb
  have hE4 : (∫ t in E, F t ^ 2) / (2 * μ) ≤ Y / (2 * μ) :=
    div_le_div_of_nonneg_right hE3 (by positivity)
  have hYμ : Y / (2 * μ) = X' / 2 := by
    rw [hμdef]
    field_simp
  have key : X' / 2 ≤ μ / 2 * volume.real E := by linarith
  rw [hμdef, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at key
  rw [div_le_iff₀ hY]
  nlinarith

theorem count_integral {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤)
    (S : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ ρ, 0 ≤ w ρ) {L : ℝ}
    (hL : ∀ t ∈ E, L ≤ ∑ ρ ∈ S, w ρ * (Ioo (ρ.im - 2) (ρ.im + 2)).indicator 1 t) :
    L * volume.real E ≤ 4 * ∑ ρ ∈ S, w ρ := by
  have hind (ρ : ℂ) : Integrable ((Ioo (ρ.im - 2) (ρ.im + 2)).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  have hsumint : Integrable (fun t => ∑ ρ ∈ S, w ρ * (Ioo (ρ.im - 2) (ρ.im + 2)).indicator 1 t) :=
    integrable_finsetSum S fun ρ _ => (hind ρ).const_mul (w ρ)
  have hEint : Integrable (E.indicator (fun _ => L)) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hEfin)
  have hle : E.indicator (fun _ => L) ≤
      fun t => ∑ ρ ∈ S, w ρ * (Ioo (ρ.im - 2) (ρ.im + 2)).indicator 1 t := by
    intro t
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht]
      exact hL t ht
    · rw [indicator_of_notMem ht]
      exact Finset.sum_nonneg fun ρ _ => mul_nonneg (hw ρ) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have h1 := integral_mono hEint hsumint hle
  rw [integral_indicator_const _ hE, smul_eq_mul, integral_finsetSum S fun ρ _ =>
    (hind ρ).const_mul (w ρ)] at h1
  calc L * volume.real E = volume.real E * L := mul_comm _ _
    _ ≤ ∑ ρ ∈ S, ∫ t, w ρ * (Ioo (ρ.im - 2) (ρ.im + 2)).indicator 1 t := h1
    _ = ∑ ρ ∈ S, w ρ * 4 := by
        apply Finset.sum_congr rfl
        intro ρ _
        rw [integral_const_mul, integral_indicator_one measurableSet_Ioo,
          Real.volume_real_Ioo_of_le (by linarith)]
        ring
    _ = 4 * ∑ ρ ∈ S, w ρ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem cluster_count {g : ℂ → ℂ} (hg : Differentiable ℂ g) (S : Finset ℂ) {t R b : ℝ}
    (hRb : R ≤ 2 - b) (hR2 : R ≤ 2)
    (hS : ∀ ρ : ℂ, g ρ = 0 → b < ρ.re → |ρ.im - t| < 2 → ρ ∈ S) :
    ((∑ᶠ u, MeromorphicOn.divisor (fun z => g (2 + t * I + z)) (ball 0 R) u : ℤ) : ℝ) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ) * (Ioo (ρ.im - 2) (ρ.im + 2)).indicator 1 t := by
  set f : ℂ → ℂ := fun z => g (2 + t * I + z) with hfdef
  have hf : Differentiable ℂ f := by
    have := hg
    rw [hfdef]
    fun_prop
  have hfin : (Function.support (MeromorphicOn.divisor f (ball 0 R))).Finite :=
    MeromorphicOn.divisor_ball_support_finite (fun z _ => (hf.analyticAt z).meromorphicAt)
  set s := hfin.toFinset with hsdef
  have hsupp : Function.support (MeromorphicOn.divisor f (ball 0 R)) ⊆ ↑s := by simp [s]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  push_cast
  have hmem : ∀ u ∈ s, u ∈ ball (0:ℂ) R ∧ g (2 + t * I + u) = 0 := by
    intro u hu
    have hu' : MeromorphicOn.divisor f (ball 0 R) u ≠ 0 := by simpa [s] using hu
    exact zero_of_divisor_ne_zero hf hu'
  have hord : ∀ u ∈ s, ((MeromorphicOn.divisor f (ball 0 R) u : ℤ) : ℝ) =
      (analyticOrderNatAt g (2 + t * I + u) : ℝ) := by
    intro u hu
    rw [divisor_eq_orderNat (fun z _ => hf.analyticAt z) (hmem u hu).1]
    have e : analyticOrderAt f u = analyticOrderAt g (2 + t * I + u) :=
      analyticOrderAt_comp_of_deriv_ne_zero (f := g) (g := fun z => 2 + t * I + z) (z₀ := u)
        (by fun_prop) (by simp)
    simp [analyticOrderNatAt, e]
  have hloc : ∀ u ∈ s, b < (2 + t * I + u).re ∧ |(2 + t * I + u).im - t| < 2 := by
    intro u hu
    have hun : ‖u‖ < R := mem_ball_zero_iff.mp (hmem u hu).1
    have hre := abs_lt.mp ((Complex.abs_re_le_norm u).trans_lt hun)
    have him := (Complex.abs_im_le_norm u).trans_lt hun
    constructor
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
      linarith [hre.1]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
      linarith
  calc ∑ u ∈ s, ((MeromorphicOn.divisor f (ball 0 R) u : ℤ) : ℝ)
      = ∑ u ∈ s, (analyticOrderNatAt g (2 + t * I + u) : ℝ) := Finset.sum_congr rfl hord
    _ = ∑ ρ ∈ s.image (fun u => 2 + t * I + u), (analyticOrderNatAt g ρ : ℝ) := by
        rw [Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
    _ = ∑ ρ ∈ s.image (fun u => 2 + t * I + u),
          (analyticOrderNatAt g ρ : ℝ) * (Ioo (ρ.im - 2) (ρ.im + 2)).indicator 1 t := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hρ
        have h2 := abs_lt.mp (hloc u hu).2
        rw [indicator_of_mem (show t ∈ Ioo _ _ from ⟨by linarith [h2.2], by linarith [h2.1]⟩),
          Pi.one_apply, mul_one]
    _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ) * (Ioo (ρ.im - 2) (ρ.im + 2)).indicator 1 t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hρ
          exact hS _ (hmem u hu).2 (hloc u hu).1 (hloc u hu).2
        · intro ρ _ _
          exact mul_nonneg (Nat.cast_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem zeros_rect_finite {g : ℂ → ℂ} (hg : Differentiable ℂ g) {z₁ : ℂ} (h1 : g z₁ ≠ 0)
    (hre : ∀ ρ, g ρ = 0 → ρ.re ≤ 1) (b T : ℝ) :
    {ρ : ℂ | g ρ = 0 ∧ b ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T}.Finite := by
  set M : ℝ := |b| + 1 + 2 * |T|
  have hfin := (MeromorphicOn.divisor g (closedBall (0:ℂ) M)).finiteSupport
    (isCompact_closedBall 0 M)
  apply hfin.subset
  rintro ρ ⟨h0, hb, hT1, hT2⟩
  have hρM : ρ ∈ closedBall (0:ℂ) M := by
    rw [mem_closedBall_zero_iff]
    have h1' := hre ρ h0
    have hre' : |ρ.re| ≤ |b| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le b, le_abs_self b]
    have him' : |ρ.im| ≤ 2 * |T| := by
      rw [abs_le]
      constructor <;> cases abs_cases T <;> linarith
    calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
      _ ≤ M := by simp only [M]; linarith
  exact divisor_ne_zero_of_zero hg h1 hρM h0

theorem zeroCount_eq_sum {g : ℂ → ℂ} {b T : ℝ}
    (hfin : {ρ : ℂ | g ρ = 0 ∧ b ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T}.Finite) :
    zeroCount g b T = ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt g ρ : ℝ) := by
  unfold zeroCount
  exact finsum_mem_eq_finite_toFinset_sum _ hfin

theorem density_algebra {P Q C₃ c₁ η L X' V Z : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q) (hC₃ : 0 < C₃)
    (hc₁ : 0 < c₁) (hη : 0 < η) (hL : 0 < L) (hX' : c₁ / 2 * P ≤ X')
    (hV : X' ^ 2 / (C₃ * Q) ≤ V) (hZ : η * L * V ≤ 4 * Z) :
    η * c₁ ^ 2 / (16 * C₃) * (P ^ 2 / Q) * L ≤ Z := by
  have h0 : 0 ≤ c₁ / 2 * P := by positivity
  have hsq : (c₁ / 2 * P) ^ 2 ≤ X' ^ 2 := pow_le_pow_left₀ h0 hX' 2
  have h1 : (c₁ / 2 * P) ^ 2 / (C₃ * Q) ≤ V :=
    (div_le_div_of_nonneg_right hsq (by positivity)).trans hV
  have e : η * c₁ ^ 2 / (16 * C₃) * (P ^ 2 / Q) * L =
      η * L / 4 * ((c₁ / 2 * P) ^ 2 / (C₃ * Q)) := by
    field_simp
    ring
  rw [e]
  calc η * L / 4 * ((c₁ / 2 * P) ^ 2 / (C₃ * Q)) ≤ η * L / 4 * V :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ Z := by linarith

theorem eventually_small_power {lam κ c : ℝ} (hc : 0 < c) (h : lam + 1 < κ) :
    ∀ᶠ T : ℝ in atTop, T ^ lam * (4 / 5 * T) ≤ c / 2 * T ^ κ := by
  have ht := tendsto_rpow_neg_atTop (show 0 < κ - (lam + 1) by linarith)
  filter_upwards [ht.eventually (eventually_le_nhds (show (0:ℝ) < 5 * c / 8 by positivity)),
    eventually_gt_atTop (0:ℝ)] with T hT hT0
  have e1 : T ^ lam * (4 / 5 * T) = 4 / 5 * T ^ (lam + 1) := by
    rw [Real.rpow_add_one hT0.ne']
    ring
  have e2 : T ^ (lam + 1) = T ^ κ * T ^ (-(κ - (lam + 1))) := by
    rw [← Real.rpow_add hT0]
    congr 1
    ring
  rw [e1, e2]
  have hκ : 0 < T ^ κ := Real.rpow_pos_of_pos hT0 κ
  nlinarith

theorem Continuation.zeroCount_lower {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}
    (h : Continuation a A 0 g) (hSa : SelbergClass a) {d : ℕ} (hd : 5 ≤ d)
    (hA : A.degree = d) (hM : SignedMean a d (tau d)) {b : ℝ} (hb₀ : 1 / 2 ≤ b)
    (hb₁ : b < 1 - 1 / d - tau d) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      c * T ^ (1 - d * tau d - ε) * Real.log T ≤ zeroCount g b T := by
  have ⟨ha1, hR, he, _⟩ := hSa
  obtain ⟨hτ0, hdτ⟩ := tau_bounds hd
  have hd0 : (0:ℝ) < d := by have : (5:ℝ) ≤ d := by exact_mod_cast hd
                             linarith
  have hd1 : 0 < 1 / (d:ℝ) := by positivity
  set σ : ℝ := (b + (1 - 1 / d - tau d)) / 2 with hσdef
  have hbσ : b < σ := by rw [hσdef]; linarith
  have hσ₁ : σ < 1 - 1 / d - tau d := by rw [hσdef]; linarith
  have hσ₀ : 1 / 2 ≤ σ := by linarith
  have hσ1 : σ < 1 := by linarith
  set κ : ℝ := 1 / 2 + (d:ℝ) / 2 * (1 - tau d - σ) with hκdef
  have hdσ : 1 < (d:ℝ) * (1 - tau d - σ) := by
    have h1 : 1 / (d:ℝ) < 1 - tau d - σ := by linarith
    rw [div_lt_iff₀ hd0] at h1
    linarith
  have hκ : 1 < κ := by rw [hκdef]; linarith
  set lam : ℝ := (κ - 1) / 2 with hlamdef
  have hlam : 0 < lam := by rw [hlamdef]; linarith
  obtain ⟨c₁, hc₁, hmean⟩ := h.meanbig ha1 hR hd hA hM hσ₀ hσ₁
  obtain ⟨C₂, hC₂⟩ := h.rd_moments_line ha1 hR hσ₀ hσ1 hε
  set C₃ : ℝ := max C₂ 1 with hC₃def
  have hC₃ : 0 < C₃ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨η, hη, hcl⟩ := h.cluster ha1 hR he (by linarith : (0:ℝ) ≤ b) hbσ hσ1.le hlam
  have hre : ∀ ρ, g ρ = 0 → ρ.re ≤ 1 := fun ρ h0 => by
    by_contra hlt
    push Not at hlt
    exact h.ne_zero_right he hlt h0
  obtain ⟨K₁, _, hlow⟩ := h.norm_lower he
  have hg2 : g 2 ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le (hlow 2 (by simp)))
  have hmax : max 1 (A.degree * (1 - σ)) = (d:ℝ) * (1 - σ) := by
    rw [hA]
    apply max_eq_right
    nlinarith
  refine ⟨η * c₁ ^ 2 / (16 * C₃), by positivity, ?_⟩
  have hsm := eventually_small_power hc₁ (show lam + 1 < κ by rw [hlamdef]; linarith)
  filter_upwards [hmean, hcl, hsm, eventually_ge_atTop (20:ℝ)] with T hTm hTc hTs hT20
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  set F : ℝ → ℝ := fun t => ‖g (line σ t)‖ with hFdef
  have hF : Continuous F := (h.entire.continuous.comp (continuous_line σ)).norm
  set Q : ℝ := T ^ ((d:ℝ) * (1 - σ) + ε) with hQdef
  have hQ : 0 < Q := Real.rpow_pos_of_pos hT0 _
  have hYb : ∫ t in T..2 * T, F t ^ 2 ≤ C₃ * Q := by
    have hh := hC₂ T (by linarith)
    rw [hmax] at hh
    simp only [value, pow_zero, div_one] at hh
    calc ∫ t in T..2 * T, F t ^ 2 ≤ C₂ * Q := hh
      _ ≤ C₃ * Q := mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le
  have hwidth : 19 * T / 10 - 11 * T / 10 = 4 / 5 * T := by ring
  have hXl : c₁ / 2 * T ^ κ ≤ c₁ * T ^ κ - T ^ lam * (19 * T / 10 - 11 * T / 10) := by
    rw [hwidth]
    linarith
  have hκpos : 0 < T ^ κ := Real.rpow_pos_of_pos hT0 κ
  have hml := measure_lower hF (a₁ := 11 * T / 10) (b₁ := 19 * T / 10) (a₂ := T) (b₂ := 2 * T)
    (lam := T ^ lam) (X := c₁ * T ^ κ) (Y := C₃ * Q) (by linarith) (by linarith) (by linarith)
    (Real.rpow_pos_of_pos hT0 lam).le (mul_pos hC₃ hQ) hTm hYb
    (lt_of_lt_of_le (mul_pos (half_pos hc₁) hκpos) hXl)
  set E := Ioc (11 * T / 10) (19 * T / 10) ∩ {t | T ^ lam ≤ F t} with hEdef
  have hEm : MeasurableSet E :=
    measurableSet_Ioc.inter (measurableSet_le measurable_const hF.measurable)
  have hEfin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_left)
  have hfin := zeros_rect_finite h.entire hg2 hre b T
  have hZ := zeroCount_eq_sum hfin
  have hcount : η * Real.log T * volume.real E ≤ 4 * zeroCount g b T := by
    rw [hZ]
    apply count_integral hEm hEfin hfin.toFinset (fun ρ => (analyticOrderNatAt g ρ : ℝ))
      (fun ρ => Nat.cast_nonneg _)
    intro t ht
    have ht1 := ht.1
    have ht2 : T ^ lam ≤ ‖g (line σ t)‖ := ht.2
    have htT : |t| ≤ 2 * T := by
      rw [abs_le]
      constructor <;> linarith [ht1.1, ht1.2]
    obtain ⟨R, _, hRb, hR2, hm⟩ := hTc t htT ht2
    refine hm.trans (cluster_count h.entire hfin.toFinset hRb.le hR2 ?_)
    intro ρ h0 hbρ him
    have him' := abs_lt.mp him
    rw [Set.Finite.mem_toFinset]
    refine ⟨h0, hbρ.le, ?_, ?_⟩ <;> linarith [ht1.1, ht1.2, him'.1, him'.2]
  have hexp : T ^ (1 - (d:ℝ) * tau d - ε) = (T ^ κ) ^ 2 / Q := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_sub hT0]
    congr 1
    rw [hκdef]
    push_cast
    ring
  rw [hexp]
  exact density_algebra hκpos.le hQ hC₃ hc₁ hη hL hXl hml hcount

theorem eventually_rpow_log_dom {c C a e : ℝ} (hc : 0 < c) (hae : e < a) :
    ∀ᶠ T : ℝ in atTop, C * T ^ e ≤ c / 2 * T ^ a * Real.log T := by
  have ht := tendsto_rpow_neg_atTop (show 0 < a - e by linarith)
  have hK : 0 < c / (2 * (|C| + 1)) := by positivity
  filter_upwards [ht.eventually (eventually_le_nhds hK), eventually_ge_atTop (Real.exp 1)]
    with T hT hTe
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hTe
  have hlog : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have ha : 0 < T ^ a := Real.rpow_pos_of_pos hT0 a
  have e1 : T ^ e = T ^ a * T ^ (-(a - e)) := by
    rw [← Real.rpow_add hT0]
    congr 1
    ring
  have hC : C * T ^ e ≤ |C| * T ^ e :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hT0.le e)
  have h2 : |C| * T ^ (-(a - e)) ≤ c / 2 := by
    calc |C| * T ^ (-(a - e)) ≤ |C| * (c / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_left hT (abs_nonneg C)
      _ ≤ c / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg C]
  calc C * T ^ e ≤ |C| * T ^ e := hC
    _ = T ^ a * (|C| * T ^ (-(a - e))) := by rw [e1]; ring
    _ ≤ T ^ a * (c / 2) := mul_le_mul_of_nonneg_left h2 ha.le
    _ = c / 2 * T ^ a * 1 := by ring
    _ ≤ c / 2 * T ^ a * Real.log T := mul_le_mul_of_nonneg_left hlog (by positivity)

theorem Continuation.densityZeros {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g) (hSa : SelbergClass a) {d : ℕ} (hd : 5 ≤ d)
    (hA : A.degree = d) (hM : SignedMean a d (tau d)) : DensityZeros d a := by
  obtain ⟨hτ0, hdτ⟩ := tau_bounds hd
  have hd5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hcount : ∀ b : ℝ, 1 / 2 ≤ b → b < 1 - 1 / d - tau d → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ T : ℝ in atTop,
        c * T ^ (1 - d * tau d - ε) * Real.log T ≤ zeroCount g b T - zeroCount g 1 T := by
    intro b hb₀ hb₁ ε hε
    have hε' : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    obtain ⟨c, hc, hlow⟩ := h.zeroCount_lower hSa hd hA hM hb₀ hb₁ hε'
    obtain ⟨C, hC⟩ := densityUpper_proved a hSa d ⟨A, 0, g, h, hA⟩ A 0 g h 1 (by norm_num) le_rfl (1 / 8)
      (by norm_num)
    have hexp : (1:ℝ) / 8 < 1 - d * tau d - min ε (1 / 4) := by
      have := min_le_right ε (1 / 4)
      linarith
    refine ⟨c / 2, by positivity, ?_⟩
    filter_upwards [hlow, hC, eventually_rpow_log_dom (C := C) hc hexp,
      eventually_ge_atTop (1:ℝ)] with T hT1 hT2 hT3 hT4
    have hT0 : 0 < T := by linarith
    norm_num at hT2
    have hlog : 0 ≤ Real.log T := Real.log_nonneg hT4
    have hpow : T ^ (1 - d * tau d - ε) ≤ T ^ (1 - d * tau d - min ε (1 / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hT4 (by linarith [min_le_left ε (1 / 4)])
    have h5 : c / 2 * T ^ (1 - d * tau d - ε) * Real.log T ≤
        c / 2 * T ^ (1 - d * tau d - min ε (1 / 4)) * Real.log T := by
      gcongr
    have e6 : c * T ^ (1 - d * tau d - min ε (1 / 4)) * Real.log T =
        2 * (c / 2 * T ^ (1 - d * tau d - min ε (1 / 4)) * Real.log T) := by ring
    linarith
  refine ⟨g, h.entire, fun s hs => by simpa using h.series s hs, hcount, ?_, ?_⟩
  · intro b hb
    have hhalf := half_lt_strip hd
    set b' : ℝ := (max b (1 / 2) + (1 - 1 / d - tau d)) / 2 with hb'def
    have hmax : max b (1 / 2) < 1 - 1 / d - tau d := max_lt hb hhalf
    have hb'₀ : 1 / 2 ≤ b' := by
      have := le_max_right b (1 / 2)
      rw [hb'def]
      linarith
    have hb'₁ : b' < 1 - 1 / d - tau d := by rw [hb'def]; linarith
    have hbb' : b < b' := by
      have := le_max_left b (1 / 2)
      rw [hb'def]
      linarith
    have hb'1 : b' < 1 := by
      have : 0 < 1 / (d:ℝ) := by positivity
      linarith
    intro hfin
    obtain ⟨M, hM'⟩ := (hfin.image Complex.im).bddAbove
    obtain ⟨c, hc, hlow⟩ := hcount b' hb'₀ hb'₁ 1 one_pos
    obtain ⟨T, hT, hTM⟩ := (hlow.and (eventually_gt_atTop (max M 1))).exists
    have hT1 : 1 < T := lt_of_le_of_lt (le_max_right _ _) hTM
    have hTM' : M < T := lt_of_le_of_lt (le_max_left _ _) hTM
    have heq : zeroCount g b' T = zeroCount g 1 T := by
      unfold zeroCount
      apply finsum_congr
      intro ρ
      have hiff : (g ρ = 0 ∧ b' ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) ↔
          (g ρ = 0 ∧ 1 ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) := by
        constructor
        · rintro ⟨h0, h1, h2, h3⟩
          refine ⟨h0, ?_, h2, h3⟩
          by_contra hlt
          push Not at hlt
          have hmem : ρ ∈ {ρ : ℂ | g ρ = 0 ∧ b < ρ.re ∧ ρ.re < 1} := ⟨h0, by linarith, hlt⟩
          have := hM' ⟨ρ, hmem, rfl⟩
          linarith
        · rintro ⟨h0, h1, h2, h3⟩
          exact ⟨h0, by linarith, h2, h3⟩
      rw [hiff]
    rw [heq, sub_self] at hT
    have hT0 : 0 < T := by linarith
    have : 0 < c * T ^ (1 - d * tau d - 1) * Real.log T :=
      mul_pos (mul_pos hc (Real.rpow_pos_of_pos hT0 _)) (Real.log_pos hT1)
    linarith
  · intro hDH
    set b : ℝ := 1 - 2 / d with hbdef
    have hb₀ : 1 / 2 ≤ b := by
      rw [hbdef]
      have : 2 / (d:ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd5
      linarith
    have hτd : tau d < 1 / d := by
      rw [lt_div_iff₀ hd0]
      linarith
    have hb₁ : b < 1 - 1 / d - tau d := by
      rw [hbdef]
      have : 1 / (d:ℝ) + 1 / d = 2 / d := by ring
      linarith
    obtain ⟨c, hc, hlow⟩ := hcount b hb₀ hb₁ (1 / 100) (by norm_num)
    obtain ⟨C, hC⟩ := hDH (1 / 100) (by norm_num)
    have h4d : 4 / (d:ℝ) ≤ 4 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd5
    set κ : ℝ := 1 - d * tau d - 1 / 100 with hκdef
    set δ : ℝ := κ - (2 * (1 - (1 - 2 / (d:ℝ))) + 1 / 100) with hδdef
    have hδ : 0 < δ := by
      rw [hδdef, hκdef]
      have : 2 * (1 - (1 - 2 / (d:ℝ))) = 4 / d := by ring
      linarith
    apply eventually_rpow_contra hc hδ (C := C) (κ := κ)
    filter_upwards [hlow, hC, eventually_ge_atTop (Real.exp 1)] with T hT1 hT2 hT3
    have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT3
    have hlog : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      exact hT3
    have hz1 := zeroCount_nonneg g 1 T
    have hpos : 0 ≤ c * T ^ κ := mul_nonneg hc.le (Real.rpow_nonneg hT0.le _)
    have e1 : κ - δ = 2 * (1 - (1 - 2 / (d:ℝ))) + 1 / 100 := by rw [hδdef]; ring
    rw [e1]
    calc c * T ^ κ = c * T ^ κ * 1 := by ring
      _ ≤ c * T ^ κ * Real.log T := mul_le_mul_of_nonneg_left hlog hpos
      _ ≤ zeroCount g b T := by linarith
      _ ≤ C * T ^ (2 * (1 - (1 - 2 / (d:ℝ))) + 1 / 100) := hT2

end Selberg
