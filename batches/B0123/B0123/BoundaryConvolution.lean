module

public import B0123.Convolution
public import B0123.CriticalZeros
public import B0123.PhaseVariation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Set Metric MeasureTheory B0072

theorem integrable_scaledKernel {R : ℝ} (hR : 0 < R) :
    Integrable fun y : ℝ => R * jacksonKernel (R * y) :=
  (integrable_jacksonKernel.comp_mul_left' hR.ne').const_mul R

theorem integral_scaledKernel {R : ℝ} (hR : 0 < R) : ∫ y : ℝ, R * jacksonKernel (R * y) = 1 := by
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left (fun y => jacksonKernel y),
    integral_jacksonKernel, abs_inv, abs_of_pos hR, smul_eq_mul, mul_one, mul_inv_cancel₀ hR.ne']

theorem abs_mul_scaledKernel {R : ℝ} (hR : 0 < R) (y : ℝ) :
    |y| * (R * jacksonKernel (R * y)) = |R * y| * jacksonKernel (R * y) := by
  rw [abs_mul, abs_of_pos hR]
  ring

theorem integrable_abs_mul_scaledKernel {R : ℝ} (hR : 0 < R) :
    Integrable fun y : ℝ => |y| * (R * jacksonKernel (R * y)) := by
  simp_rw [abs_mul_scaledKernel hR]
  exact integrable_abs_mul_jacksonKernel.comp_mul_left' hR.ne'

theorem integral_abs_mul_scaledKernel {R : ℝ} (hR : 0 < R) :
    ∫ y : ℝ, |y| * (R * jacksonKernel (R * y)) = (∫ y, |y| * jacksonKernel y) / R := by
  simp_rw [abs_mul_scaledKernel hR]
  rw [Measure.integral_comp_mul_left (fun y => |y| * jacksonKernel y), abs_inv, abs_of_pos hR,
    smul_eq_mul, inv_mul_eq_div]

theorem sq_mul_scaledKernel {R : ℝ} (hR : 0 < R) (y : ℝ) :
    y ^ 2 * (R * jacksonKernel (R * y)) = R⁻¹ * ((R * y) ^ 2 * jacksonKernel (R * y)) := by
  field_simp

theorem integrable_sq_mul_scaledKernel {R : ℝ} (hR : 0 < R) :
    Integrable fun y : ℝ => y ^ 2 * (R * jacksonKernel (R * y)) := by
  simp_rw [sq_mul_scaledKernel hR]
  exact (integrable_sq_mul_jacksonKernel.comp_mul_left' hR.ne').const_mul _

theorem integral_sq_mul_scaledKernel {R : ℝ} (hR : 0 < R) :
    ∫ y : ℝ, y ^ 2 * (R * jacksonKernel (R * y)) =
      (∫ y, y ^ 2 * jacksonKernel y) / R ^ 2 := by
  simp_rw [sq_mul_scaledKernel hR]
  rw [MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun y => y ^ 2 * jacksonKernel y), abs_inv, abs_of_pos hR,
    smul_eq_mul]
  field_simp

def primePowerFinset (R : ℝ) : Finset (Nat.Primes × ℕ) :=
  (Finset.range (⌊Real.exp R⌋₊ + 1)).subtype Nat.Prime ×ˢ Finset.range ⌈R / Real.log 2⌉₊

theorem mem_primePowerFinset {R : ℝ} {i : Nat.Primes × ℕ} :
    i ∈ primePowerFinset R ↔ (i.1 : ℕ) < ⌊Real.exp R⌋₊ + 1 ∧ i.2 < ⌈R / Real.log 2⌉₊ := by
  constructor
  · intro h
    have h' := Finset.mem_product.mp h
    exact ⟨Finset.mem_range.mp (Finset.mem_subtype.mp h'.1), Finset.mem_range.mp h'.2⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr h1),
      Finset.mem_range.mpr h2⟩

theorem le_mul_log_of_not_mem {R : ℝ} {i : Nat.Primes × ℕ}
    (hi : i ∉ primePowerFinset R) : R ≤ ((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 := by
  obtain ⟨⟨p, hp⟩, j⟩ := i
  show R ≤ ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hi' : ¬(p < ⌊Real.exp R⌋₊ + 1 ∧ j < ⌈R / Real.log 2⌉₊) := fun h' =>
    hi (mem_primePowerFinset.mpr h')
  rw [not_and_or, not_lt, not_lt] at hi'
  push_cast
  rcases hi' with h | h
  · have h1 : Real.exp R < p := by
      have := Nat.lt_floor_add_one (Real.exp R)
      have h' : ((⌊Real.exp R⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h
      push_cast at h'
      linarith
    have h2 : R < Real.log p := by
      rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
      exact h1
    have hj : (1 : ℝ) ≤ j + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith
  · have h1 : R / Real.log 2 ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h2 : R ≤ j * Real.log 2 := by rwa [div_le_iff₀ hl2] at h1
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

theorem jacksonTransform_eq_zero_of_not_mem {R : ℝ} (hR : 0 < R) {i : Nat.Primes × ℕ}
    (hi : i ∉ primePowerFinset R) :
    jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R) = 0 := by
  apply jacksonTransform_eq_zero
  have h := le_mul_log_of_not_mem hi
  rw [abs_of_nonneg (div_nonneg (le_trans hR.le h) hR.le), le_div_iff₀ hR, one_mul]
  exact h

variable {a b : ArithmeticFunction ℂ} {G G' : GammaFactor} {m m' : ℕ} {g h : ℂ → ℂ}

theorem tsum_logTerm_mul_eq_sum (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    {R : ℝ} (hR : 0 < R) (s : ℂ) :
    ∑' i, Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) s i *
        jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R) =
      ∑ i ∈ primePowerFinset R, Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) s i *
        jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R) :=
  tsum_eq_sum fun i hi => by rw [jacksonTransform_eq_zero_of_not_mem hR hi, mul_zero]

theorem exists_abs_boundaryValue_le (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    (hsa : SelbergClass a) (hsb : SelbergClass b) (hfa : HasFunctionalEquation a G m g)
    (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ σ t : ℝ, 1 / 2 < σ →
      |(logQuotient Ea Eb (σ + t * I)).im| ≤ C * (|t| + 2)) ∧
      ∀ t : ℝ, |boundaryValue (logQuotient Ea Eb) t| ≤ C * (|t| + 2) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_im_logQuotient_le Ea Eb hsa hsb hfa hfb hH
  have hlog : ∀ t : ℝ, Real.log (2 + |t|) ≤ |t| + 1 := fun t => by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + |t| by positivity)
    linarith
  have hb' : ∀ σ t : ℝ, 1 / 2 < σ → |(logQuotient Ea Eb (σ + t * I)).im| ≤ C * (|t| + 2) :=
    fun σ t hσ => (hb σ t hσ).trans (by nlinarith [hlog t])
  exact ⟨C, hC, hb', fun t => abs_boundaryValue_le fun σ hσ => hb' σ t hσ⟩

theorem tendsto_im_logQuotient (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    (hsa : SelbergClass a) (hsb : SelbergClass b) (hfa : HasFunctionalEquation a G m g)
    (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {t : ℝ} (hg : g (criticalPoint t) ≠ 0) (hh : h (criticalPoint t) ≠ 0) :
    Tendsto (fun x : ℝ => (logQuotient Ea Eb (((1 / 2 + x : ℝ) : ℂ) + t * I)).im) (𝓝[>] 0)
      (𝓝 (boundaryValue (logQuotient Ea Eb) t)) := by
  have hl := differentiableOn_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
  have hA : Differentiable ℂ fun s => g s * (s - 1) ^ m' := hfa.1.mul (by fun_prop)
  have hB : Differentiable ℂ fun s => h s * (s - 1) ^ m := hfb.1.mul (by fun_prop)
  obtain ⟨δ, hδ, lg, hlg, heq, -, -⟩ := exists_boundaryValue_local hl hA hB
    (mul_pow_eq_exp_mul Ea Eb hsa hsb hfa hfb hH) (mul_pow_ne_zero_of_one_lt hsb hfb) t
  have hm := orderDifference_eq_zero hA hB
    (mul_ne_zero hg (pow_ne_zero _ (criticalPoint_sub_one_ne_zero t)))
    (mul_ne_zero hh (pow_ne_zero _ (criticalPoint_sub_one_ne_zero t)))
  have hT := tendsto_im_of_local_log hlg heq (t := t) (mem_ball_self hδ) (Or.inr hm)
  have e := boundaryValue_eq_of_tendsto hT
  rw [← e] at hT
  exact hT

theorem integrable_scaledKernel_mul_boundaryValue (Ea : EulerLogCoefficients a)
    (Eb : EulerLogCoefficients b) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {R : ℝ} (hR : 0 < R) (t : ℝ) :
    Integrable fun y : ℝ =>
      R * jacksonKernel (R * y) * boundaryValue (logQuotient Ea Eb) (t - y) := by
  obtain ⟨C, hC, -, hu⟩ := exists_abs_boundaryValue_le Ea Eb hsa hsb hfa hfb hH
  have hl := differentiableOn_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
  have hmeas := measurable_boundaryValue hl.continuousOn
  have hbd : Integrable fun y : ℝ =>
      C * (|t| + 2) * (R * jacksonKernel (R * y)) + C * (|y| * (R * jacksonKernel (R * y))) :=
    ((integrable_scaledKernel hR).const_mul _).add
      ((integrable_abs_mul_scaledKernel hR).const_mul _)
  refine hbd.mono' ((continuous_const.mul (continuous_jacksonKernel.comp
    (continuous_const.mul continuous_id))).measurable.mul
      (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hK : 0 ≤ R * jacksonKernel (R * y) := mul_nonneg hR.le (jacksonKernel_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
  have h1 := hu (t - y)
  have h2 : |t - y| ≤ |t| + |y| := abs_sub _ _
  calc R * jacksonKernel (R * y) * |boundaryValue (logQuotient Ea Eb) (t - y)|
      ≤ R * jacksonKernel (R * y) * (C * (|t| + |y| + 2)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

theorem integral_scaledKernel_mul_boundaryValue (Ea : EulerLogCoefficients a)
    (Eb : EulerLogCoefficients b) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ∫ y : ℝ, R * jacksonKernel (R * y) * boundaryValue (logQuotient Ea Eb) (t - y) =
      (∑ i ∈ primePowerFinset R,
        Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) ((1 / 2 : ℝ) + t * I) i *
          jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R)).im := by
  obtain ⟨C, hC, hℓb, -⟩ := exists_abs_boundaryValue_le Ea Eb hsa hsb hfa hfb hH
  have hl := differentiableOn_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
  set x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hx
  have hx0 : ∀ n, 0 < x n := fun n => by simp only [hx]; positivity
  have hxt : Tendsto x atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => hx0 n⟩
  set F : ℕ → ℝ → ℝ := fun n y =>
    R * jacksonKernel (R * y) *
      (logQuotient Ea Eb (((1 / 2 + x n : ℝ) : ℂ) + ((t - y : ℝ) : ℂ) * I)).im
    with hF
  have hident : ∀ n, ∫ y, F n y = (∑ i ∈ primePowerFinset R,
      Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) (((1 / 2 + x n : ℝ) : ℂ) + t * I) i *
        jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R)).im := by
    intro n
    have hσ : 1 / 2 < 1 / 2 + x n := by linarith [hx0 n]
    have h := integral_kernel_mul_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH hσ R t hR
    rw [tsum_logTerm_mul_eq_sum Ea Eb hR] at h
    rw [← h]
    have hint : Integrable fun y : ℝ => ((R * jacksonKernel (R * y) : ℝ) : ℂ) *
        logQuotient Ea Eb (((1 / 2 + x n : ℝ) : ℂ) + (t - y) * I) := by
      obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ y : ℝ,
          ‖logQuotient Ea Eb (((1 / 2 + x n : ℝ) : ℂ) + (t - y) * I)‖ ≤ L :=
        ⟨_, fun y => norm_logQuotient_le Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH hσ (by simp)⟩
      have hcont : Continuous fun y : ℝ =>
          logQuotient Ea Eb (((1 / 2 + x n : ℝ) : ℂ) + (t - y) * I) := by
        refine hl.continuousOn.comp_continuous (by fun_prop) fun y => ?_
        simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, sub_re, I_re, mul_zero, sub_im,
          ofReal_im, sub_self, I_im, mul_one, add_zero]
        linarith
      have hKc : Continuous fun y : ℝ => ((R * jacksonKernel (R * y) : ℝ) : ℂ) := by
        have := continuous_jacksonKernel
        fun_prop
      refine ((integrable_scaledKernel hR).const_mul L).mono'
        (hKc.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hR.le (jacksonKernel_nonneg _)), mul_comm L]
      exact mul_le_mul_of_nonneg_left (hL y) (mul_nonneg hR.le (jacksonKernel_nonneg _))
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_im hint)
    simp only [hF, RCLike.im_to_complex, im_ofReal_mul, ofReal_sub]
  have hlimR : Tendsto (fun n => ∫ y, F n y) atTop (𝓝 (∑ i ∈ primePowerFinset R,
      Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) ((1 / 2 : ℝ) + t * I) i *
        jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R)).im) := by
    simp_rw [hident]
    have hcont : Continuous fun σ : ℝ => (∑ i ∈ primePowerFinset R,
        Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) ((σ : ℂ) + t * I) i *
          jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R)).im := by
      refine Complex.continuous_im.comp (continuous_finsetSum _ fun i _ => ?_)
      have hp : ((i.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast i.1.2.ne_zero
      have hc : Continuous fun σ : ℝ => -((σ : ℂ) + t * I) := by fun_prop
      simp only [Selberg.logTerm]
      exact (continuous_const.mul ((hc.const_cpow (Or.inl hp)).pow _)).mul continuous_const
    have hlim : Tendsto (fun n => 1 / 2 + x n) atTop (𝓝 (1 / 2 + 0)) :=
      (tendsto_nhdsWithin_iff.mp hxt).1.const_add _
    rw [add_zero] at hlim
    exact (hcont.tendsto _).comp hlim
  set Z : Set ℝ := {t' | g (criticalPoint t') = 0} ∪ {t' | h (criticalPoint t') = 0} with hZ
  have hg2 : g 2 ≠ 0 := left_ne_zero_of_mul (mul_pow_ne_zero_of_one_lt (m := 0) hsa hfa 2
    (by norm_num))
  have hh2 : h 2 ≠ 0 := left_ne_zero_of_mul (mul_pow_ne_zero_of_one_lt (m := 0) hsb hfb 2
    (by norm_num))
  have hZc : Z.Countable := (countable_zeros hfa.1 hg2).union (countable_zeros hfb.1 hh2)
  have hZ1 : ∀ᵐ y ∂volume, t - y ∉ Z := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) ((hZc.image fun z => t - z).measure_zero volume)
    simp only [mem_ofPred_eq, not_not] at hy
    exact ⟨t - y, hy, by ring⟩
  have hlimL : Tendsto (fun n => ∫ y, F n y) atTop
      (𝓝 (∫ y, R * jacksonKernel (R * y) * boundaryValue (logQuotient Ea Eb) (t - y))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => C * (|t| + 2) * (R * jacksonKernel (R * y)) +
        C * (|y| * (R * jacksonKernel (R * y)))) (fun n => ?_)
      (((integrable_scaledKernel hR).const_mul _).add
        ((integrable_abs_mul_scaledKernel hR).const_mul _)) (fun n => ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      have := continuous_jacksonKernel
      have hcont : Continuous fun y : ℝ =>
          logQuotient Ea Eb (((1 / 2 + x n : ℝ) : ℂ) + ((t - y : ℝ) : ℂ) * I) := by
        refine hl.continuousOn.comp_continuous (by fun_prop) fun y => ?_
        simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        linarith [hx0 n]
      exact (by fun_prop : Continuous fun y : ℝ => R * jacksonKernel (R * y)).mul
        (Complex.continuous_im.comp hcont)
    · refine Eventually.of_forall fun y => ?_
      have hK : 0 ≤ R * jacksonKernel (R * y) := mul_nonneg hR.le (jacksonKernel_nonneg _)
      rw [Real.norm_eq_abs]
      simp only [hF]
      rw [abs_mul, abs_of_nonneg hK]
      have h1 := hℓb (1 / 2 + x n) (t - y) (by linarith [hx0 n])
      have h2 : |t - y| ≤ |t| + |y| := abs_sub _ _
      calc R * jacksonKernel (R * y) *
            |(logQuotient Ea Eb (((1 / 2 + x n : ℝ) : ℂ) + ((t - y : ℝ) : ℂ) * I)).im|
          ≤ R * jacksonKernel (R * y) * (C * (|t| + |y| + 2)) := by
            gcongr
            exact h1.trans (by gcongr)
        _ = _ := by ring
    · filter_upwards [hZ1] with y hy
      simp only [hZ, mem_union, mem_ofPred_eq, not_or] at hy
      have hT := (tendsto_im_logQuotient Ea Eb hsa hsb hfa hfb hH hy.1 hy.2).comp hxt
      exact hT.const_mul _
  exact tendsto_nhds_unique hlimL hlimR

end B0123
