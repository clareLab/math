module

public import B0049.OneDim.Phi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem setIntegral_Ioi_comp_add (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in Ioi a, f (x + b) = ∫ x in Ioi (a + b), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x ↦ (Ioi (a + b)).indicator f x) b]
  congr 1
  ext x
  by_cases h : a < x
  · simp [indicator, h]
  · simp [indicator, h]

theorem convexOn_integral_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set ℝ}
    {g : α → ℝ → ℝ} (hS : Convex ℝ S) (hint : ∀ t ∈ S, Integrable (fun u ↦ g u t) μ)
    (hconv : ∀ᵐ u ∂μ, ConvexOn ℝ S (g u)) : ConvexOn ℝ S (fun t ↦ ∫ u, g u t ∂μ) := by
  refine ⟨hS, fun a ha b hb s r hs hr hsr ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint a ha).const_mul _) ((hint b hb).const_mul _)]
  refine integral_mono_ae (hint _ (hS ha hb hs hr hsr))
    (((hint a ha).const_mul _).add ((hint b hb).const_mul _)) ?_
  filter_upwards [hconv] with u hu
  simpa [smul_eq_mul] using hu.2 ha hb hs hr hsr

theorem convexOn_exp_affine (c d : ℝ) : ConvexOn ℝ univ (fun t ↦ exp (c + d * t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := convexOn_exp.2 (mem_univ (c + d * x)) (mem_univ (c + d * y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : c + d * (a * x + b * y) = a * (c + d * x) + b * (c + d * y) := by
    linear_combination (-c) * hab
  rw [e]
  exact h

noncomputable def mills (t : ℝ) : ℝ := ∫ u in Ioi 0, exp (-u ^ 2 / 2 - t * u)

theorem integrable_exp_quad (t : ℝ) : Integrable (fun u : ℝ ↦ exp (-u ^ 2 / 2 - t * u)) := by
  have h := ((integrable_pow_mul_exp 0).comp_add_right t).const_mul (exp (t ^ 2 / 2))
  refine h.congr (ae_of_all _ fun u ↦ ?_)
  simp only [pow_zero, one_mul]
  rw [← exp_add]
  congr 1
  ring

theorem mills_eq (t : ℝ) : √(2 * π) * ∫ s in Ioi t, phi s = exp (-t ^ 2 / 2) * mills t := by
  have h2 : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : √(2 * π) * ∫ s in Ioi t, phi s = ∫ s in Ioi t, exp (-s ^ 2 / 2) := by
    rw [← integral_const_mul]
    congr 1
    ext s
    simp only [phi]
    field_simp
  rw [h1, mills, ← integral_const_mul]
  have h3 := setIntegral_Ioi_comp_add (fun s ↦ exp (-s ^ 2 / 2)) 0 t
  rw [zero_add] at h3
  rw [← h3]
  congr 1
  ext u
  rw [← exp_add]
  congr 1
  ring

theorem mills_zero : mills 0 = √(π / 2) := by
  have h := integral_gaussian_Ioi (1 / 2)
  rw [mills]
  have e : (fun u : ℝ ↦ exp (-u ^ 2 / 2 - 0 * u)) = fun u ↦ exp (-(1 / 2) * u ^ 2) := by
    ext u
    congr 1
    ring
  rw [e, h]
  rw [show π / (1 / 2) = 4 * (π / 2) by ring, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

theorem mills_pos (t : ℝ) : 0 < mills t := by
  rw [mills, integral_pos_iff_support_of_nonneg (fun u ↦ (exp_pos _).le)
    (integrable_exp_quad t).integrableOn]
  have : Function.support (fun u : ℝ ↦ exp (-u ^ 2 / 2 - t * u)) = univ := by
    ext u
    simp [(exp_pos _).ne']
  rw [this, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  simp

theorem antitone_mills : Antitone mills := by
  intro a b hab
  refine setIntegral_mono_on (integrable_exp_quad b).integrableOn
    (integrable_exp_quad a).integrableOn measurableSet_Ioi fun u hu ↦ ?_
  apply exp_le_exp.2
  have : a * u ≤ b * u := mul_le_mul_of_nonneg_right hab (le_of_lt hu)
  linarith

theorem mills_le {t : ℝ} (ht : 0 ≤ t) : mills t ≤ √(π / 2) := by
  rw [← mills_zero]
  exact antitone_mills ht

theorem convexOn_mills : ConvexOn ℝ univ mills := by
  have h := convexOn_integral_of_ae (μ := volume.restrict (Ioi (0 : ℝ))) (S := univ)
    (g := fun u t ↦ exp (-u ^ 2 / 2 + (-u) * t)) convex_univ
    (fun t _ ↦ by
      refine (integrable_exp_quad t).integrableOn.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      simp only
      congr 1
      ring)
    (ae_of_all _ fun u ↦ convexOn_exp_affine _ _)
  refine h.congr fun t _ ↦ ?_
  simp only [mills]
  congr 1
  ext u
  congr 1
  ring

theorem sqrt_pi_div_two_sub_mills_eq (t : ℝ) :
    √(π / 2) - mills t = ∫ u in Ioi 0, exp (-u ^ 2 / 2) * (1 - exp (-(t * u))) := by
  rw [← mills_zero, mills, mills, ← integral_sub (integrable_exp_quad 0).integrableOn
    (integrable_exp_quad t).integrableOn]
  congr 1
  ext u
  rw [mul_sub, mul_one, ← exp_add]
  congr 2
  ring

theorem integrableOn_exp_mul_one_sub_exp (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ exp (-u ^ 2 / 2) * (1 - exp (-(t * u)))) (Ioi 0) := by
  have := (integrable_exp_quad 0).integrableOn.sub (integrable_exp_quad t).integrableOn
    (s := Ioi (0 : ℝ))
  refine this.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  rw [Pi.sub_apply, mul_sub, mul_one, ← exp_add]
  congr 2
  ring

theorem mills_lt_of_pos {t : ℝ} (ht : 0 < t) : mills t < √(π / 2) := by
  rw [← sub_pos, sqrt_pi_div_two_sub_mills_eq,
    setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_exp_mul_one_sub_exp t)]
  · have : Ioi (0 : ℝ) ⊆ Function.support
        (fun u : ℝ ↦ exp (-u ^ 2 / 2) * (1 - exp (-(t * u)))) := by
      intro u hu
      have : exp (-(t * u)) < 1 := by
        rw [exp_lt_one_iff]
        have := mul_pos ht hu
        linarith
      exact (mul_pos (exp_pos _) (by linarith)).ne'
    rw [inter_eq_right.2 this]
    simp
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
    have : exp (-(t * u)) ≤ 1 := by
      rw [exp_le_one_iff]
      have := mul_pos ht hu
      linarith
    exact mul_nonneg (exp_pos _).le (by linarith)

theorem integral_exp_neg_mul_Ioc {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    ∫ r in Ioc 0 u, exp (-(r * t)) = (1 - exp (-(t * u))) / t := by
  rw [← intervalIntegral.integral_of_le hu]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (f := fun r ↦ -exp (-(r * t)) / t) (f' := fun r ↦ exp (-(r * t)))
    (fun r _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -(r * t)) (-t) r := by
        have h0 := ((hasDerivAt_id' r).mul_const t).neg
        rw [one_mul] at h0
        exact h0
      have h2 := (h1.exp.neg).div_const t
      convert h2 using 1
      field_simp)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h]
  simp only [zero_mul, neg_zero, exp_zero]
  rw [mul_comm u t]
  ring

theorem convexOn_one_sub_exp_div {u : ℝ} (hu : 0 ≤ u) :
    ConvexOn ℝ (Ioi 0) (fun t ↦ (1 - exp (-(t * u))) / t) := by
  have h := convexOn_integral_of_ae (μ := volume.restrict (Ioc (0 : ℝ) u)) (S := Ioi 0)
    (g := fun r t ↦ exp (0 + (-r) * t)) (convex_Ioi 0)
    (fun t _ ↦ (by fun_prop : Continuous fun r : ℝ ↦ exp (0 + (-r) * t)).integrableOn_Ioc)
    (ae_of_all _ fun r ↦ (convexOn_exp_affine 0 (-r)).subset (subset_univ _) (convex_Ioi 0))
  refine h.congr fun t ht ↦ ?_
  simp only
  rw [← integral_exp_neg_mul_Ioc ht hu]
  congr 1
  ext r
  congr 1
  ring

theorem convexOn_sqrt_pi_div_two_sub_mills_div :
    ConvexOn ℝ (Ioi 0) (fun t ↦ (√(π / 2) - mills t) / t) := by
  have h := convexOn_integral_of_ae (μ := volume.restrict (Ioi (0 : ℝ))) (S := Ioi 0)
    (g := fun u t ↦ exp (-u ^ 2 / 2) • ((1 - exp (-(t * u))) / t)) (convex_Ioi 0)
    (fun t _ ↦ by
      have h : IntegrableOn (fun u : ℝ ↦ exp (-u ^ 2 / 2) * (1 - exp (-(t * u))) / t) (Ioi 0) :=
        (integrableOn_exp_mul_one_sub_exp t).div_const t
      refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      simp only [smul_eq_mul]
      ring)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      (convexOn_one_sub_exp_div (le_of_lt hu)).smul (exp_pos _).le)
  refine h.congr fun t _ ↦ ?_
  simp only [smul_eq_mul]
  rw [sqrt_pi_div_two_sub_mills_eq, ← integral_div]
  congr 1
  ext u
  ring

theorem integral_even {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) :
    ∫ x, f x = 2 * ∫ x in Ioi 0, f x := by
  rw [← integral_comp_abs]
  congr 1
  ext x
  rcases abs_choice x with h | h <;> rw [h]
  rw [heven]

theorem gaussianReal_real_Ioi (t : ℝ) :
    (gaussianReal 0 1).real (Ioi t) = ∫ s in Ioi t, phi s := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, gaussianPDFReal_zero_one,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ phi_nonneg s)]

theorem phi_mul_mills (z : ℝ) : phi z * mills z = ∫ s in Ioi z, phi s := by
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h := mills_eq z
  have : ∫ s in Ioi z, phi s = (√(2 * π))⁻¹ * (exp (-z ^ 2 / 2) * mills z) := by
    rw [← h]
    field_simp
  rw [this, phi]
  ring

theorem integral_max_zero_gaussianReal : ∫ z, max z 0 ∂gaussianReal 0 1 = phi 0 := by
  rw [integral_gaussianReal_eq, ← integral_Ioi_mul_phi 0, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext z
  by_cases hz : 0 < z
  · simp [indicator, hz, max_eq_left hz.le, smul_eq_mul, mul_comm]
  · simp [indicator, hz, max_eq_right (not_lt.1 hz)]

theorem integral_Ioi_tail : ∫ z in Ioi 0, ∫ s in Ioi z, phi s = phi 0 := by
  have hint : Integrable (fun z : ℝ ↦ max z 0) (gaussianReal 0 1) := by
    have h1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      ProbabilityTheory.IsGaussian.integrable_id
    exact h1.sup (integrable_const 0)
  have hlc := Integrable.integral_eq_integral_meas_lt hint
    (ae_of_all _ fun z ↦ le_max_right z 0)
  rw [integral_max_zero_gaussianReal] at hlc
  rw [hlc]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [← gaussianReal_real_Ioi]
  congr 1
  ext z
  simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff]
  constructor
  · intro h
    exact Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (not_lt.2 (le_of_lt ht))

theorem integral_mills_abs : ∫ z, mills |z| ∂gaussianReal 0 1 = 1 / √(π / 2) := by
  rw [integral_gaussianReal_eq,
    integral_even (f := fun z ↦ phi z • mills |z|) (fun x ↦ by simp [phi_neg])]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun z ↦ ∫ s in Ioi z, phi s)
    (fun z hz ↦ by simp [abs_of_pos hz, phi_mul_mills])]
  rw [integral_Ioi_tail, phi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  rw [sqrt_two_pi_eq]
  have := sqrt_pi_div_two_pos
  field_simp

end B0049
