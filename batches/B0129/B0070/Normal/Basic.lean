module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def phi (t : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-t ^ 2 / 2)

theorem one_sub_sq_pos {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - r ^ 2 := by
  nlinarith [hr.1, hr.2]

theorem hasDerivAt_const_sub_sq (c r : ℝ) : HasDerivAt (fun r ↦ c - r ^ 2) (-(2 * r)) r := by
  have := (hasDerivAt_pow 2 r).const_sub c
  convert this using 1
  push_cast
  ring

theorem phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := (phi_pos t).le

theorem phi_neg (t : ℝ) : phi (-t) = phi t := by
  simp [phi]

theorem phi_eq_mul_exp (x y : ℝ) : phi y = phi x * exp ((x ^ 2 - y ^ 2) / 2) := by
  unfold phi
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem phi_le_phi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : phi y ≤ phi x := by
  rw [phi_eq_mul_exp x y]
  have : exp ((x ^ 2 - y ^ 2) / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  nlinarith [phi_pos x]

theorem phi_abs (t : ℝ) : phi |t| = phi t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, phi_neg]

theorem phi_le_phi_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : phi y ≤ phi x := by
  rw [← phi_abs y, ← phi_abs x]
  exact phi_le_phi (abs_nonneg x) h

theorem phi_le (t : ℝ) : phi t ≤ phi 0 := by
  rcases le_total 0 t with h | h
  · exact phi_le_phi le_rfl h
  · rw [← phi_neg t]
    exact phi_le_phi le_rfl (by linarith)

theorem phi_zero_le_half : phi 0 ≤ 1 / 2 := by
  unfold phi
  have h1 : (2 : ℝ) ≤ √(2 * π) := by
    have h4 : √((2 : ℝ) ^ 2) ≤ √(2 * π) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    rwa [Real.sqrt_sq (by norm_num)] at h4
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

theorem continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

theorem gaussianPDFReal_zero_one : gaussianPDFReal 0 1 = phi := by
  ext t
  simp [gaussianPDFReal, phi]

theorem integral_gaussianReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ∫ t, f t ∂gaussianReal 0 1 = ∫ t, phi t • f t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianPDFReal_zero_one]

theorem hasDerivAt_phi (t : ℝ) : HasDerivAt phi (-(t * phi t)) t := by
  unfold phi
  have h : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
    have := ((hasDerivAt_pow 2 t).neg).div_const 2
    convert this using 1
    push_cast
    ring
  have := (h.exp).const_mul (√(2 * π))⁻¹
  convert this using 1
  ring

theorem integrable_pow_mul_exp (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (-x ^ 2 / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := (n : ℝ)) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.rpow_natCast]
  congr 2
  ring

theorem integrable_pow_mul_phi (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * phi x) := by
  have := (integrable_pow_mul_exp n).const_mul (√(2 * π))⁻¹
  refine this.congr (ae_of_all _ fun x ↦ ?_)
  simp only [phi]
  ring

theorem integrable_phi : Integrable phi := by
  simpa using integrable_pow_mul_phi 0

theorem tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp [phi, neg_div]

theorem tendsto_mul_phi_atTop : Tendsto (fun s ↦ s * phi s) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
    (exp (1 / 2) * (√(2 * π))⁻¹)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs
    exact mul_nonneg hs (phi_nonneg s)
  · filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [pow_one, phi]
    have h1 : exp (-s ^ 2 / 2) ≤ exp (1 / 2) * exp (-s) := by
      rw [← exp_add]
      apply exp_le_exp.2
      nlinarith [sq_nonneg (s - 1)]
    have h2 : 0 ≤ (√(2 * π))⁻¹ * s := by positivity
    calc s * ((√(2 * π))⁻¹ * exp (-s ^ 2 / 2)) = (√(2 * π))⁻¹ * s * exp (-s ^ 2 / 2) := by
          ring
      _ ≤ (√(2 * π))⁻¹ * s * (exp (1 / 2) * exp (-s)) := by gcongr
      _ = exp (1 / 2) * (√(2 * π))⁻¹ * (s * exp (-s)) := by ring

theorem integral_phi : ∫ t, phi t = 1 := by
  have := integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) one_ne_zero
  rwa [gaussianPDFReal_zero_one] at this

theorem integral_Iic_zero_phi : ∫ t in Iic 0, phi t = 1 / 2 := by
  have hs : ∫ t in Iic 0, phi t = ∫ t in Ioi 0, phi t := by
    have := integral_comp_neg_Iic (f := phi) 0
    simp only [neg_zero, phi_neg] at this
    rw [← this]
  have hsum := intervalIntegral.integral_Iic_add_Ioi (f := phi) (b := 0)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [← hs, integral_phi] at hsum
  linarith

noncomputable def normalCdf (z : ℝ) : ℝ := ∫ x in Iic z, phi x

theorem normalCdf_eq (z : ℝ) : normalCdf z = 1 / 2 + ∫ x in (0 : ℝ)..z, phi x := by
  have := intervalIntegral.integral_Iic_sub_Iic (f := phi) (μ := volume) (a := 0) (b := z)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [normalCdf]
  linarith [integral_Iic_zero_phi]

theorem hasDerivAt_normalCdf (z : ℝ) : HasDerivAt normalCdf (phi z) z := by
  have h := (continuous_phi.integral_hasStrictDerivAt 0 z).hasDerivAt
  rw [show normalCdf = fun z ↦ 1 / 2 + ∫ x in (0 : ℝ)..z, phi x from funext normalCdf_eq]
  exact h.const_add _

theorem continuous_normalCdf : Continuous normalCdf :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_normalCdf z).continuousAt

theorem strictMono_normalCdf : StrictMono normalCdf :=
  strictMono_of_deriv_pos fun z ↦ by
    rw [(hasDerivAt_normalCdf z).deriv]
    exact phi_pos z

theorem normalCdf_zero : normalCdf 0 = 1 / 2 := integral_Iic_zero_phi

theorem integral_Ioi_phi (z : ℝ) : ∫ x in Ioi z, phi x = 1 - normalCdf z := by
  have := intervalIntegral.integral_Iic_add_Ioi (f := phi) (μ := volume) (b := z)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [integral_phi] at this
  rw [normalCdf]
  linarith

theorem integral_Ici_phi (z : ℝ) : ∫ x in Ici z, phi x = 1 - normalCdf z := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_phi]

theorem normalCdf_neg (z : ℝ) : normalCdf (-z) = 1 - normalCdf z := by
  rw [← integral_Ioi_phi, normalCdf]
  have := integral_comp_neg_Ioi z phi
  simp only [phi_neg] at this
  exact this.symm

theorem gaussianReal_real_eq_setIntegral {S : Set ℝ} (hS : MeasurableSet S) :
    (gaussianReal 0 1).real S = ∫ x in S, phi x := by
  rw [← integral_indicator_one hS, integral_gaussianReal_eq, ← integral_indicator hS]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

theorem gaussianReal_real_Iic (z : ℝ) : (gaussianReal 0 1).real (Iic z) = normalCdf z :=
  gaussianReal_real_eq_setIntegral measurableSet_Iic

theorem gaussianReal_real_Ici (z : ℝ) :
    (gaussianReal 0 1).real (Ici z) = 1 - normalCdf z := by
  rw [gaussianReal_real_eq_setIntegral measurableSet_Ici, integral_Ici_phi]

theorem cdf_gaussianReal : cdf (gaussianReal 0 1) = normalCdf := by
  ext z
  rw [cdf_eq_real, gaussianReal_real_Iic]

theorem tendsto_normalCdf_atTop : Tendsto normalCdf atTop (𝓝 1) := by
  rw [← cdf_gaussianReal]
  exact tendsto_cdf_atTop _

theorem tendsto_normalCdf_atBot : Tendsto normalCdf atBot (𝓝 0) := by
  rw [← cdf_gaussianReal]
  exact tendsto_cdf_atBot _

theorem normalCdf_nonneg (z : ℝ) : 0 ≤ normalCdf z :=
  setIntegral_nonneg measurableSet_Iic fun x _ ↦ phi_nonneg x

theorem normalCdf_pos (z : ℝ) : 0 < normalCdf z :=
  lt_of_le_of_lt (normalCdf_nonneg (z - 1)) (strictMono_normalCdf (by linarith))

theorem normalCdf_lt_one (z : ℝ) : normalCdf z < 1 := by
  have h := normalCdf_pos (-z)
  rw [normalCdf_neg] at h
  linarith

theorem normalCdf_le_one (z : ℝ) : normalCdf z ≤ 1 := (normalCdf_lt_one z).le

theorem nonneg_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt g (g' x) x) (hn : ∀ x ∈ Ici a, g' x ≤ 0)
    (hl : Tendsto g atTop (𝓝 0)) : ∀ x ∈ Ici a, 0 ≤ g x := by
  have hanti : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (hd x (mem_Ici.2 (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hd x (mem_Ici.2 (le_of_lt hx))).deriv]
      exact hn x (mem_Ici.2 (le_of_lt hx))
  intro x hx
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hanti hx (mem_Ici.2 (le_trans hx hy)) hy

theorem integral_Ioi_mul_phi (t : ℝ) : ∫ s in Ioi t, s * phi s = phi t := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -phi s)
    (f' := fun s ↦ s * phi s) (a := t) (m := 0)
    (fun s _ ↦ by
      have h := (hasDerivAt_phi s).neg
      rw [neg_neg] at h
      exact h)
    (by simpa using (integrable_pow_mul_phi 1).integrableOn)
    (by simpa using tendsto_phi_atTop.neg)
  rw [h]
  ring

theorem integral_Ioi_sq_mul_phi (c : ℝ) :
    ∫ x in Ioi c, x ^ 2 * phi x = c * phi c + (1 - normalCdf c) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -(s * phi s))
    (f' := fun s ↦ s ^ 2 * phi s - phi s) (a := c) (m := 0)
    (fun s _ ↦ by
      have := ((hasDerivAt_id' s).mul (hasDerivAt_phi s)).neg
      convert this using 1
      ring)
    ((integrable_pow_mul_phi 2).integrableOn.sub integrable_phi.integrableOn)
    (by simpa using tendsto_mul_phi_atTop.neg)
  rw [integral_sub (integrable_pow_mul_phi 2).integrableOn integrable_phi.integrableOn,
    integral_Ioi_phi] at h
  linarith

theorem integral_posPart_mul_phi (c : ℝ) :
    ∫ x, max (x - c) 0 * phi x = phi c - c * (1 - normalCdf c) := by
  have h1 : (fun x ↦ max (x - c) 0 * phi x) = (Ioi c).indicator (fun x ↦ (x - c) * phi x) := by
    ext x
    by_cases hx : c < x
    · simp [hx, max_eq_left (by linarith : (0 : ℝ) ≤ x - c)]
    · simp [hx, max_eq_right (by linarith [not_lt.1 hx] : x - c ≤ 0)]
  rw [h1, integral_indicator measurableSet_Ioi]
  have hi1 : IntegrableOn (fun x ↦ x * phi x) (Ioi c) := by
    simpa using (integrable_pow_mul_phi 1).integrableOn
  have hi2 : IntegrableOn (fun x ↦ c * phi x) (Ioi c) := (integrable_phi.const_mul c).integrableOn
  simp_rw [sub_mul]
  rw [integral_sub hi1 hi2, integral_Ioi_mul_phi, integral_const_mul, integral_Ioi_phi]

theorem normalCdf_neg_le_mills (b : ℝ) (hb : 0 ≤ b) :
    1 - normalCdf b ≤ 2 * phi b / (1 + b) := by
  have h := nonneg_of_hasDerivAt_nonpos (g := fun x ↦ 2 * phi x / (1 + x) - (1 - normalCdf x))
    (g' := fun x ↦ -(phi x * (1 + x ^ 2) / (1 + x) ^ 2)) (a := 0) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) ?_ b hb
  · linarith
  · have hx' : (1 + x) ≠ 0 := by have := mem_Ici.1 hx; positivity
    have h1 := (((hasDerivAt_phi x).const_mul 2).div ((hasDerivAt_id' x).const_add 1) hx').sub
      ((hasDerivAt_normalCdf x).const_sub 1)
    convert h1 using 1
    field_simp
    ring
  · have := phi_pos x
    have : 0 < 1 + x := by have := mem_Ici.1 hx; linarith
    have : 0 ≤ phi x * (1 + x ^ 2) / (1 + x) ^ 2 := by positivity
    linarith
  · have h1 : Tendsto (fun x : ℝ ↦ 2 * phi x / (1 + x)) atTop (𝓝 0) := by
      have := (tendsto_phi_atTop.const_mul 2).div_atTop
        (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa using this
    have h2 : Tendsto (fun x ↦ 1 - normalCdf x) atTop (𝓝 0) := by
      simpa using tendsto_normalCdf_atTop.const_sub 1
    simpa using h1.sub h2

theorem phi_le_mills (y : ℝ) (hy : 0 ≤ y) : phi y ≤ (1 + y) * (1 - normalCdf y) := by
  have h := nonneg_of_hasDerivAt_nonpos (g := fun x ↦ (1 - normalCdf x) - phi x / (1 + x))
    (g' := fun x ↦ -(x * phi x / (1 + x) ^ 2)) (a := 0) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) ?_ y hy
  · have : 0 < 1 + y := by linarith
    rw [sub_nonneg, div_le_iff₀ this] at h
    linarith
  · have hx' : (1 + x) ≠ 0 := by have := mem_Ici.1 hx; positivity
    have h1 := ((hasDerivAt_normalCdf x).const_sub 1).sub
      ((hasDerivAt_phi x).div ((hasDerivAt_id' x).const_add 1) hx')
    convert h1 using 1
    field_simp
    ring
  · have := phi_pos x
    have h0 := mem_Ici.1 hx
    have : 0 ≤ x * phi x / (1 + x) ^ 2 := by positivity
    linarith
  · have h1 : Tendsto (fun x : ℝ ↦ phi x / (1 + x)) atTop (𝓝 0) := by
      have := tendsto_phi_atTop.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa using this
    have h2 : Tendsto (fun x ↦ 1 - normalCdf x) atTop (𝓝 0) := by
      simpa using tendsto_normalCdf_atTop.const_sub 1
    simpa using h2.sub h1

theorem integral_Ioi_sq_mul_phi_le (c : ℝ) (hc : 1 ≤ c) :
    ∫ x in Ioi c, x ^ 2 * phi x ≤ (c + 1) * phi c := by
  rw [integral_Ioi_sq_mul_phi]
  have h := normalCdf_neg_le_mills c (by linarith)
  have : 2 * phi c / (1 + c) ≤ phi c := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [phi_pos c]
  nlinarith

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ exp k := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) k

theorem integral_sq_tail_le (b : ℝ) (hb : 0 ≤ b) :
    ∫ x in {x | 8 * (1 + b) ≤ |x - b|}, (x - b) ^ 2 * phi x ≤ (2 ^ 19)⁻¹ * (1 + b) * phi b := by
  set s := 1 + b with hs
  set T := b + 8 * s
  set T' := 8 * s - b
  have hset : {x | 8 * s ≤ |x - b|} = Iic (b - 8 * s) ∪ Ici T := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, T]
    constructor
    · intro h
      rcases le_abs'.1 h with h | h
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · exact le_abs'.2 (Or.inl (by linarith))
      · exact le_abs'.2 (Or.inr (by linarith))
  have hint : Integrable (fun x ↦ (x - b) ^ 2 * phi x) := by
    have : (fun x ↦ (x - b) ^ 2 * phi x) =
        fun x ↦ x ^ 2 * phi x - (2 * b) * (x ^ 1 * phi x) + b ^ 2 * (x ^ 0 * phi x) := by
      ext x
      ring
    rw [this]
    exact ((integrable_pow_mul_phi 2).sub ((integrable_pow_mul_phi 1).const_mul _)).add
      ((integrable_pow_mul_phi 0).const_mul _)
  have hdisj : Disjoint (Iic (b - 8 * s)) (Ici T) := by
    rw [Set.disjoint_iff]
    intro x ⟨h1, h2⟩
    simp only [mem_Iic, mem_Ici, T] at h1 h2
    linarith
  rw [hset, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hT : 1 ≤ T := by simp only [T, s]; linarith
  have hT' : 1 ≤ T' := by simp only [T', s]; linarith
  have hup : ∫ x in Ici T, (x - b) ^ 2 * phi x ≤ (T + 1) * phi T := by
    rw [integral_Ici_eq_integral_Ioi]
    refine le_trans (setIntegral_mono_on hint.integrableOn
      (integrable_pow_mul_phi 2).integrableOn measurableSet_Ioi fun x hx ↦ ?_)
      (integral_Ioi_sq_mul_phi_le T hT)
    have hx := mem_Ioi.1 hx
    have : b ≤ x := by simp only [T, s] at hx; linarith
    have := phi_pos x
    have : (x - b) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith
  have hlow : ∫ x in Iic (b - 8 * s), (x - b) ^ 2 * phi x ≤ 2 * ((T' + 1) * phi T') := by
    have h := integral_comp_neg_Iic (b - 8 * s) (fun x ↦ (-x - b) ^ 2 * phi (-x))
    simp only [neg_neg] at h
    rw [h, show -(b - 8 * s) = T' by simp only [T']; ring]
    have hint' : Integrable (fun x ↦ (-x - b) ^ 2 * phi (-x)) := by
      have := hint.comp_neg
      simpa using this
    refine le_trans (setIntegral_mono_on hint'.integrableOn
      ((integrable_pow_mul_phi 2).const_mul 2).integrableOn measurableSet_Ioi fun x hx ↦ ?_) ?_
    · have hx := mem_Ioi.1 hx
      have h7 : 7 * b ≤ x := by simp only [T', s] at hx; linarith
      rw [phi_neg]
      have := phi_pos x
      have h8 := mul_nonneg (by linarith : 0 ≤ x - 7 * b) (by linarith : 0 ≤ x + 5 * b)
      have : (-x - b) ^ 2 ≤ 2 * x ^ 2 := by nlinarith
      nlinarith
    · rw [integral_const_mul]
      linarith [integral_Ioi_sq_mul_phi_le T' hT']
  have hphiT : phi T ≤ phi b * exp (-24) := by
    rw [phi_eq_mul_exp b T]
    have : (b ^ 2 - T ^ 2) / 2 ≤ -24 := by simp only [T, s]; nlinarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 this) (phi_nonneg b)
  have hphiT' : phi T' ≤ phi b * exp (-24) := by
    rw [phi_eq_mul_exp b T']
    have : (b ^ 2 - T' ^ 2) / 2 ≤ -24 := by simp only [T', s]; nlinarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 this) (phi_nonneg b)
  have he : exp (-24) ≤ (2 ^ 24)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by norm_num) (by simpa using two_pow_le_exp 24)
  have h1 : T + 1 ≤ 9 * s := by simp only [T, s]; linarith
  have h2 : T' + 1 ≤ 9 * s := by simp only [T', s]; linarith
  have hs0 : 0 < s := by simp only [s]; linarith
  have hpb := phi_pos b
  have hE : 0 < exp (-24) := exp_pos _
  calc (∫ x in Iic (b - 8 * s), (x - b) ^ 2 * phi x) + ∫ x in Ici T, (x - b) ^ 2 * phi x
      ≤ 2 * ((T' + 1) * phi T') + (T + 1) * phi T := add_le_add hlow hup
    _ ≤ 2 * (9 * s * (phi b * exp (-24))) + 9 * s * (phi b * exp (-24)) := by
        have a1 := mul_le_mul h2 hphiT' (phi_nonneg _) (by positivity)
        have a2 := mul_le_mul h1 hphiT (phi_nonneg _) (by positivity)
        linarith
    _ = 27 * s * phi b * exp (-24) := by ring
    _ ≤ 27 * s * phi b * (2 ^ 24)⁻¹ := by gcongr
    _ ≤ (2 ^ 19)⁻¹ * s * phi b := by
        have : 0 ≤ s * phi b := by positivity
        nlinarith

theorem exp_quarter_le : exp (1 / 4) ≤ 13 / 10 := by
  by_contra h
  replace h := not_le.1 h
  have h4 := pow_lt_pow_left₀ h (by norm_num) (four_ne_zero)
  rw [← exp_nat_mul] at h4
  norm_num at h4
  linarith [exp_one_lt_d9]

theorem normalCdf_tail_le_of_close {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h1 : y ^ 2 - x ^ 2 ≤ 1 / 2) (h2 : (y - x) * (1 + y) ≤ 1 / 2) :
    1 - normalCdf x ≤ 33 / 20 * (1 - normalCdf y) := by
  have hmills := phi_le_mills y (hx.trans hxy)
  have hphi : phi x ≤ 13 / 10 * phi y := by
    rw [phi_eq_mul_exp y x]
    have : exp ((y ^ 2 - x ^ 2) / 2) ≤ 13 / 10 :=
      le_trans (exp_le_exp.2 (by linarith)) exp_quarter_le
    nlinarith [phi_pos y]
  have hdiff : normalCdf y - normalCdf x ≤ (y - x) * phi x := by
    rcases eq_or_lt_of_le hxy with h | h
    · simp [h]
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope normalCdf phi h
        continuous_normalCdf.continuousOn fun z _ ↦ hasDerivAt_normalCdf z
      rw [eq_div_iff (by linarith)] at hc'
      rw [← hc']
      have := phi_le_phi hx (le_of_lt hc.1)
      nlinarith
  have hy1 : 0 ≤ 1 - normalCdf y := by linarith [normalCdf_le_one y]
  have : (y - x) * phi x ≤ 13 / 20 * (1 - normalCdf y) := by
    calc (y - x) * phi x ≤ (y - x) * (13 / 10 * phi y) :=
          mul_le_mul_of_nonneg_left hphi (by linarith)
      _ ≤ (y - x) * (13 / 10 * ((1 + y) * (1 - normalCdf y))) := by
          gcongr
      _ = 13 / 10 * ((y - x) * (1 + y)) * (1 - normalCdf y) := by ring
      _ ≤ 13 / 10 * (1 / 2) * (1 - normalCdf y) := by gcongr
      _ = 13 / 20 * (1 - normalCdf y) := by ring
  linarith

end B0070
