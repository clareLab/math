module

public import B0123.MeanIncrement
public import B0123.ConvolutionError
public import B0123.Truncation
public import B0123.ExponentialSum

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Set MeasureTheory B0072
open scoped ComplexConjugate

theorem norm_exp_mul_I_sub_le (x y : ℝ) : ‖cexp (↑x * I) - cexp (↑y * I)‖ ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [norm_sub_rev, abs_sub_comm]
    exact this y x (le_of_not_ge h)
  have hd : ∀ z : ℝ, HasDerivAt (fun s : ℝ => cexp (↑s * I)) (cexp (↑z * I) * I) z := by
    intro z
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I z := by
      simpa using ((hasDerivAt_id z).ofReal_comp).mul_const I
    exact h1.cexp
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => cexp (↑s * I))
    (f' := fun z => cexp (↑z * I) * I) (C := 1) (fun z _ => (hd z).hasDerivWithinAt)
    (fun z _ => by rw [norm_mul, norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]) x
    (right_mem_Icc.mpr h)
  rw [abs_of_nonneg (by linarith)]
  simpa using this

theorem exp_two_mul_im_sum_eq {ι : Type*} (H : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    cexp (↑(2 * (∑ i ∈ H, c i * cexp (↑(ξ i * t) * I)).im) * I) =
      cexp (∑ j ∈ H ×ˢ (Finset.univ : Finset Bool),
        (if j.2 then c j.1 else -conj (c j.1)) *
          cexp (↑((if j.2 then ξ j.1 else -ξ j.1) * t) * I)) := by
  rw [← Complex.sub_conj]
  congr 1
  rw [Finset.sum_product, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, map_mul, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem norm_sum_bool_eq {ι : Type*} (H : Finset ι) (c : ι → ℂ) :
    ∑ j ∈ H ×ˢ (Finset.univ : Finset Bool), ‖if j.2 then c j.1 else -conj (c j.1)‖ =
      2 * ∑ i ∈ H, ‖c i‖ := by
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, norm_neg, Complex.norm_conj]
  ring

theorem intervalIntegrable_of_norm_le {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t, ‖f t‖ ≤ g t) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (hg.intervalIntegrable a b).mono_fun' hf.restrict (Eventually.of_forall hb)

theorem intervalIntegrable_real_of_abs_le {f : ℝ → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t, |f t| ≤ g t) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (hg.intervalIntegrable a b).mono_fun' hf.aestronglyMeasurable.restrict
    (Eventually.of_forall fun t => (Real.norm_eq_abs (f t)).trans_le (hb t))

theorem le_two_mul_sub_gammaPhaseDeriv2 {G G' : GammaFactor} {C₁ C₂ t₁ t₂ T x : ℝ}
    (hC₁ : ∀ t : ℝ, t₁ ≤ t → |gammaPhaseDeriv2 G t - G.degree / (2 * t)| ≤ C₁ / t ^ 2)
    (hC₂ : ∀ t : ℝ, t₂ ≤ t → |gammaPhaseDeriv2 G' t - G'.degree / (2 * t)| ≤ C₂ / t ^ 2)
    (hΔ0 : 0 < G.degree - G'.degree) (hT0 : 0 < T) (hTt₁ : t₁ ≤ T) (hTt₂ : t₂ ≤ T)
    (hTC : 8 * (|C₁| + |C₂|) / (G.degree - G'.degree) ≤ T) (hx : x ∈ Icc T (2 * T)) :
    (G.degree - G'.degree) / (4 * T) ≤
      2 * (gammaPhaseDeriv2 G x - gammaPhaseDeriv2 G' x) := by
  set Δ := G.degree - G'.degree with hΔ
  have hx0 : 0 < x := by linarith [hx.1]
  have e1 := (abs_le.mp (hC₁ x (by linarith [hx.1]))).1
  have e2 := (abs_le.mp (hC₂ x (by linarith [hx.1]))).2
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  have f1 : C₁ / x ^ 2 ≤ |C₁| / x ^ 2 := div_le_div_of_nonneg_right (le_abs_self _) hx2.le
  have f2 : C₂ / x ^ 2 ≤ |C₂| / x ^ 2 := div_le_div_of_nonneg_right (le_abs_self _) hx2.le
  have f3 : (|C₁| + |C₂|) / x ^ 2 ≤ (|C₁| + |C₂|) / T ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hT0 2)
      (pow_le_pow_left₀ hT0.le hx.1 2)
  have f4 : (|C₁| + |C₂|) / T ^ 2 ≤ Δ / (8 * T) := by
    rw [div_le_div_iff₀ (pow_pos hT0 2) (by linarith)]
    have := (div_le_iff₀ hΔ0).mp hTC
    nlinarith
  have f5 : Δ / (4 * T) ≤ Δ / (2 * x) :=
    div_le_div_of_nonneg_left hΔ0.le (by linarith) (by linarith [hx.2])
  have hx' : x ≠ 0 := hx0.ne'
  have hT' : T ≠ 0 := hT0.ne'
  have f6 : G.degree / (2 * x) - G'.degree / (2 * x) = Δ / (2 * x) := by rw [hΔ]; ring
  have f7 : |C₁| / x ^ 2 + |C₂| / x ^ 2 = (|C₁| + |C₂|) / x ^ 2 := by ring
  have f8 : Δ / (4 * T) - Δ / (8 * T) = Δ / (8 * T) := by field_simp; ring
  linarith

theorem log_div_four_add_le {T η Δ X : ℝ} (hT0 : 0 < T) (hη0 : 0 < η) (hΔ0 : 0 < Δ)
    (h : T * (3 * η / 4) ≤ Real.exp (2 * X) * (6 / Real.sqrt (Δ / (4 * T)))) :
    Real.log T / 4 + Real.log (η * Real.sqrt Δ / 16) / 2 ≤ X := by
  have hsr : 6 / Real.sqrt (Δ / (4 * T)) = 12 * Real.sqrt T / Real.sqrt Δ := by
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 4 * T), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h1 : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ0).ne'
    have h2 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT0).ne'
    field_simp
    ring
  rw [hsr] at h
  have hsΔ : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ0
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hTT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have hY : 0 < 12 * Real.sqrt T / Real.sqrt Δ := div_pos (by linarith) hsΔ
  have hexp : η * Real.sqrt Δ / 16 * Real.sqrt T ≤ Real.exp (2 * X) := by
    have h3 : η * Real.sqrt Δ / 16 * Real.sqrt T * (12 * Real.sqrt T / Real.sqrt Δ) =
        (Real.sqrt T * Real.sqrt T) * (3 * η / 4) := by
      field_simp
      ring
    rw [hTT] at h3
    rw [← h3] at h
    exact le_of_mul_le_mul_right h hY
  have hpos : 0 < η * Real.sqrt Δ / 16 := div_pos (mul_pos hη0 hsΔ) (by norm_num)
  have hlog := Real.log_le_log (mul_pos hpos hsT) hexp
  rw [Real.log_exp, Real.log_mul hpos.ne' hsT.ne', Real.log_sqrt hT0.le] at hlog
  linarith

theorem convolution_error_le {d T C m₁ m₂ Cu η A R J : ℝ} (hd : 0 < d) (hT : 0 < T)
    (hlog1 : 1 ≤ Real.log T) (hη : 0 < η) (hm₂ : 0 ≤ m₂) (hCu : 0 ≤ Cu) (hA : A = 32 * d)
    (hR : R = A * Real.log T) (hlogl : |C| * m₁ / (d * η) ≤ Real.log T)
    (hTK : 32 * (20 * Cu * m₂ / A ^ 2) / η ≤ T)
    (h : J ≤ (2 * d * T * Real.log T + |C| * T) * (m₁ / R) + 20 * Cu * (m₂ / R ^ 2)) :
    J ≤ T * (m₁ / 16) + T * (η / 32) + T * (η / 32) := by
  have hA0 : 0 < A := by rw [hA]; positivity
  have hlT : 0 < Real.log T := by linarith
  have hA' : A ≠ 0 := hA0.ne'
  have hlT' : Real.log T ≠ 0 := hlT.ne'
  have hd0' : d ≠ 0 := hd.ne'
  have e1 : (2 * d * T * Real.log T + |C| * T) * (m₁ / R) =
      T * (m₁ / 16) + T * (|C| * m₁ / (A * Real.log T)) := by
    rw [hR, hA]
    field_simp
    ring
  have e2 : |C| * m₁ / (A * Real.log T) ≤ η / 32 := by
    rw [div_le_div_iff₀ (mul_pos hA0 hlT) (by norm_num), hA]
    have := (div_le_iff₀ (mul_pos hd hη)).mp hlogl
    nlinarith
  have e3 : 20 * Cu * (m₂ / R ^ 2) ≤ T * (η / 32) := by
    have h1 : 20 * Cu * (m₂ / R ^ 2) ≤ 20 * Cu * m₂ / A ^ 2 := by
      rw [hR, mul_pow]
      have hl2 : 1 ≤ Real.log T ^ 2 := one_le_pow₀ hlog1
      rw [show 20 * Cu * (m₂ / (A ^ 2 * Real.log T ^ 2)) = 20 * Cu * m₂ / A ^ 2 /
        Real.log T ^ 2 by field_simp]
      exact div_le_self (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCu) hm₂)
        (sq_nonneg A)) hl2
    have h2 : 20 * Cu * m₂ / A ^ 2 ≤ T * (η / 32) := by
      have := (div_le_iff₀ hη).mp hTK
      nlinarith
    linarith
  rw [e1] at h
  have := mul_le_mul_of_nonneg_left e2 hT.le
  linarith

theorem mul_le_norm_integral_exp {u P v : ℝ → ℝ} {w : ℂ} {T δ : ℝ} (hT : 0 < T)
    (hum : Measurable u) (hui : IntervalIntegrable u volume T (2 * T)) (hP : Continuous P)
    (hv : Continuous v) (hw1 : ‖w‖ = 1)
    (hw : ∀ᵐ t ∂volume, cexp (↑(2 * (u t + v t)) * I) = w)
    (hδ : ∫ t in T..2 * T, |u t - P t| ≤ T * δ) :
    T * (1 - 2 * δ) ≤ ‖∫ t in T..2 * T, cexp (↑(2 * (P t + v t)) * I)‖ := by
  set E : ℝ → ℂ := fun t => cexp (↑(2 * (u t + v t)) * I) with hE
  set F : ℝ → ℂ := fun t => cexp (↑(2 * (P t + v t)) * I) with hF
  have hEm : AEStronglyMeasurable E volume := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hE]
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((measurable_const (a := (2 : ℝ))).mul (hum.add hv.measurable))).mul_const I)
  have hEi : IntervalIntegrable E volume T (2 * T) :=
    intervalIntegrable_of_norm_le hEm continuous_const
      (fun t => le_of_eq (norm_exp_ofReal_mul_I _)) _ _
  have hFc : Continuous F := by
    simp only [hF]
    fun_prop
  have hEw : ∫ t in T..2 * T, E t = (T : ℂ) * w := by
    have : ∫ t in T..2 * T, E t = ∫ _ in T..2 * T, w := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hw] with t ht _
      exact ht
    rw [this, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  have hle : ∫ t in T..2 * T, ‖E t - F t‖ ≤ ∫ t in T..2 * T, 2 * |u t - P t| := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hEi.sub (hFc.intervalIntegrable _ _)).norm
      ((hui.sub (hP.intervalIntegrable _ _)).abs.const_mul 2) fun t _ => ?_
    refine (norm_exp_mul_I_sub_le _ _).trans (le_of_eq ?_)
    rw [show 2 * (u t + v t) - 2 * (P t + v t) = 2 * (u t - P t) by ring, abs_mul, abs_two]
  have hstep : ‖(∫ t in T..2 * T, E t) - ∫ t in T..2 * T, F t‖ ≤ 2 * (T * δ) := by
    rw [← intervalIntegral.integral_sub hEi (hFc.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (hle.trans ?_)
    rw [intervalIntegral.integral_const_mul]
    linarith
  have h1 : ‖∫ t in T..2 * T, E t‖ = T := by
    rw [hEw, norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have h2 := norm_sub_norm_le (∫ t in T..2 * T, E t) (∫ t in T..2 * T, F t)
  linarith

theorem norm_integral_exp_im_le {ι : Type*} (H : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {v v' v'' : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'')
    (hr' : ∀ x ∈ Icc T (2 * T), r ≤ 2 * v'' x) :
    ‖∫ t in T..2 * T, cexp (↑(2 * ((∑ i ∈ H, c i * cexp (↑(ξ i * t) * I)).im + v t)) * I)‖ ≤
      Real.exp (2 * ∑ i ∈ H, ‖c i‖) * (6 / Real.sqrt r) := by
  have hFe : ∀ t, cexp (↑(2 * ((∑ i ∈ H, c i * cexp (↑(ξ i * t) * I)).im + v t)) * I) =
      cexp (∑ j ∈ H ×ˢ (Finset.univ : Finset Bool),
        (if j.2 then c j.1 else -conj (c j.1)) *
          cexp (↑((if j.2 then ξ j.1 else -ξ j.1) * t) * I)) * cexp (↑(2 * v t) * I) := by
    intro t
    rw [← exp_two_mul_im_sum_eq H c ξ t, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hFe]
  refine (norm_integral_exp_sum_mul_le _ _ _ (by linarith) hr hv hv' hc hr').trans (le_of_eq ?_)
  rw [norm_sum_bool_eq]

variable {a b : ArithmeticFunction ℂ} {G G' : GammaFactor} {m m' : ℕ} {g h : ℂ → ℂ}

theorem exists_le_primeDiscrepancy_exp (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    (hlt : G'.degree < G.degree) :
    ∃ K T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      Real.log T / 4 + K ≤ primeDiscrepancy a b (Real.exp (32 * G.degree * Real.log T)) := by
  obtain ⟨Ea⟩ := SelbergClass.nonempty_eulerLogCoefficients hsa
  obtain ⟨Eb⟩ := SelbergClass.nonempty_eulerLogCoefficients hsb
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = G.degree - G'.degree := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hd' : 0 ≤ G'.degree := by
    unfold GammaFactor.degree
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (G'.lambda_pos j).le)
  have hd0 : 0 < G.degree := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 32 * G.degree := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = ∫ y, |y| * jacksonKernel y := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℝ, m₂ = ∫ y, y ^ 2 * jacksonKernel y := ⟨_, rfl⟩
  have hm₁0 : 0 ≤ m₁ := hm₁ ▸ integral_nonneg fun y =>
    mul_nonneg (abs_nonneg y) (jacksonKernel_nonneg y)
  have hm₂0 : 0 ≤ m₂ := hm₂ ▸ integral_nonneg fun y =>
    mul_nonneg (sq_nonneg y) (jacksonKernel_nonneg y)
  have hm₁b : m₁ ≤ 24 / Real.pi := hm₁ ▸ integral_abs_mul_jacksonKernel_le
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 - 3 / Real.pi := ⟨_, rfl⟩
  have hπ := Real.pi_gt_three
  have hη0 : 0 < η := by
    rw [hη, sub_pos, div_lt_one Real.pi_pos]
    exact hπ
  have hm₁η : m₁ / 8 ≤ 1 - η := by
    rw [hη]
    have : 24 / Real.pi / 8 = 3 / Real.pi := by ring
    linarith [div_le_div_of_nonneg_right hm₁b (by norm_num : (0 : ℝ) ≤ 8)]
  have hl := differentiableOn_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
  obtain ⟨Cu, hCu, -, hub⟩ := exists_abs_boundaryValue_le Ea Eb hsa hsb hfa hfb hH
  obtain ⟨C₈, T₈, hinc⟩ := exists_integral_abs_boundaryValue_sub_le Ea Eb hsa hsb hfa hfb hH hlt
  obtain ⟨N, Ttr, htr⟩ := exists_integral_norm_sub_head_le Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hA0
    (δ := η / 16) (div_pos hη0 (by norm_num))
  obtain ⟨CN, hCN⟩ : ∃ CN : ℝ, CN = ∑ i ∈ primePowerBox N,
      (‖Ea.coeff i.1 (i.2 + 1)‖ + ‖Eb.coeff i.1 (i.2 + 1)‖) *
        ((i.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i.2 + 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := exists_exp_boundaryValue_add_gammaPhase Ea Eb hsa hsb hfa hfb hH
  set u := boundaryValue (logQuotient Ea Eb) with hu
  have hum : Measurable u := measurable_boundaryValue hl.continuousOn
  have hg2 : g 2 ≠ 0 := left_ne_zero_of_mul (mul_pow_ne_zero_of_one_lt (m := 0) hsa hfa 2
    (by norm_num))
  have hh2 : h 2 ≠ 0 := left_ne_zero_of_mul (mul_pow_ne_zero_of_one_lt (m := 0) hsb hfb 2
    (by norm_num))
  set Z : Set ℝ := {t | g (criticalPoint t) = 0} ∪ {t | h (criticalPoint t) = 0} with hZ
  have hZc : Z.Countable := (countable_zeros hfa.1 hg2).union (countable_zeros hfb.1 hh2)
  have hZae : ∀ᵐ t ∂volume, t ∉ Z := by
    rw [ae_iff]
    simpa using hZc.measure_zero volume
  have hw1 : ‖w‖ = 1 := by
    have hne : (Zᶜ).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hn
      have := hZc.measure_zero volume
      rw [hn, Real.volume_univ] at this
      exact ENNReal.top_ne_zero this
    obtain ⟨t, ht⟩ := hne
    simp only [hZ, mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at ht
    rw [← hw t ht.1 ht.2]
    exact norm_exp_ofReal_mul_I _
  set v : ℝ → ℝ := fun t => gammaPhase G t - gammaPhase G' t with hv
  set v' : ℝ → ℝ := fun t => gammaPhaseDeriv G t - gammaPhaseDeriv G' t with hv'
  set v'' : ℝ → ℝ := fun t => gammaPhaseDeriv2 G t - gammaPhaseDeriv2 G' t with hv''
  have hvd : ∀ t, HasDerivAt v (v' t) t := fun t =>
    (hasDerivAt_gammaPhase G t).sub (hasDerivAt_gammaPhase G' t)
  have hvd' : ∀ t, HasDerivAt v' (v'' t) t := fun t =>
    (hasDerivAt_gammaPhaseDeriv G t).sub (hasDerivAt_gammaPhaseDeriv G' t)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hvd t).continuousAt
  have hvc'' : Continuous v'' :=
    (continuous_gammaPhaseDeriv2 G).sub (continuous_gammaPhaseDeriv2 G')
  obtain ⟨C₁, t₁, ht₁, hC₁⟩ := abs_gammaPhaseDeriv2_sub_le G
  obtain ⟨C₂, t₂, ht₂, hC₂⟩ := abs_gammaPhaseDeriv2_sub_le G'
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 20 * Cu * m₂ / A ^ 2 := ⟨_, rfl⟩
  have hev : ∀ᶠ T : ℝ in atTop, T₈ ≤ T ∧ 8 ≤ T ∧ Ttr ≤ T ∧ Real.exp 1 ≤ T ∧
      Real.exp (|C₈| * m₁ / (G.degree * η)) ≤ T ∧ 32 * K₂ / η ≤ T ∧ t₁ ≤ T ∧ t₂ ≤ T ∧
      8 * (|C₁| + |C₂|) / Δ ≤ T :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))))))))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  refine ⟨(Real.log (η * Real.sqrt Δ / 16)) / 2 - CN, max T₁ 1, le_max_right _ _,
    fun T hT => ?_⟩
  obtain ⟨hT8, hT8', hTtr, hTe, hTl, hTK, hTt₁, hTt₂, hTC⟩ := hT₁ T (le_trans (le_max_left _ _) hT)
  have hT0 : 0 < T := by linarith
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hlogl : |C₈| * m₁ / (G.degree * η) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTl
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = A * Real.log T := ⟨_, rfl⟩
  have hlT : 0 < Real.log T := by linarith
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hA0 hlT
  set Full : ℝ → ℂ := fun t => ∑ i ∈ primePowerFinset R,
    criticalLineCoeff Ea Eb R i * cexp (↑(criticalLineFrequency i * t) * I) with hFull
  set Head : ℝ → ℂ := fun t => ∑ i ∈ truncatedPrimePowers R N,
    criticalLineCoeff Ea Eb R i * cexp (↑(criticalLineFrequency i * t) * I) with hHead
  have hFullc : Continuous Full := by
    simp only [hFull]
    fun_prop
  have hHeadc : Continuous Head := by
    simp only [hHead]
    fun_prop
  set P : ℝ → ℝ := fun t => (Head t).im with hP
  have hPc : Continuous P := Complex.continuous_im.comp hHeadc
  have hconv : ∀ t, ∫ y, R * jacksonKernel (R * y) * u (t - y) = (Full t).im := by
    intro t
    rw [hu, integral_scaledKernel_mul_boundaryValue Ea Eb hsa hsb hfa hfb hH hR0 t, hFull]
    simp only
    congr 1
    exact Finset.sum_congr rfl fun i _ => logTerm_mul_eq Ea Eb R t i
  have hV0 : 0 ≤ 2 * G.degree * T * Real.log T + |C₈| * T := by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd0.le) hT0.le)
      hlT.le
    have h2 := mul_nonneg (abs_nonneg C₈) hT0.le
    linarith
  have hstep1 : ∫ t in T..2 * T, |u t - (Full t).im| ≤
      T * (m₁ / 16) + T * (η / 32) + T * (η / 32) := by
    have h := integral_abs_sub_convolution_le hum hCu hub hR0 hT8' hV0 fun y hy =>
      (hinc T hT8 y hy).trans (mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_right (le_abs_self C₈) hT0.le]) (abs_nonneg y))
    simp_rw [hconv] at h
    rw [← hm₁, ← hm₂] at h
    exact convolution_error_le hd0 hT0 hlog1 hη0 hm₂0 hCu hA hR hlogl (hK₂ ▸ hTK) h
  have hstep2 : ∫ t in T..2 * T, |(Full t).im - P t| ≤ T * (η / 16) := by
    have htr' := htr T hTtr
    rw [← hR] at htr'
    refine le_trans ?_ (htr'.trans (le_of_eq (by ring)))
    refine intervalIntegral.integral_mono_on (by linarith)
      (((Complex.continuous_im.comp hFullc).sub hPc).abs.intervalIntegrable _ _)
      ((hFullc.sub hHeadc).norm.intervalIntegrable _ _) fun t _ => ?_
    show |(Full t).im - (Head t).im| ≤ ‖Full t - Head t‖
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have huint : IntervalIntegrable u volume T (2 * T) :=
    intervalIntegrable_real_of_abs_le hum (by fun_prop : Continuous fun t : ℝ =>
      Cu * (|t| + 2)) hub _ _
  have hstep3 : ∫ t in T..2 * T, |u t - P t| ≤ T * (m₁ / 16) + T * (η / 8) := by
    have hi1 : IntervalIntegrable (fun t => |u t - (Full t).im|) volume T (2 * T) :=
      (huint.sub ((Complex.continuous_im.comp hFullc).intervalIntegrable _ _)).abs
    have hi2 : IntervalIntegrable (fun t => |(Full t).im - P t|) volume T (2 * T) :=
      ((Complex.continuous_im.comp hFullc).sub hPc).abs.intervalIntegrable _ _
    have hle : ∫ t in T..2 * T, |u t - P t| ≤
        ∫ t in T..2 * T, (|u t - (Full t).im| + |(Full t).im - P t|) :=
      intervalIntegral.integral_mono_on (by linarith) (huint.sub (hPc.intervalIntegrable _ _)).abs
        (hi1.add hi2) fun t _ => abs_sub_le _ _ _
    rw [intervalIntegral.integral_add hi1 hi2] at hle
    linarith
  have hae : ∀ᵐ t ∂volume, cexp (↑(2 * (u t + v t)) * I) = w := by
    filter_upwards [hZae] with t ht
    simp only [hZ, mem_union, mem_ofPred_eq, not_or] at ht
    exact hw t ht.1 ht.2
  have hlow := mul_le_norm_integral_exp hT0 hum huint hPc hvc hw1 hae
    (hstep3.trans (le_of_eq (by ring : T * (m₁ / 16) + T * (η / 8) =
      T * (m₁ / 16 + η / 8))))
  have hlower : T * (3 * η / 4) ≤ ‖∫ t in T..2 * T, cexp (↑(2 * (P t + v t)) * I)‖ := by
    have h3 := mul_le_mul_of_nonneg_left hm₁η hT0.le
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Δ / (4 * T) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos hΔ0 (by linarith)
  have hr' : ∀ x ∈ Icc T (2 * T), r ≤ 2 * v'' x := fun x hx => by
    rw [hr, hΔ]
    exact le_two_mul_sub_gammaPhaseDeriv2 hC₁ hC₂ (by rw [← hΔ]; exact hΔ0) hT0 hTt₁ hTt₂
      (by rw [← hΔ]; exact hTC) hx
  have hupper := norm_integral_exp_im_le (truncatedPrimePowers R N) (criticalLineCoeff Ea Eb R)
    criticalLineFrequency hT0.le hr0 hvd hvd' hvc'' hr'
  have hhead := sum_norm_head_le Ea Eb R N
  rw [← hCN] at hhead
  have hfinal : T * (3 * η / 4) ≤
      Real.exp (2 * (primeDiscrepancy a b (Real.exp R) + CN)) * (6 / Real.sqrt (Δ / (4 * T))) := by
    rw [← hr]
    refine hlower.trans (hupper.trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hlog := log_div_four_add_le hT0 hη0 hΔ0 hfinal
  have hRe : Real.exp R = Real.exp (32 * G.degree * Real.log T) := by rw [hR, hA]
  rw [← hRe]
  linarith

theorem discrepancyLowerBound_of_degree_lt (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    (hlt : G'.degree < G.degree) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → Real.log x / (128 * G.degree) - C ≤ primeDiscrepancy a b x := by
  obtain ⟨K, T₁, hT₁, hK⟩ := exists_le_primeDiscrepancy_exp hsa hsb hfa hfb hH hlt
  have hd' : 0 ≤ G'.degree := by
    unfold GammaFactor.degree
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (G'.lambda_pos j).le)
  have hd0 : 0 < G.degree := by linarith
  set L := 32 * G.degree * Real.log T₁ with hL
  have hL0 : 0 ≤ L := mul_nonneg (by linarith) (Real.log_nonneg hT₁)
  have hd0' : G.degree ≠ 0 := hd0.ne'
  refine ⟨max (-K) (L / (128 * G.degree)), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hM0 : 0 ≤ primeDiscrepancy a b x :=
    by unfold primeDiscrepancy; exact Finset.sum_nonneg fun p _ => by positivity
  rcases le_or_gt L (Real.log x) with hlx | hlx
  · set T := Real.exp (Real.log x / (32 * G.degree)) with hT
    have hlogT : Real.log T = Real.log x / (32 * G.degree) := Real.log_exp _
    have hTT : T₁ ≤ T := by
      rw [hT, ← Real.exp_log (by linarith : (0 : ℝ) < T₁), Real.exp_le_exp,
        le_div_iff₀ (by linarith)]
      rw [hL] at hlx
      linarith
    have h := hK T hTT
    rw [hlogT, show 32 * G.degree * (Real.log x / (32 * G.degree)) = Real.log x by
      field_simp, Real.exp_log hx0] at h
    have e : Real.log x / (32 * G.degree) / 4 = Real.log x / (128 * G.degree) := by
      field_simp; ring
    rw [e] at h
    have := le_max_left (-K) (L / (128 * G.degree))
    linarith
  · have h1 : Real.log x / (128 * G.degree) ≤ L / (128 * G.degree) :=
      div_le_div_of_nonneg_right hlx.le (by linarith)
    have := le_max_right (-K) (L / (128 * G.degree))
    linarith


theorem primeDiscrepancy_comm (a b : ArithmeticFunction ℂ) (x : ℝ) :
    primeDiscrepancy b a x = primeDiscrepancy a b x := by
  unfold primeDiscrepancy
  exact Finset.sum_congr rfl fun p _ => by rw [norm_sub_rev]

theorem primeDiscrepancy_nonneg (a b : ArithmeticFunction ℂ) (x : ℝ) :
    0 ≤ primeDiscrepancy a b x := by
  unfold primeDiscrepancy
  exact Finset.sum_nonneg fun p _ => by positivity

theorem primeDiscrepancy_mono (a b : ArithmeticFunction ℂ) {x y : ℝ} (hxy : x ≤ y) :
    primeDiscrepancy a b x ≤ primeDiscrepancy a b y := by
  unfold primeDiscrepancy
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
    (Finset.Iic_subset_Iic.mpr (Nat.floor_le_floor hxy))) fun p _ _ => by positivity

theorem discrepancyLowerBound : Statements.DiscrepancyLowerBound := by
  intro a b G G' m m' g h hsa hsb hfa hfb hne hH
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hH' : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy b a x ≤ C * x ^ ε :=
      fun ε hε => by
        obtain ⟨C, hC⟩ := hH ε hε
        exact ⟨C, fun x hx => by rw [primeDiscrepancy_comm]; exact hC x hx⟩
    obtain ⟨C, hC⟩ := discrepancyLowerBound_of_degree_lt hsb hsa hfb hfa hH' hlt
    refine ⟨C, fun x hx => ?_⟩
    rw [max_eq_right hlt.le, ← primeDiscrepancy_comm]
    exact hC x hx
  · obtain ⟨C, hC⟩ := discrepancyLowerBound_of_degree_lt hsa hsb hfa hfb hH hlt
    rw [max_eq_left hlt.le]
    exact ⟨C, hC⟩

theorem one_add_log_rpow_le {B ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ B ≤ K * x ^ ε := by
  rcases le_or_gt B 0 with hB | hB
  · refine ⟨1, zero_le_one, fun x hx => ?_⟩
    have h1 : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    calc (1 + Real.log x) ^ B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 hB
      _ ≤ 1 * x ^ ε := by rw [one_mul]; exact Real.one_le_rpow hx hε.le
  · set δ := ε / B with hδ
    have hδ0 : 0 < δ := div_pos hε hB
    refine ⟨(1 + 1 / δ) ^ B, by positivity, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hlog : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ0
    have h1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ0.le
    have h2 : 1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
      have : x ^ δ / δ = 1 / δ * x ^ δ := by ring
      nlinarith
    have h3 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    calc (1 + Real.log x) ^ B ≤ ((1 + 1 / δ) * x ^ δ) ^ B :=
          Real.rpow_le_rpow h3 h2 hB.le
      _ = (1 + 1 / δ) ^ B * x ^ ε := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le, hδ,
            div_mul_cancel₀ _ hB.ne']

theorem discrepancy_eventually_ge_mul_log (a b : ArithmeticFunction ℂ) (G G' : GammaFactor)
    (m m' : ℕ) (g h : ℂ → ℂ) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hne : G.degree ≠ G'.degree)
    (hBC : ∃ B C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * (1 + Real.log x) ^ B)
    (c : ℝ) (hc : c < 1 / (128 * max G.degree G'.degree)) :
    ∀ᶠ x in atTop, c * Real.log x ≤ primeDiscrepancy a b x := by
  obtain ⟨B, C, hBC⟩ := hBC
  have hH : ∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C' * x ^ ε := by
    intro ε hε
    obtain ⟨K, hK0, hK⟩ := one_add_log_rpow_le (B := B) hε
    refine ⟨|C| * K, fun x hx => ?_⟩
    have h1 : 0 ≤ (1 + Real.log x) ^ B :=
      Real.rpow_nonneg (by linarith [Real.log_nonneg hx]) _
    calc primeDiscrepancy a b x ≤ C * (1 + Real.log x) ^ B := hBC x hx
      _ ≤ |C| * (1 + Real.log x) ^ B := mul_le_mul_of_nonneg_right (le_abs_self C) h1
      _ ≤ |C| * (K * x ^ ε) := mul_le_mul_of_nonneg_left (hK x hx) (abs_nonneg C)
      _ = |C| * K * x ^ ε := by ring
  obtain ⟨C₀, hC₀⟩ := discrepancyLowerBound a b G G' m m' g h hsa hsb hfa hfb hne hH
  set D := max G.degree G'.degree with hD
  have hgap : 0 < 1 / (128 * D) - c := by linarith
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (C₀ / (1 / (128 * D) - c))
  filter_upwards [hlog, eventually_ge_atTop 1] with x hx hx1
  have h1 := hC₀ x hx1
  have h2 : C₀ ≤ (1 / (128 * D) - c) * Real.log x := by
    have := (div_le_iff₀ hgap).mp hx
    linarith
  have h3 : Real.log x / (128 * D) = 1 / (128 * D) * Real.log x := by ring
  linarith

theorem degree_eq_of_tendsto_primeDiscrepancy_div_log (a b : ArithmeticFunction ℂ)
    (G G' : GammaFactor) (m m' : ℕ) (g h : ℂ → ℂ) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hlim : Tendsto (fun x => primeDiscrepancy a b x / Real.log x) atTop (𝓝 0)) :
    G.degree = G'.degree := by
  by_contra hne
  have hlogpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop 0
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop, primeDiscrepancy a b x ≤ δ * Real.log x := by
    intro δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds hδ), hlogpos] with x hx hl
    have := (div_lt_iff₀ hl).mp hx
    linarith
  have hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε := by
    intro ε hε
    obtain ⟨X, hX⟩ := eventually_atTop.mp (hsmall 1 one_pos)
    set X₀ := max X 1 with hX₀
    refine ⟨primeDiscrepancy a b X₀ + 1 / ε, fun x hx => ?_⟩
    have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
    have hM0 := primeDiscrepancy_nonneg a b X₀
    have hε' : 0 ≤ 1 / ε := by positivity
    rcases le_or_gt x X₀ with hxX | hxX
    · have := primeDiscrepancy_mono a b hxX
      nlinarith
    · have h2 := hX x (le_trans (le_max_left _ _) hxX.le)
      have h3 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
      have h4 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
      nlinarith
  obtain ⟨C, hC⟩ := discrepancyLowerBound a b G G' m m' g h hsa hsb hfa hfb hne hH
  set D := max G.degree G'.degree with hD
  have hd' : 0 ≤ G'.degree := by
    unfold GammaFactor.degree
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (G'.lambda_pos j).le)
  have hd : 0 ≤ G.degree := by
    unfold GammaFactor.degree
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (G.lambda_pos j).le)
  have hD0 : 0 < D := by
    by_contra hle
    push Not at hle
    have h1 : G.degree ≤ 0 := (le_max_left _ _).trans hle
    have h2 : G'.degree ≤ 0 := (le_max_right _ _).trans hle
    exact hne (by linarith)
  have hδ : 0 < 1 / (256 * D) := div_pos one_pos (by linarith)
  have hD0' : D ≠ 0 := hD0.ne'
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (256 * D * (C + 1))
  obtain ⟨x, hx1, hx2, hx3⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((hsmall _ hδ).and hlog)).exists
  have h1 := hC x hx1
  have h2 : Real.log x / (128 * D) = 2 * (1 / (256 * D) * Real.log x) := by
    field_simp
    ring
  have h3 : C + 1 ≤ 1 / (256 * D) * Real.log x := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
    linarith
  linarith

end B0123
