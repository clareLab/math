module

public import B0123.CriticalZeros
public import B0123.PhaseVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Set MeasureTheory B0072

theorem mem_Ioo_min_max_iff (x t y : ℝ) :
    x ∈ Ioo (min t (t - y)) (max t (t - y)) ↔ t ∈ Ioo (x + min y 0) (x + max y 0) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right hy,
      max_eq_left hy]
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left hy.le,
      max_eq_right hy.le]
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem integral_indicator_Ioo_le (x y c : ℝ) (hc : 0 ≤ c) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in T..2 * T, (Ioo (x + min y 0) (x + max y 0)).indicator (fun _ => c) t ≤ |y| * c := by
  have hint : Integrable ((Ioo (x + min y 0) (x + max y 0)).indicator fun _ : ℝ => c) :=
    ((continuous_const.integrableOn_Icc (a := x + min y 0) (b := x + max y 0)).mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_le_integral hint (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · exact Set.indicator_nonneg (fun _ _ => hc) t
  · rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [min_le_max (a := y) (b := 0)])]
    congr 1
    rw [show x + max y 0 - (x + min y 0) = max y 0 - min y 0 by ring, max_sub_min_eq_abs',
      sub_zero]

theorem integral_abs_sub_le_of_jumps {u : ℝ → ℝ} (hu : Measurable u) {Z : Set ℝ}
    (hZ : Z.Countable) {T y L : ℝ} (hT : 0 ≤ T) (S : Finset ℝ) (n : ℝ → ℝ)
    (hn : ∀ x ∈ S, 0 ≤ n x)
    (hjump : ∀ t ∈ Icc T (2 * T), t ∉ Z → t - y ∉ Z →
      |u t - u (t - y)| ≤
        L * |y| + ∑ x ∈ S, (Ioo (x + min y 0) (x + max y 0)).indicator (fun _ => n x) t) :
    ∫ t in T..2 * T, |u t - u (t - y)| ≤ |y| * (T * L + ∑ x ∈ S, n x) := by
  set φ : ℝ → ℝ := fun t =>
    L * |y| + ∑ x ∈ S, (Ioo (x + min y 0) (x + max y 0)).indicator (fun _ => n x) t with hφ
  have hind : ∀ x : ℝ, Integrable ((Ioo (x + min y 0) (x + max y 0)).indicator fun _ : ℝ => n x) :=
    fun x => ((continuous_const.integrableOn_Icc (a := x + min y 0) (b := x + max y 0)).mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hsi : IntervalIntegrable
      (fun t => ∑ x ∈ S, (Ioo (x + min y 0) (x + max y 0)).indicator (fun _ => n x) t)
      volume T (2 * T) :=
    (integrable_finsetSum S fun x _ => hind x).intervalIntegrable
  have hφi : IntervalIntegrable φ volume T (2 * T) := intervalIntegrable_const.add hsi
  have hZ0 : ∀ᵐ t ∂volume, t ∉ Z := by
    rw [ae_iff]
    simpa using hZ.measure_zero volume
  have hZ1 : ∀ᵐ t ∂volume, t - y ∉ Z := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) ((hZ.image fun z => z + y).measure_zero volume)
    simp only [mem_ofPred_eq, not_not] at ht
    exact ⟨t - y, ht, by ring⟩
  have hae : ∀ᵐ t ∂volume, t ∈ Icc T (2 * T) → |u t - u (t - y)| ≤ φ t := by
    filter_upwards [hZ0, hZ1] with t h0 h1 ht
    exact hjump t ht h0 h1
  have hmeas : Measurable fun t => |u t - u (t - y)| :=
    (hu.sub (hu.comp (measurable_id.sub_const y))).abs
  have hfi : IntervalIntegrable (fun t => |u t - u (t - y)|) volume T (2 * T) := by
    refine hφi.mono_fun' hmeas.aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with t h ht
    rw [uIoc_of_le (by linarith)] at ht
    rw [Real.norm_eq_abs, abs_abs]
    exact h ⟨ht.1.le, ht.2⟩
  have hle := intervalIntegral.integral_mono_ae_restrict (by linarith) hfi hφi
    ((ae_restrict_iff' measurableSet_Icc).mpr hae)
  refine hle.trans ?_
  simp only [hφ]
  rw [intervalIntegral.integral_add intervalIntegrable_const hsi,
    intervalIntegral.integral_finsetSum fun x _ => (hind x).intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul]
  have hs : ∑ x ∈ S, ∫ t in T..2 * T,
      (Ioo (x + min y 0) (x + max y 0)).indicator (fun _ => n x) t ≤ ∑ x ∈ S, |y| * n x :=
    Finset.sum_le_sum fun x hx => integral_indicator_Ioo_le x y (n x) (hn x hx) T hT
  have e : (2 * T - T) * (L * |y|) = |y| * (T * L) := by ring
  rw [e, mul_add, Finset.mul_sum]
  linarith

theorem sum_orders_eq_sum_filter {g : ℂ → ℂ} (hg : Differentiable ℂ g) (S : Finset ℝ) :
    ∑ x ∈ S.filter (fun x => g (criticalPoint x) = 0),
      (analyticOrderNatAt g (criticalPoint x) : ℝ) =
      ∑ x ∈ S, (analyticOrderNatAt g (criticalPoint x) : ℝ) := by
  refine Finset.sum_filter_of_ne fun x _ hx => ?_
  by_contra hne
  apply hx
  simp [analyticOrderNatAt, (hg.analyticAt _).analyticOrderAt_eq_zero.mpr hne]

theorem abs_deriv_gammaPhase_sub_le {G G' : GammaFactor} {C₁ C₂ t₁ t₂ : ℝ}
    (hC₁ : ∀ t : ℝ, t₁ ≤ t → |gammaPhaseDeriv G t - G.degree / 2 * Real.log t| ≤ C₁)
    (hC₂ : ∀ t : ℝ, t₂ ≤ t → |gammaPhaseDeriv G' t - G'.degree / 2 * Real.log t| ≤ C₂)
    (hlt : G'.degree < G.degree) {x X : ℝ} (h₁ : t₁ ≤ x) (h₂ : t₂ ≤ x) (hx : 1 ≤ x)
    (hX : x ≤ X) :
    |gammaPhaseDeriv G x - gammaPhaseDeriv G' x| ≤
      (G.degree - G'.degree) / 2 * Real.log X + C₁ + C₂ := by
  have e1 := hC₁ x h₁
  have e2 := hC₂ x h₂
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl : Real.log x ≤ Real.log X := Real.log_le_log (by linarith) hX
  have hd : 0 ≤ (G.degree - G'.degree) / 2 := by linarith
  rw [abs_le] at e1 e2 ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hd, mul_nonneg hd hl0]

variable {a b : ArithmeticFunction ℂ} {G G' : GammaFactor} {m m' : ℕ} {g h : ℂ → ℂ}

theorem exists_integral_abs_boundaryValue_sub_le (Ea : EulerLogCoefficients a)
    (Eb : EulerLogCoefficients b) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    (hlt : G'.degree < G.degree) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ y : ℝ, |y| ≤ T / 2 →
      ∫ t in T..2 * T, |boundaryValue (logQuotient Ea Eb) t -
        boundaryValue (logQuotient Ea Eb) (t - y)| ≤
        |y| * (2 * G.degree * T * Real.log T + C * T) := by
  set ℓ := logQuotient Ea Eb with hℓdef
  set u := boundaryValue ℓ with hu
  set A : ℂ → ℂ := fun s => g s * (s - 1) ^ m' with hAdef
  set B : ℂ → ℂ := fun s => h s * (s - 1) ^ m with hBdef
  have hl := differentiableOn_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
  have hA : Differentiable ℂ A := hfa.1.mul (by fun_prop)
  have hB : Differentiable ℂ B := hfb.1.mul (by fun_prop)
  have hid := mul_pow_eq_exp_mul Ea Eb hsa hsb hfa hfb hH
  have hB1 : ∀ s : ℂ, 1 < s.re → B s ≠ 0 := mul_pow_ne_zero_of_one_lt hsb hfb
  set v : ℝ → ℝ := fun t => gammaPhase G t - gammaPhase G' t with hvdef
  have hvd : ∀ t, HasDerivAt v (gammaPhaseDeriv G t - gammaPhaseDeriv G' t) t := fun t =>
    (hasDerivAt_gammaPhase G t).sub (hasDerivAt_gammaPhase G' t)
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hvd t).continuousAt
  obtain ⟨w, hw⟩ := exists_exp_boundaryValue_add_gammaPhase Ea Eb hsa hsb hfa hfb hH
  have hph : ∀ t : ℝ, A (criticalPoint t) ≠ 0 → B (criticalPoint t) ≠ 0 →
      cexp (((2 * (boundaryValue ℓ t + v t) : ℝ) : ℂ) * I) = w := fun t h1 h2 =>
    hw t (left_ne_zero_of_mul h1) (left_ne_zero_of_mul h2)
  have hAB : Differentiable ℂ fun s => A s * B s := hA.mul hB
  have hAB2 : A 2 * B 2 ≠ 0 := by
    have hB2 := hB1 2 (by norm_num)
    refine mul_ne_zero ?_ hB2
    have e : A 2 = cexp (ℓ 2) * B 2 := hid 2 (by norm_num)
    rw [e]
    exact mul_ne_zero (Complex.exp_ne_zero _) hB2
  set Z : Set ℝ := {t | A (criticalPoint t) * B (criticalPoint t) = 0} with hZdef
  have hZ : Z.Countable := countable_zeros hAB hAB2
  obtain ⟨C₁, t₁, ht₁, hC₁⟩ := abs_gammaPhaseDeriv_sub_le G
  obtain ⟨C₂, t₂, ht₂, hC₂⟩ := abs_gammaPhaseDeriv_sub_le G'
  obtain ⟨Cg, Tg, hCg⟩ := exists_sum_orders_le hsa hfa
  obtain ⟨Ch, Th, hCh⟩ := exists_sum_orders_le hsb hfb
  set Δ := G.degree - G'.degree with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hd' : 0 ≤ G'.degree := by
    unfold GammaFactor.degree
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (G'.lambda_pos j).le)
  refine ⟨Δ / 2 + |C₁| + |C₂| + Real.pi * (|Cg| + |Ch|),
    max (max (2 * t₁) (2 * t₂)) (max (max Tg Th) 2), fun T hT y hy => ?_⟩
  have hT1 : 2 * t₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : 2 * t₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTg : Tg ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hT
  have hTh : Th ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hT
  have hT2' : 2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 ≤ T := by linarith
  set L := Δ / 2 * Real.log (5 * T / 2) + |C₁| + |C₂| with hL
  have hfinS := finite_zeros_Icc hAB hAB2 (T / 2) (5 * T / 2)
  set S := hfinS.toFinset with hSdef
  have hmemS : ∀ x, x ∈ S ↔ x ∈ Icc (T / 2) (5 * T / 2) ∧
      A (criticalPoint x) * B (criticalPoint x) = 0 := fun x => by
    rw [hSdef, Set.Finite.mem_toFinset]
    rfl
  obtain ⟨n, hn⟩ : ∃ n : ℝ → ℝ, ∀ x, n x = Real.pi * ((analyticOrderNatAt A (criticalPoint x) : ℝ) +
      analyticOrderNatAt B (criticalPoint x)) := ⟨_, fun _ => rfl⟩
  have hn0 : ∀ x ∈ S, 0 ≤ n x := fun x _ => by rw [hn]; positivity
  have hclaim : ∀ a' b' : ℝ, a' ≤ b' → T / 2 ≤ a' → b' ≤ 5 * T / 2 → a' ∉ Z → b' ∉ Z →
      |u b' - u a'| ≤ L * (b' - a') + ∑ x ∈ S, if x ∈ Ioo a' b' then n x else 0 := by
    intro a' b' hab ha hb haZ hbZ
    set S' := S.filter fun x => x ∈ Ioo a' b' with hS'
    have hS'e : (S' : Set ℝ) = {t : ℝ | A (criticalPoint t) * B (criticalPoint t) = 0} ∩
        Ioo a' b' := by
      ext x
      simp only [hS', Finset.coe_filter, mem_ofPred_eq, mem_inter_iff, hmemS]
      constructor
      · rintro ⟨⟨-, h0⟩, hx⟩
        exact ⟨h0, hx⟩
      · rintro ⟨h0, hx⟩
        exact ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, h0⟩, hx⟩
    have hvar := abs_sub_le_sum_orders hl hA hB hid hB1 hv hph hab haZ hbZ S' hS'e
    rw [hS', Finset.sum_filter] at hvar
    simp only [← hn] at hvar
    have hvb : |v b' - v a'| ≤ L * (b' - a') := by
      have := norm_image_sub_le_of_norm_deriv_le_segment' (f := v)
        (f' := fun t => gammaPhaseDeriv G t - gammaPhaseDeriv G' t) (C := L)
        (fun x _ => (hvd x).hasDerivWithinAt) (fun x hx => by
          rw [Real.norm_eq_abs, hL, hΔ]
          refine (abs_deriv_gammaPhase_sub_le hC₁ hC₂ hlt (X := 5 * T / 2)
            (by linarith [hx.1]) (by linarith [hx.1]) (by linarith [hx.1])
            (by linarith [hx.2])).trans ?_
          linarith [le_abs_self C₁, le_abs_self C₂])
        b' (right_mem_Icc.mpr hab)
      rwa [Real.norm_eq_abs] at this
    have e : u b' - u a' = ((u b' + v b') - (u a' + v a')) - (v b' - v a') := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  have hjump : ∀ t ∈ Icc T (2 * T), t ∉ Z → t - y ∉ Z →
      |u t - u (t - y)| ≤
        L * |y| + ∑ x ∈ S, (Ioo (x + min y 0) (x + max y 0)).indicator (fun _ => n x) t := by
    intro t ht h0 h1
    have hy' := abs_le.mp hy
    have hmm : max t (t - y) - min t (t - y) = |y| := by
      rw [max_sub_min_eq_abs', sub_sub_cancel]
    have hu' : |u t - u (t - y)| = |u (max t (t - y)) - u (min t (t - y))| := by
      rcases le_total t (t - y) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
      · rw [max_eq_left h, min_eq_right h]
    have hmin : min t (t - y) ∉ Z := by
      rcases min_choice t (t - y) with h | h <;> rw [h] <;> assumption
    have hmax : max t (t - y) ∉ Z := by
      rcases max_choice t (t - y) with h | h <;> rw [h] <;> assumption
    have hc := hclaim _ _ min_le_max (by
      rw [le_min_iff]; constructor <;> linarith [ht.1, ht.2]) (by
      rw [max_le_iff]; constructor <;> linarith [ht.1, ht.2]) hmin hmax
    rw [hu', ← hmm]
    refine hc.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Set.indicator_apply]
    by_cases hx : t ∈ Ioo (x + min y 0) (x + max y 0)
    · rw [ite_eq_left ((mem_Ioo_min_max_iff x t y).mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (fun h => hx ((mem_Ioo_min_max_iff x t y).mp h)), ite_eq_right hx]
  have hmain := integral_abs_sub_le_of_jumps (u := u)
    (measurable_boundaryValue hl.continuousOn) hZ hT0 S n hn0 hjump
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg y))
  have hsumA : ∑ x ∈ S, (analyticOrderNatAt A (criticalPoint x) : ℝ) ≤
      G.degree / Real.pi * T * Real.log T + Cg * T := by
    have e : ∀ x ∈ S, (analyticOrderNatAt A (criticalPoint x) : ℝ) =
        analyticOrderNatAt g (criticalPoint x) := fun x _ => by
      rw [hAdef, analyticOrderNatAt_mul_pow hfa.1 m' (criticalPoint_ne_one x)]
    rw [Finset.sum_congr rfl e, ← sum_orders_eq_sum_filter hfa.1]
    refine hCg T hTg _ fun x hx => ?_
    rw [Finset.mem_filter, hmemS] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.2⟩
  have hsumB : ∑ x ∈ S, (analyticOrderNatAt B (criticalPoint x) : ℝ) ≤
      G'.degree / Real.pi * T * Real.log T + Ch * T := by
    have e : ∀ x ∈ S, (analyticOrderNatAt B (criticalPoint x) : ℝ) =
        analyticOrderNatAt h (criticalPoint x) := fun x _ => by
      rw [hBdef, analyticOrderNatAt_mul_pow hfb.1 m (criticalPoint_ne_one x)]
    rw [Finset.sum_congr rfl e, ← sum_orders_eq_sum_filter hfb.1]
    refine hCh T hTh _ fun x hx => ?_
    rw [Finset.mem_filter, hmemS] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.2⟩
  have hsum : ∑ x ∈ S, n x ≤ (G.degree + G'.degree) * T * Real.log T +
      Real.pi * (|Cg| + |Ch|) * T := by
    simp only [hn]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hpi := Real.pi_pos
    have hpi0 := Real.pi_ne_zero
    have e1 : Real.pi * (G.degree / Real.pi * T * Real.log T + Cg * T +
        (G'.degree / Real.pi * T * Real.log T + Ch * T)) =
        (G.degree + G'.degree) * T * Real.log T + Real.pi * (Cg + Ch) * T := by
      field_simp
      ring
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hsumA hsumB) hpi.le
    rw [e1] at h1
    have h2 : Real.pi * (Cg + Ch) * T ≤ Real.pi * (|Cg| + |Ch|) * T := by
      gcongr
      · exact le_abs_self _
      · exact le_abs_self _
    linarith
  have hlog : Real.log (5 * T / 2) ≤ Real.log T + 1 := by
    have hT' : 0 < T := by linarith
    rw [show 5 * T / 2 = (5 / 2) * T by ring, Real.log_mul (by norm_num) hT'.ne']
    have h52 : Real.log (5 / 2) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hTL : T * L ≤ Δ / 2 * T * Real.log T + (Δ / 2 + |C₁| + |C₂|) * T := by
    rw [hL]
    have := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by linarith : (0 : ℝ) ≤ Δ / 2) hT0)
    linarith
  have hfin : Δ / 2 * T * Real.log T + (G.degree + G'.degree) * T * Real.log T ≤
      2 * G.degree * T * Real.log T := by
    have : 0 ≤ T * Real.log T := mul_nonneg hT0 hlogT
    rw [hΔ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) this]
  linarith

end B0123
