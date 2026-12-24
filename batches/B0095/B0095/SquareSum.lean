module

public import B0095.MeanSquare

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

theorem sqrt_add_le_add_sqrt {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : √(y + z) ≤ √y + √z := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hy
  have h2 := Real.sq_sqrt hz
  have h3 := mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg z)
  nlinarith

theorem sqrt_le_exp_half (y : ℝ) : √y ≤ Real.exp (y / 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [sq, ← Real.exp_add, add_halves]
  linarith [Real.add_one_le_exp y]

theorem hasDerivAt_neg_exp_neg_mul_div {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    HasDerivAt (fun u => -Real.exp (-(c * u)) / c) (Real.exp (-(c * u))) u := by
  have h1 : HasDerivAt (fun y => -(c * y)) (-(c * 1)) u := ((hasDerivAt_id' u).const_mul c).neg
  have h2 : HasDerivAt (fun y => Real.exp (-(c * y))) (Real.exp (-(c * u)) * -(c * 1)) u :=
    h1.exp
  have h3 : HasDerivAt (fun y => -Real.exp (-(c * y)) / c)
      (-(Real.exp (-(c * u)) * -(c * 1)) / c) u := h2.neg.div_const c
  convert h3 using 1
  rw [eq_div_iff hc]
  ring

theorem hasDerivAt_weight_mul_linear (a L c u : ℝ) :
    HasDerivAt (fun u => a * c * u + (a * L - c) / 2 * (u * u) - L / 3 * (u * (u * u)))
      ((a - u) * (u * L + c)) u := by
  have h1 := (hasDerivAt_id' u).const_mul (a * c)
  have h2 : HasDerivAt (fun y => (a * L - c) / 2 * (y * y)) ((a * L - c) / 2 * (1 * u + u * 1)) u :=
    ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).const_mul ((a * L - c) / 2)
  have h3 : HasDerivAt (fun y => L / 3 * (y * (y * y)))
      (L / 3 * (1 * (u * u) + u * (1 * u + u * 1))) u :=
    ((hasDerivAt_id' u).mul ((hasDerivAt_id' u).mul (hasDerivAt_id' u))).const_mul (L / 3)
  convert (h1.add h2).sub h3 using 1
  ring

theorem integral_majorant_eq {a L c k₀ k₁ k₂ k₃ k₄ : ℝ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..a, (k₀ * ((a - u) * (u * L + c)) + k₁ * Real.exp (-((2 * L) * u)) +
        k₂ * Real.exp (-((L / 2) * u)) + k₃ * Real.exp (-(L * u)) + k₄) =
      k₀ * (L * a ^ 3 / 6 + c * a ^ 2 / 2) +
        k₁ * ((1 - Real.exp (-((2 * L) * a))) / (2 * L)) +
        k₂ * ((1 - Real.exp (-((L / 2) * a))) / (L / 2)) +
        k₃ * ((1 - Real.exp (-(L * a))) / L) + k₄ * a := by
  have h2L : 2 * L ≠ 0 := by positivity
  have hL2 : L / 2 ≠ 0 := by positivity
  have hd : ∀ u ∈ uIcc (0 : ℝ) a, HasDerivAt (fun u =>
      k₀ * (a * c * u + (a * L - c) / 2 * (u * u) - L / 3 * (u * (u * u))) +
        k₁ * (-Real.exp (-((2 * L) * u)) / (2 * L)) +
        k₂ * (-Real.exp (-((L / 2) * u)) / (L / 2)) +
        k₃ * (-Real.exp (-(L * u)) / L) + k₄ * u)
      (k₀ * ((a - u) * (u * L + c)) + k₁ * Real.exp (-((2 * L) * u)) +
        k₂ * Real.exp (-((L / 2) * u)) + k₃ * Real.exp (-(L * u)) + k₄) u := by
    intro u _
    have h := (((((hasDerivAt_weight_mul_linear a L c u).const_mul k₀).add
      ((hasDerivAt_neg_exp_neg_mul_div h2L u).const_mul k₁)).add
      ((hasDerivAt_neg_exp_neg_mul_div hL2 u).const_mul k₂)).add
      ((hasDerivAt_neg_exp_neg_mul_div hL.ne' u).const_mul k₃)).add
      ((hasDerivAt_id' u).const_mul k₄)
    convert h using 1
    ring
  have hc : Continuous fun u : ℝ => k₀ * ((a - u) * (u * L + c)) +
      k₁ * Real.exp (-((2 * L) * u)) + k₂ * Real.exp (-((L / 2) * u)) +
      k₃ * Real.exp (-(L * u)) + k₄ := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

def errorTerm (T a : ℝ) : ℝ :=
  √(meanValueConstant * primeMomentConstant / 4 * Real.exp (a * Real.log T)) *
      (Real.log T + 1) + √(remainderConstant * T) + √truncationConstant * Real.log (T + 6)

def pairSumBound (T a u : ℝ) : ℝ :=
  (√(T / 4 * (u * Real.log T + primeSquareConstant + 1)) +
    √T / 2 * Real.exp (-(Real.log T * u)) * (Real.log (T + 2) + logDerivLeftConstant) +
    errorTerm T a) ^ 2

theorem errorTerm_nonneg (T a : ℝ) (hT : 1 ≤ T) : 0 ≤ errorTerm T a := by
  unfold errorTerm
  have h1 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h2 : 0 ≤ Real.log (T + 6) := Real.log_nonneg (by linarith)
  positivity

theorem continuous_pairSumBound (T a : ℝ) : Continuous (pairSumBound T a) := by
  unfold pairSumBound
  have h1 : Continuous fun u : ℝ => √(T / 4 * (u * Real.log T + primeSquareConstant + 1)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have h2 : Continuous fun u : ℝ => √T / 2 * Real.exp (-(Real.log T * u)) *
      (Real.log (T + 2) + logDerivLeftConstant) := by fun_prop
  exact ((h1.add h2).add continuous_const).pow 2

theorem pairSum_le_pairSumBound {T a u : ℝ} (hT : 1 ≤ T) (hu0 : 0 ≤ u) (hua : u ≤ a)
    (ha : a ≤ 1) : pairSum T u ≤ pairSumBound T a u := by
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx1 : 1 ≤ Real.exp (u * Real.log T) := Real.one_le_exp (mul_nonneg hu0 hL)
  have huL : u * Real.log T ≤ Real.log T := mul_le_of_le_one_left hL (hua.trans ha)
  have hxT : Real.exp (u * Real.log T) ≤ T := by
    calc Real.exp (u * Real.log T) ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr huL
      _ = T := Real.exp_log hT0
  have h := integral_norm_zeroSumTrunc_sq_le hx1 hxT
  have hxi : (Real.exp (u * Real.log T))⁻¹ = Real.exp (-(Real.log T * u)) := by
    rw [← Real.exp_neg, mul_comm]
  rw [Real.log_exp, hxi] at h
  have hM := meanValueConstant_nonneg
  have hC4 := primeMomentConstant_nonneg
  have hC3 := primeSquareConstant_nonneg
  have hC1 := logDerivLeftConstant_nonneg
  have hc₁0 : 0 ≤ meanValueConstant * primeMomentConstant / 4 := by positivity
  have huL0 : 0 ≤ u * Real.log T := mul_nonneg hu0 hL
  have hA : √(T / 4 * (u * Real.log T + primeSquareConstant + 1) +
      meanValueConstant * primeMomentConstant / 4 * Real.exp (u * Real.log T) *
        (u * Real.log T + 1) ^ 2) ≤
      √(T / 4 * (u * Real.log T + primeSquareConstant + 1)) +
        √(meanValueConstant * primeMomentConstant / 4 * Real.exp (a * Real.log T)) *
          (Real.log T + 1) := by
    refine (sqrt_add_le_add_sqrt (by positivity) (by positivity)).trans
      (add_le_add le_rfl ?_)
    rw [Real.sqrt_mul (mul_nonneg hc₁0 (Real.exp_pos _).le), Real.sqrt_sq (by positivity)]
    have hxa : Real.exp (u * Real.log T) ≤ Real.exp (a * Real.log T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hua hL)
    exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxa hc₁0)) (by linarith)
      (by positivity) (Real.sqrt_nonneg _)
  have h6 : 0 ≤ Real.log (T + 6) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  unfold pairSumBound
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  unfold errorTerm
  linarith

theorem weight_mul_pairSumBound_le {T a η u : ℝ} (hT : 1 ≤ T) (hη : 0 < η) (hu0 : 0 ≤ u)
    (hua : u ≤ a) :
    (a - u) * pairSumBound T a u ≤
      (1 + η) * (T / 4) * ((a - u) * (u * Real.log T + (primeSquareConstant + 1))) +
        (1 + η) * a * (T / 4 * (Real.log (T + 2) + logDerivLeftConstant) ^ 2) *
          Real.exp (-((2 * Real.log T) * u)) +
        (1 + η) * a * (T / 2 * (Real.log (T + 2) + logDerivLeftConstant)) *
          Real.exp (-((Real.log T / 2) * u)) +
        (1 + η) * a * (T / 2 * (Real.log (T + 2) + logDerivLeftConstant) *
          √(primeSquareConstant + 1)) * Real.exp (-(Real.log T * u)) +
        (1 + 1 / η) * a * errorTerm T a ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  set L := Real.log T with hLdef
  have hC3 := primeSquareConstant_nonneg
  have hC1 := logDerivLeftConstant_nonneg
  set c₃ := primeSquareConstant + 1 with hc₃
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; linarith
  set Λ := Real.log (T + 2) + logDerivLeftConstant with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    linarith
  set E := errorTerm T a with hE
  have hE0 : 0 ≤ E := errorTerm_nonneg T a hT
  set e₀ := Real.exp (-(L * u)) with he₀
  set e₁ := Real.exp (-((L / 2) * u)) with he₁
  set e₂ := Real.exp (-((2 * L) * u)) with he₂
  have he₀0 : 0 ≤ e₀ := (Real.exp_pos _).le
  have he₁0 : 0 ≤ e₁ := (Real.exp_pos _).le
  have he₂0 : 0 ≤ e₂ := (Real.exp_pos _).le
  have huL0 : 0 ≤ u * L := mul_nonneg hu0 hL
  set p := √(T / 4 * (u * L + primeSquareConstant + 1)) with hp
  set q := √T / 2 * e₀ * Λ with hq
  have hsT : √T ^ 2 = T := Real.sq_sqrt hT0.le
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hp2 : p ^ 2 = T / 4 * (u * L + c₃) := by
    rw [hp, Real.sq_sqrt (by positivity), hc₃]
    ring
  have he02 : e₀ ^ 2 = e₂ := by
    rw [he₀, he₂, sq, ← Real.exp_add]
    congr 1
    ring
  have hq2 : q ^ 2 = T / 4 * Λ ^ 2 * e₂ := by
    rw [hq, ← he02]
    linear_combination (e₀ ^ 2 * Λ ^ 2 / 4) * hsT
  set s₁ := √(u * L) with hs₁
  set s₂ := √c₃ with hs₂
  have hs₁0 : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂0 : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hpb : p ≤ √T / 2 * (s₁ + s₂) := by
    rw [hp, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (√T / 2 * (s₁ + s₂)) ^ 2 = T / 4 * (u * L + c₃) + T / 2 * (s₁ * s₂) := by
      calc (√T / 2 * (s₁ + s₂)) ^ 2 = √T ^ 2 / 4 * (s₁ ^ 2 + s₂ ^ 2) +
          √T ^ 2 / 2 * (s₁ * s₂) := by ring
        _ = _ := by rw [hsT, hs₁, hs₂, Real.sq_sqrt huL0, Real.sq_sqrt hc₃0]
    rw [e, hc₃]
    have : 0 ≤ T / 2 * (s₁ * s₂) := by positivity
    linarith
  have hs₁e : s₁ * e₀ ≤ e₁ := by
    calc s₁ * e₀ ≤ Real.exp (u * L / 2) * e₀ :=
          mul_le_mul_of_nonneg_right (sqrt_le_exp_half (u * L)) he₀0
      _ = e₁ := by
          rw [he₀, he₁, ← Real.exp_add]
          congr 1
          ring
  have hpq : 2 * p * q ≤ T / 2 * Λ * e₁ + T / 2 * Λ * s₂ * e₀ := by
    have h1 : 2 * p * q ≤ 2 * (√T / 2 * (s₁ + s₂)) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpb (by norm_num)) hq0
    have h2 : 2 * (√T / 2 * (s₁ + s₂)) * q = T / 2 * Λ * (s₁ * e₀) + T / 2 * Λ * s₂ * e₀ := by
      rw [hq]
      linear_combination ((s₁ + s₂) * e₀ * Λ / 2) * hsT
    have h3 : T / 2 * Λ * (s₁ * e₀) ≤ T / 2 * Λ * e₁ :=
      mul_le_mul_of_nonneg_left hs₁e (by positivity)
    linarith
  have hP : (p + q) ^ 2 ≤ T / 4 * (u * L + c₃) +
      (T / 4 * Λ ^ 2 * e₂ + (T / 2 * Λ * e₁ + T / 2 * Λ * s₂ * e₀)) := by
    have : (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * p * q := by ring
    rw [this, hp2, hq2]
    linarith
  set Q := T / 4 * Λ ^ 2 * e₂ + (T / 2 * Λ * e₁ + T / 2 * Λ * s₂ * e₀) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hsq : (p + q + E) ^ 2 ≤ (1 + η) * (p + q) ^ 2 + (1 + 1 / η) * E ^ 2 := by
    have h := sq_add_le_of_pos (p + q) E one_pos hη
    rw [div_one] at h
    exact h
  have hw0 : 0 ≤ a - u := by linarith
  have hη1 : 0 ≤ 1 + η := by linarith
  have hη2 : 0 ≤ 1 + 1 / η := by positivity
  have hB : pairSumBound T a u = (p + q + E) ^ 2 := rfl
  rw [hB]
  calc (a - u) * (p + q + E) ^ 2 ≤ (a - u) * ((1 + η) * (p + q) ^ 2 + (1 + 1 / η) * E ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hw0
    _ ≤ (a - u) * ((1 + η) * (T / 4 * (u * L + c₃) + Q) + (1 + 1 / η) * E ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hP hη1) le_rfl) hw0
    _ = (1 + η) * (T / 4) * ((a - u) * (u * L + c₃)) + (1 + η) * (a - u) * Q +
        (1 + 1 / η) * (a - u) * E ^ 2 := by ring
    _ ≤ (1 + η) * (T / 4) * ((a - u) * (u * L + c₃)) + (1 + η) * a * Q +
        (1 + 1 / η) * a * E ^ 2 := by
        have h1 : (1 + η) * (a - u) * Q ≤ (1 + η) * a * Q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη1) hQ0
        have h2 : (1 + 1 / η) * (a - u) * E ^ 2 ≤ (1 + 1 / η) * a * E ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη2)
            (sq_nonneg E)
        linarith
    _ = _ := by
        rw [hQ]
        ring

def majorant (T a η : ℝ) : ℝ :=
  2 * ((1 + η) * (T / 4) * (Real.log T * a ^ 3 / 6 + (primeSquareConstant + 1) * a ^ 2 / 2) +
    (1 + η) * a * (T / 4 * (Real.log (T + 2) + logDerivLeftConstant) ^ 2) *
      (1 / (2 * Real.log T)) +
    (1 + η) * a * (T / 2 * (Real.log (T + 2) + logDerivLeftConstant)) *
      (1 / (Real.log T / 2)) +
    (1 + η) * a * (T / 2 * (Real.log (T + 2) + logDerivLeftConstant) *
      √(primeSquareConstant + 1)) * (1 / Real.log T) +
    (1 + 1 / η) * a * errorTerm T a ^ 2 * a)

theorem fejerIntegral_le_majorant {T a η : ℝ} (hT : 1 < T) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hη : 0 < η) : fejerIntegral T a ≤ majorant T a η := by
  have hT1 : 1 ≤ T := hT.le
  have hL : 0 < Real.log T := Real.log_pos hT
  have hcU := continuous_pairSumBound T a
  have h1 := fejerIntegral_le ha0.le hcU fun u hu =>
    pairSum_le_pairSumBound hT1 hu.1 hu.2 ha1
  have hC3 := primeSquareConstant_nonneg
  have hC1 := logDerivLeftConstant_nonneg
  have hΛ0 : 0 ≤ Real.log (T + 2) + logDerivLeftConstant := by
    have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    linarith
  set L := Real.log T with hLdef
  set Λ := Real.log (T + 2) + logDerivLeftConstant with hΛ
  set c₃ := primeSquareConstant + 1 with hc₃
  set E := errorTerm T a with hE
  have hT0 : 0 < T := by linarith
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; linarith
  have hη0 : 0 ≤ 1 + η := by linarith
  set k₀ := (1 + η) * (T / 4) with hk₀
  set k₁ := (1 + η) * a * (T / 4 * Λ ^ 2) with hk₁
  set k₂ := (1 + η) * a * (T / 2 * Λ) with hk₂
  set k₃ := (1 + η) * a * (T / 2 * Λ * √c₃) with hk₃
  set k₄ := (1 + 1 / η) * a * E ^ 2 with hk₄
  have hpt : ∀ u ∈ Icc (0 : ℝ) a, (a - u) * pairSumBound T a u ≤
      k₀ * ((a - u) * (u * L + c₃)) + k₁ * Real.exp (-((2 * L) * u)) +
        k₂ * Real.exp (-((L / 2) * u)) + k₃ * Real.exp (-(L * u)) + k₄ := fun u hu =>
    weight_mul_pairSumBound_le hT1 hη hu.1 hu.2
  have hcV : Continuous fun u : ℝ => k₀ * ((a - u) * (u * L + c₃)) +
      k₁ * Real.exp (-((2 * L) * u)) + k₂ * Real.exp (-((L / 2) * u)) +
      k₃ * Real.exp (-(L * u)) + k₄ := by fun_prop
  have hcW : Continuous fun u : ℝ => (a - u) * pairSumBound T a u :=
    (continuous_const.sub continuous_id).mul hcU
  have h2 := intervalIntegral.integral_mono_on ha0.le (hcW.intervalIntegrable (μ := volume) 0 a)
    (hcV.intervalIntegrable (μ := volume) 0 a) hpt
  rw [integral_majorant_eq hL] at h2
  have hk1 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have hk2 : 0 ≤ k₂ := by rw [hk₂]; positivity
  have hk3 : 0 ≤ k₃ := by rw [hk₃]; positivity
  have hb : ∀ c : ℝ, 0 < c → (1 - Real.exp (-(c * a))) / c ≤ 1 / c := fun c hc => by
    gcongr
    linarith [Real.exp_pos (-(c * a))]
  have hb1 := mul_le_mul_of_nonneg_left (hb (2 * L) (by positivity)) hk1
  have hb2 := mul_le_mul_of_nonneg_left (hb (L / 2) (by positivity)) hk2
  have hb3 := mul_le_mul_of_nonneg_left (hb L hL) hk3
  have hm : majorant T a η = 2 * (k₀ * (L * a ^ 3 / 6 + c₃ * a ^ 2 / 2) +
      k₁ * (1 / (2 * L)) + k₂ * (1 / (L / 2)) + k₃ * (1 / L) + k₄ * a) := rfl
  rw [hm]
  linarith

theorem one_le_log_of_six_le {T : ℝ} (hT : 6 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  linarith [show (2.7182818286 : ℝ) ≤ 6 by norm_num]

theorem log_add_le_log_add_one {T c : ℝ} (hc : 0 ≤ c) (hT0 : 0 < T) (hcT : c ≤ T) :
    Real.log (T + c) ≤ Real.log T + 1 := by
  have h1 : Real.log (T + c) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul two_ne_zero hT0.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem majorant_le_aux {T L Λ E a η c₃ C₅ : ℝ} (hT : 0 < T) (hL : 1 ≤ L) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ L + C₅) (hC₅ : 0 ≤ C₅) (hc₃ : 0 ≤ c₃) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hη : 0 < η) :
    2 * ((1 + η) * (T / 4) * (L * a ^ 3 / 6 + c₃ * a ^ 2 / 2) +
      (1 + η) * a * (T / 4 * Λ ^ 2) * (1 / (2 * L)) +
      (1 + η) * a * (T / 2 * Λ) * (1 / (L / 2)) +
      (1 + η) * a * (T / 2 * Λ * √c₃) * (1 / L) +
      (1 + 1 / η) * a * E ^ 2 * a) ≤
    (1 + η) * (T * L / 4) * (a ^ 3 / 3 + a) +
      2 * (1 + η) * T * (c₃ / 8 + C₅ / 4 + C₅ ^ 2 / 8 + (1 + C₅) + (1 + C₅) * √c₃ / 2) +
      2 * (1 + 1 / η) * E ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hη1 : 0 ≤ 1 + η := by linarith
  have hs : 0 ≤ √c₃ := Real.sqrt_nonneg _
  have hiL : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
  have hinv : L * (1 / L) = 1 := mul_one_div_cancel hL0.ne'
  have h1 : Λ ^ 2 * (1 / (2 * L)) ≤ L / 2 + C₅ + C₅ ^ 2 / 2 := by
    have hsq : Λ ^ 2 ≤ (L + C₅) ^ 2 := pow_le_pow_left₀ hΛ0 hΛ 2
    have e : (L + C₅) ^ 2 * (1 / (2 * L)) = L / 2 + C₅ + C₅ ^ 2 / 2 * (1 / L) := by
      linear_combination (L / 2 + C₅) * hinv
    have h2 : C₅ ^ 2 / 2 * (1 / L) ≤ C₅ ^ 2 / 2 :=
      mul_le_of_le_one_right (by positivity) hiL
    calc Λ ^ 2 * (1 / (2 * L)) ≤ (L + C₅) ^ 2 * (1 / (2 * L)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = L / 2 + C₅ + C₅ ^ 2 / 2 * (1 / L) := e
      _ ≤ _ := by linarith
  have h2 : Λ * (1 / (L / 2)) ≤ 2 * (1 + C₅) := by
    have e : (L + C₅) * (1 / (L / 2)) = 2 + 2 * C₅ * (1 / L) := by
      linear_combination 2 * hinv
    have h3 : 2 * C₅ * (1 / L) ≤ 2 * C₅ := mul_le_of_le_one_right (by positivity) hiL
    calc Λ * (1 / (L / 2)) ≤ (L + C₅) * (1 / (L / 2)) :=
          mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = 2 + 2 * C₅ * (1 / L) := e
      _ ≤ _ := by linarith
  have h3 : Λ * (1 / L) ≤ 1 + C₅ := by
    have e : (L + C₅) * (1 / L) = 1 + C₅ * (1 / L) := by linear_combination hinv
    have h4 : C₅ * (1 / L) ≤ C₅ := mul_le_of_le_one_right hC₅ hiL
    calc Λ * (1 / L) ≤ (L + C₅) * (1 / L) := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = 1 + C₅ * (1 / L) := e
      _ ≤ _ := by linarith
  have t1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + η) * a * (T / 4))
  have t2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + η) * a * (T / 2))
  have t3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 + η) * a * (T / 2 * √c₃))
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have t4 := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ (1 + 1 / η) * E ^ 2)
  have hY0 : 0 ≤ C₅ / 4 + C₅ ^ 2 / 8 + (1 + C₅) + (1 + C₅) * √c₃ / 2 := by positivity
  have hin : c₃ * a ^ 2 / 8 + a * (C₅ / 4 + C₅ ^ 2 / 8 + (1 + C₅) + (1 + C₅) * √c₃ / 2) ≤
      c₃ / 8 + (C₅ / 4 + C₅ ^ 2 / 8 + (1 + C₅) + (1 + C₅) * √c₃ / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left ha2 hc₃, mul_le_mul_of_nonneg_left ha1 hY0]
  have t5 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 * (1 + η) * T)
  linarith

theorem errorTerm_sq_le {T a : ℝ} (hT : 6 ≤ T) (ha0 : 0 ≤ a) :
    errorTerm T a ^ 2 ≤ 3 * (remainderConstant * T +
      (4 * (meanValueConstant * primeMomentConstant / 4) + 4 * truncationConstant) *
        (Real.exp (-((1 - a) * Real.log T)) * T) * Real.log T ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hL1 := one_le_log_of_six_le hT
  have hl6 := log_add_le_log_add_one (by norm_num : (0 : ℝ) ≤ 6) hT0 hT
  have hl60 : 0 ≤ Real.log (T + 6) := Real.log_nonneg (by linarith)
  have hM := meanValueConstant_nonneg
  have hC4 := primeMomentConstant_nonneg
  have hRc := remainderConstant_pos
  have hDc := truncationConstant_pos
  have hc₁ : 0 ≤ meanValueConstant * primeMomentConstant / 4 := by positivity
  have hw : Real.exp (a * Real.log T) = Real.exp (-((1 - a) * Real.log T)) * T := by
    have h := Real.exp_log hT0
    calc Real.exp (a * Real.log T) = Real.exp (-((1 - a) * Real.log T) + Real.log T) := by
          congr 1
          ring
      _ = Real.exp (-((1 - a) * Real.log T)) * Real.exp (Real.log T) := Real.exp_add _ _
      _ = _ := by rw [h]
  have hw1 : 1 ≤ Real.exp (-((1 - a) * Real.log T)) * T := by
    rw [← hw]
    exact Real.one_le_exp (mul_nonneg ha0 (by linarith))
  unfold errorTerm
  set w := Real.exp (-((1 - a) * Real.log T)) * T with hwdef
  set c₁ := meanValueConstant * primeMomentConstant / 4 with hc₁def
  set L := Real.log T with hL
  have hsq : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hw0 : 0 ≤ w := by linarith
  set A := √(c₁ * Real.exp (a * L)) * (L + 1) with hA
  set B := √(remainderConstant * T) with hB
  set D := √truncationConstant * Real.log (T + 6) with hD
  have hA2 : A ^ 2 ≤ 4 * c₁ * w * L ^ 2 := by
    rw [hA, mul_pow, Real.sq_sqrt (mul_nonneg hc₁ (Real.exp_pos _).le), hw]
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hc₁ hw0)
    linarith
  have hB2 : B ^ 2 = remainderConstant * T := by
    rw [hB, Real.sq_sqrt (mul_pos hRc hT0).le]
  have hD2 : D ^ 2 ≤ 4 * truncationConstant * w * L ^ 2 := by
    rw [hD, mul_pow, Real.sq_sqrt hDc.le]
    have h1 : Real.log (T + 6) ^ 2 ≤ (L + 1) ^ 2 := pow_le_pow_left₀ hl60 hl6 2
    have h2 : 4 * L ^ 2 ≤ 4 * L ^ 2 * w := le_mul_of_one_le_right (by positivity) hw1
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (hsq.trans h2)) hDc.le
    linarith
  have h3 : (A + B + D) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + D ^ 2) := by
    nlinarith [sq_nonneg (A - B), sq_nonneg (B - D), sq_nonneg (A - D)]
  linarith

theorem tendsto_error_ratio (KA KB b : ℝ) (hb : 0 < b) :
    Tendsto (fun T => KA / Real.log T + KB * (Real.exp (-(b * Real.log T)) * Real.log T))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun T => KA / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun y : ℝ => y ^ 1 * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h3 : Tendsto (fun T => b * Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hb
  have h4 : Tendsto (fun T => KB / b * ((b * Real.log T) ^ 1 * Real.exp (-(b * Real.log T))))
      atTop (𝓝 (KB / b * 0)) := (h2.comp h3).const_mul (KB / b)
  rw [mul_zero] at h4
  have h5 : Tendsto (fun T => KB * (Real.exp (-(b * Real.log T)) * Real.log T)) atTop (𝓝 0) := by
    refine h4.congr fun T => ?_
    have hb' : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    rw [pow_one]
    linear_combination KB * Real.exp (-(b * Real.log T)) * Real.log T * hb'
  simpa using h1.add h5

end B0095
