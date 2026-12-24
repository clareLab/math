module

public import SelbergOrthogonality.GapTwo.LogPhase

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

theorem exp_term_dom {e κ B A : ℝ} (hκ : e < κ) (hA : 0 < A) :
    ∃ K, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → |B| * Real.exp (e * u) ≤ A * Real.exp (κ * u) + K := by
  rcases le_or_gt e 0 with he | he
  · refine ⟨|B|, abs_nonneg _, fun u hu => ?_⟩
    have h1 : Real.exp (e * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 ≤ A * Real.exp (κ * u) := by positivity
    nlinarith [abs_nonneg B]
  · obtain ⟨K, hK0, hK⟩ := poly_dom (c := |B|) he.le hκ (abs_nonneg _) hA
    refine ⟨K, hK0, fun u hu => ?_⟩
    have := hK (Real.exp u) (Real.exp_pos _).le
    rwa [← Real.exp_mul, ← Real.exp_mul, mul_comm u e, mul_comm u κ] at this

theorem exp_sum_dom {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (S : Finset ℝ) (B : ℝ → ℝ)
    (hS : ∀ e ∈ S, e < κ) (a : ℝ) :
    ∃ C, ∀ u : ℝ, 0 ≤ u →
      -(c * Real.exp (κ * u)) + ∑ e ∈ S, |B e| * Real.exp (e * u) + a * u ≤ C - u := by
  have hcard : (0 : ℝ) < S.card + 1 := by positivity
  have hdom : ∀ e ∈ S, ∃ K, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u →
      |B e| * Real.exp (e * u) ≤ c / 2 / (S.card + 1) * Real.exp (κ * u) + K :=
    fun e he => exp_term_dom (hS e he) (by positivity)
  choose! K hK0 hK using hdom
  refine ⟨∑ e ∈ S, K e + (a + 1) ^ 2 / (c * κ ^ 2), fun u hu => ?_⟩
  have hsum : ∑ e ∈ S, |B e| * Real.exp (e * u) ≤
      c / 2 * Real.exp (κ * u) + ∑ e ∈ S, K e := by
    calc ∑ e ∈ S, |B e| * Real.exp (e * u)
        ≤ ∑ e ∈ S, (c / 2 / (S.card + 1) * Real.exp (κ * u) + K e) :=
          Finset.sum_le_sum fun e he => hK e he u hu
      _ = S.card * (c / 2 / (S.card + 1)) * Real.exp (κ * u) + ∑ e ∈ S, K e := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ c / 2 * Real.exp (κ * u) + ∑ e ∈ S, K e := by
          gcongr
          rw [mul_div_assoc', div_le_iff₀ hcard]
          nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ κ * u by positivity)
  have hquad : -(c / 2 * Real.exp (κ * u)) + (a + 1) * u ≤ (a + 1) ^ 2 / (c * κ ^ 2) := by
    have h1 : -(c / 2 * Real.exp (κ * u)) ≤ -(c / 2 * ((κ * u) ^ 2 / 2)) := by
      have : (κ * u) ^ 2 / 2 ≤ Real.exp (κ * u) := by nlinarith
      nlinarith
    have h2 : -(c / 2 * ((κ * u) ^ 2 / 2)) + (a + 1) * u ≤ (a + 1) ^ 2 / (c * κ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c * κ ^ 2 * u - 2 * (a + 1)), mul_pos hc (pow_pos hκ 2)]
    linarith
  linarith

theorem integrable_of_exp_abs {g : ℝ → ℂ} (hg : Continuous g) {C m : ℝ} (hm : 0 < m)
    (h : ∀ u, ‖g u‖ ≤ C * Real.exp (-(m * |u|))) : Integrable g :=
  ((integrable_exp_neg_abs hm).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall h)

theorem F1_exponent_le (d κ : ℝ) {S : Finset ℝ} (hκS : κ ∈ S) (b : ℝ → ℝ) (Y X Λ u θ : ℝ) :
    -(Y / X) * (Real.exp (κ * u) * Real.cos (κ * θ)) -
        Λ * (Real.exp (1 / d * u) * Real.sin (1 / d * θ) -
          ∑ e ∈ S, b e * (Real.exp (e * u) * Real.sin (e * θ))) ≤
      -((Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ)) * Real.exp (κ * u)) +
        |Λ| * Real.exp (1 / d * u) + ∑ e ∈ S.erase κ, |Λ * b e| * Real.exp (e * u) := by
  rw [← Finset.add_sum_erase S _ hκS]
  have h1 : -(Λ * (Real.exp (1 / d * u) * Real.sin (1 / d * θ))) ≤ |Λ| * Real.exp (1 / d * u) := by
    have := Real.neg_one_le_sin (1 / d * θ)
    have := Real.sin_le_one (1 / d * θ)
    have hE := Real.exp_pos (1 / d * u)
    rcases le_total 0 Λ with hΛ | hΛ
    · rw [abs_of_nonneg hΛ]; nlinarith [mul_nonneg hΛ hE.le]
    · rw [abs_of_nonpos hΛ]; nlinarith [mul_nonneg (neg_nonneg.mpr hΛ) hE.le]
  have h2 : ∀ e ∈ S.erase κ, Λ * (b e * (Real.exp (e * u) * Real.sin (e * θ))) ≤
      |Λ * b e| * Real.exp (e * u) := by
    intro e _
    have hE := Real.exp_pos (e * u)
    have hs : |Real.sin (e * θ)| ≤ 1 := Real.abs_sin_le_one _
    calc Λ * (b e * (Real.exp (e * u) * Real.sin (e * θ)))
        = (Λ * b e) * Real.exp (e * u) * Real.sin (e * θ) := by ring
      _ ≤ |(Λ * b e) * Real.exp (e * u) * Real.sin (e * θ)| := le_abs_self _
      _ = |Λ * b e| * Real.exp (e * u) * |Real.sin (e * θ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hE]
      _ ≤ |Λ * b e| * Real.exp (e * u) * 1 := by gcongr
      _ = |Λ * b e| * Real.exp (e * u) := mul_one _
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at h3
  nlinarith

theorem F1_bound {d κ : ℝ} (hd : 0 < d) (hκd : 1 / d < κ) {S : Finset ℝ} (hκS : κ ∈ S)
    (hS : ∀ e ∈ S, 0 < e ∧ e ≤ κ) (b : ℝ → ℝ) (Y X Λ : ℝ) {w : ℂ} (hw : 0 < w.re)
    {c T : ℝ} (hc : 0 < c) :
    ∃ C m : ℝ, 0 < m ∧ ∀ u θ : ℝ, |θ| ≤ T →
      c ≤ Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ) →
      ‖F1 d κ S b Y X Λ w ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (-(min 1 w.re * |u|)) := by
  have hκ : 0 < κ := lt_trans (by positivity) hκd
  obtain ⟨K1, -, hK1⟩ := exp_term_dom (B := Λ) hκd (show 0 < c / 2 by positivity)
  obtain ⟨C2, hC2⟩ := exp_sum_dom hκ (show 0 < c / 2 by positivity) (S.erase κ)
    (fun e => Λ * b e) (fun e he => lt_of_le_of_ne (hS e (Finset.mem_of_mem_erase he)).2
      (Finset.ne_of_mem_erase he)) w.re
  set M := |Λ| + ∑ e ∈ S.erase κ, |Λ * b e|
  refine ⟨Real.exp (|w.im| * T + max (K1 + C2) M), min 1 w.re, lt_min one_pos hw,
    fun u θ hθ hcθ => ?_⟩
  rw [norm_F1, Psi_im, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hE := F1_exponent_le d κ hκS b Y X Λ u θ
  have hwim : -(w.im * θ) ≤ |w.im| * T := by
    have := abs_mul w.im θ
    have := neg_abs_le (w.im * θ)
    have : |w.im| * |θ| ≤ |w.im| * T := by gcongr
    linarith
  have htop : -((Y / X * Real.cos (κ * θ) - Λ * b κ * Real.sin (κ * θ)) * Real.exp (κ * u)) ≤
      -(c * Real.exp (κ * u)) := by
    have := Real.exp_pos (κ * u)
    nlinarith
  rcases le_total 0 u with hu | hu
  · have h1 := hK1 u hu
    have h2 := hC2 u hu
    have hm : min 1 w.re * |u| ≤ u := by
      rw [abs_of_nonneg hu]; nlinarith [min_le_left 1 w.re]
    have : -(c * Real.exp (κ * u)) = -(c / 2 * Real.exp (κ * u)) - c / 2 * Real.exp (κ * u) := by
      ring
    nlinarith [le_max_left (K1 + C2) M]
  · have hexp1 : Real.exp (1 / d * u) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ 1 / d := by positivity
      nlinarith)
    have hsum : ∑ e ∈ S.erase κ, |Λ * b e| * Real.exp (e * u) ≤ ∑ e ∈ S.erase κ, |Λ * b e| := by
      refine Finset.sum_le_sum fun e he => ?_
      have he0 := (hS e (Finset.mem_of_mem_erase he)).1
      have : Real.exp (e * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have := abs_nonneg (Λ * b e)
      nlinarith
    have hc0 : -(c * Real.exp (κ * u)) ≤ 0 := by
      have := Real.exp_pos (κ * u); nlinarith
    have hm : min 1 w.re * |u| ≤ w.re * (-u) := by
      rw [abs_of_nonpos hu]; nlinarith [min_le_right 1 w.re]
    have hΛ : |Λ| * Real.exp (1 / d * u) ≤ |Λ| := by
      have := abs_nonneg Λ; nlinarith
    nlinarith [le_max_right (K1 + C2) M]

theorem F2_bound {d Λ : ℝ} (hd : 0 < d) {w : ℂ} (hw : 0 < w.re) {c T : ℝ} (hc : 0 < c) :
    ∃ C m : ℝ, 0 < m ∧ ∀ u θ : ℝ, |θ| ≤ T → c ≤ Λ * Real.sin (1 / d * θ) →
      ‖F2 d Λ w ((u : ℂ) + θ * I)‖ ≤ C * Real.exp (-(min 1 w.re * |u|)) := by
  obtain ⟨C2, hC2⟩ := exp_sum_dom (show 0 < 1 / d by positivity) hc ∅ (fun _ => 0)
    (fun e he => absurd he (Finset.notMem_empty e)) w.re
  refine ⟨Real.exp (|w.im| * T + max C2 0), min 1 w.re, lt_min one_pos hw,
    fun u θ hθ hcθ => ?_⟩
  rw [norm_F2, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hwim : -(w.im * θ) ≤ |w.im| * T := by
    have := abs_mul w.im θ
    have := neg_abs_le (w.im * θ)
    have : |w.im| * |θ| ≤ |w.im| * T := by gcongr
    linarith
  have hE := Real.exp_pos (1 / d * u)
  have htop : -(Λ * (Real.exp (1 / d * u) * Real.sin (1 / d * θ))) ≤
      -(c * Real.exp (1 / d * u)) := by nlinarith
  rcases le_total 0 u with hu | hu
  · have h2 := hC2 u hu
    simp only [Finset.sum_empty, add_zero] at h2
    have hm : min 1 w.re * |u| ≤ u := by
      rw [abs_of_nonneg hu]; nlinarith [min_le_left 1 w.re]
    nlinarith [le_max_left C2 0]
  · have hm : min 1 w.re * |u| ≤ w.re * (-u) := by
      rw [abs_of_nonpos hu]; nlinarith [min_le_right 1 w.re]
    nlinarith [le_max_right C2 0]

theorem exp_e_bound {s p a : ℝ} (hs : 0 < s) (hp : 0 < p) (_ha : 0 < a) :
    ∃ C : ℝ, ∀ u : ℝ, Real.exp (-(s * Real.exp (p * u)) + a * u) ≤
      C * Real.exp (-(min 1 a * |u|)) := by
  obtain ⟨C2, hC2⟩ := exp_sum_dom hp hs ∅ (fun _ => 0)
    (fun e he => absurd he (Finset.notMem_empty e)) a
  refine ⟨Real.exp (max C2 0), fun u => ?_⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hE := Real.exp_pos (p * u)
  rcases le_total 0 u with hu | hu
  · have h2 := hC2 u hu
    simp only [Finset.sum_empty, add_zero] at h2
    have hm : min 1 a * |u| ≤ u := by
      rw [abs_of_nonneg hu]; nlinarith [min_le_left 1 a]
    nlinarith [le_max_left C2 0]
  · have hm : min 1 a * |u| ≤ a * (-u) := by
      rw [abs_of_nonpos hu]; nlinarith [min_le_right 1 a]
    nlinarith [le_max_right C2 0, mul_pos hs hE]

theorem integrable_exp_e {s p a : ℝ} (hs : 0 < s) (hp : 0 < p) (ha : 0 < a) :
    Integrable fun u : ℝ => Real.exp (-(s * Real.exp (p * u)) + a * u) := by
  obtain ⟨C, hC⟩ := exp_e_bound hs hp ha
  refine ((integrable_exp_neg_abs (lt_min one_pos ha)).const_mul C).mono'
    (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hC u

def expInt (s p a : ℝ) : ℝ := ∫ u : ℝ, Real.exp (-(s * Real.exp (p * u)) + a * u)

theorem expInt_scale {s p a Λ : ℝ} (hp : 0 < p) (hΛ : 0 < Λ) :
    ∫ u : ℝ, Real.exp (-(Λ * s * Real.exp (p * u)) + a * u) = Λ ^ (-(a / p)) * expInt s p a := by
  unfold expInt
  rw [← integral_add_right_eq_self (μ := volume)
    (fun v : ℝ => Real.exp (-(s * Real.exp (p * v)) + a * v)) (Real.log Λ / p),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [Real.rpow_def_of_pos hΛ, ← Real.exp_add]
  congr 1
  rw [show p * (u + Real.log Λ / p) = p * u + Real.log Λ by field_simp, Real.exp_add,
    Real.exp_log hΛ]
  field_simp
  ring

theorem expInt_tail {s p a Λ c : ℝ} (hs : 0 < s) (hp : 0 < p) (ha : 0 < a) (hΛ : 0 < Λ) :
    ∫ u in Ioi c, Real.exp (-(Λ * s * Real.exp (p * u)) + a * u) ≤
      Real.exp (-(Λ * (s / 2) * Real.exp (p * c))) * (Λ ^ (-(a / p)) * expInt (s / 2) p a) := by
  rw [← expInt_scale hp hΛ, ← integral_const_mul]
  have hint := (integrable_exp_e (show 0 < Λ * (s / 2) by positivity) hp ha).const_mul
    (Real.exp (-(Λ * (s / 2) * Real.exp (p * c))))
  refine (setIntegral_mono_on ?_ hint.integrableOn measurableSet_Ioi fun u hu => ?_).trans
    (setIntegral_le_integral hint (Eventually.of_forall fun _ => by positivity))
  · refine (hint.integrableOn).mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : Real.exp (p * c) ≤ Real.exp (p * u) := Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hu])
    nlinarith [mul_pos hΛ hs]
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : Real.exp (p * c) ≤ Real.exp (p * u) := Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hu])
    nlinarith [mul_pos hΛ hs]

end Selberg.GapTwo
