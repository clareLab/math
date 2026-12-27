module

public import SelbergOrthogonality.ShortPrimes.Weight

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset ComplexConjugate

namespace Selberg.ShortPrimes

theorem conj_ofReal_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    conj ((x : ℂ) ^ s) = (x : ℂ) ^ (conj s) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne), conj_ofReal]

theorem intervalIntegrable_trap_cpow {A B p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (s : ℂ) :
    IntervalIntegrable (fun x : ℝ => (trap A B x : ℂ) * (x : ℂ) ^ s) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ((continuous_ofReal.comp (continuous_trap A B)).continuousOn).mul ?_
  intro x hx
  rw [Set.uIcc_of_le hpq] at hx
  exact (continuousAt_ofReal_cpow_const x s (Or.inr (hp.trans_le hx.1).ne')).continuousWithinAt

theorem cpow_mul_conj_cpow {x : ℝ} (hx : 0 < x) (σ a b : ℝ) :
    (x : ℂ) ^ ((σ : ℂ) + a * I) * conj ((x : ℂ) ^ ((σ : ℂ) + b * I)) =
      ((x ^ (2 * σ) : ℝ) : ℂ) * (x : ℂ) ^ (((a - b : ℝ) : ℂ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [conj_ofReal_cpow hx, ← cpow_add _ _ hx0, ofReal_cpow hx.le, ← cpow_add _ _ hx0]
  congr 1
  simp only [map_add, conj_ofReal, map_mul, conj_I]
  push_cast
  ring

theorem normSq_sum_cpow {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x) (σ : ℝ) (c : ι → ℂ)
    (γ : ι → ℝ) :
    ((‖∑ j ∈ s, c j * (x : ℂ) ^ ((σ : ℂ) + γ j * I)‖ ^ 2 : ℝ) : ℂ) =
      ((x ^ (2 * σ) : ℝ) : ℂ) *
        ∑ j ∈ s, ∑ k ∈ s, c j * conj (c k) * (x : ℂ) ^ (((γ j - γ k : ℝ) : ℂ) * I) := by
  rw [← normSq_eq_norm_sq, ← mul_conj, map_sum, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul]
  have := cpow_mul_conj_cpow hx σ (γ j) (γ k)
  linear_combination c j * conj (c k) * this

theorem continuousOn_sum_cpow {ι : Type*} (s : Finset ι) (σ : ℝ) (c : ι → ℂ) (γ : ι → ℝ) :
    ContinuousOn (fun x : ℝ => ∑ j ∈ s, c j * (x : ℂ) ^ ((σ : ℂ) + γ j * I)) (Set.Ioi 0) :=
  continuousOn_finsetSum s fun _ _ x hx =>
    (continuousAt_const.mul (continuousAt_ofReal_cpow_const x _
      (Or.inr (Set.mem_Ioi.mp hx).ne'))).continuousWithinAt

theorem intervalIntegrable_normSq_sum {ι : Type*} (s : Finset ι) (σ : ℝ) (c : ι → ℂ)
    (γ : ι → ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable (fun x : ℝ => ‖∑ j ∈ s, c j * (x : ℂ) ^ ((σ : ℂ) + γ j * I)‖ ^ 2)
      volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ((continuousOn_sum_cpow s σ c γ).mono ?_).norm.pow 2
  intro x hx
  rw [Set.uIcc_of_le hpq] at hx
  exact Set.mem_Ioi.mpr (hp.trans_le hx.1)

theorem integral_normSq_sum_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {σ : ℝ} (hσ : 0 ≤ σ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) :
    ∫ x in A..B, ‖∑ j ∈ s, c j * (x : ℂ) ^ ((σ : ℂ) + γ j * I)‖ ^ 2 ≤
      8 * B ^ (2 * σ) * B * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ / (1 + (γ j - γ k) ^ 2) := by
  have hB : 0 < B := hA.trans_le hAB
  set S₀ : ℝ → ℝ := fun x => ‖∑ j ∈ s, c j * (x : ℂ) ^ (((0 : ℝ) : ℂ) + γ j * I)‖ ^ 2 with hS₀
  set G : ℝ → ℝ := fun x => B ^ (2 * σ) * trap A B x * S₀ x with hG
  have hGnn : ∀ x, 0 ≤ G x := fun x => by
    have := trap_nonneg A B x
    have : 0 ≤ S₀ x := by positivity
    have : 0 ≤ B ^ (2 * σ) := Real.rpow_nonneg hB.le _
    positivity
  have hpt : ∀ x : ℝ, 0 < x →
      ‖∑ j ∈ s, c j * (x : ℂ) ^ ((σ : ℂ) + γ j * I)‖ ^ 2 = x ^ (2 * σ) * S₀ x := by
    intro x hx
    apply ofReal_injective
    rw [normSq_sum_cpow s hx σ c γ, hS₀]
    simp only
    rw [ofReal_mul, normSq_sum_cpow s hx 0 c γ]
    simp
  have hGi : ∀ p q : ℝ, 0 < p → p ≤ q → IntervalIntegrable G volume p q := by
    intro p q hp hpq
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.mul (continuous_trap A B).continuousOn).mul ?_
    refine ((continuousOn_sum_cpow s 0 c γ).mono ?_).norm.pow 2
    intro x hx
    rw [Set.uIcc_of_le hpq] at hx
    exact Set.mem_Ioi.mpr (hp.trans_le hx.1)
  have step1 : ∫ x in A..B, ‖∑ j ∈ s, c j * (x : ℂ) ^ ((σ : ℂ) + γ j * I)‖ ^ 2 ≤
      ∫ x in A..B, G x := by
    refine intervalIntegral.integral_mono_on hAB (intervalIntegrable_normSq_sum s σ c γ hA hAB)
      (hGi A B hA hAB) fun x hx => ?_
    have hx0 : 0 < x := hA.trans_le hx.1
    rw [hpt x hx0, hG]
    simp only
    rw [trap_eq_one hA hAB hx.1 hx.2, mul_one]
    have : 0 ≤ S₀ x := by positivity
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0.le hx.2 (by linarith)) this
  have step2 : ∫ x in A..B, G x ≤ ∫ x in A / 2..2 * B, G x :=
    intervalIntegral.integral_mono_interval (by linarith) hAB (by linarith)
      (Filter.Eventually.of_forall hGnn) (hGi _ _ (by positivity) (by linarith))
  have hGc : ∀ x : ℝ, 0 < x → (G x : ℂ) = ∑ j ∈ s, ∑ k ∈ s,
      (c j * conj (c k) * ((B ^ (2 * σ) : ℝ) : ℂ)) *
        ((trap A B x : ℂ) * (x : ℂ) ^ (((γ j - γ k : ℝ) : ℂ) * I)) := by
    intro x hx
    rw [hG]
    simp only
    push_cast
    rw [hS₀]
    simp only
    rw [normSq_sum_cpow s hx 0 c γ]
    simp only [mul_zero, Real.rpow_zero, ofReal_one, one_mul, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have step3 : ((∫ x in A / 2..2 * B, G x : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s,
      (c j * conj (c k) * ((B ^ (2 * σ) : ℝ) : ℂ)) *
        ∫ x in A / 2..2 * B, (trap A B x : ℂ) * (x : ℂ) ^ (((γ j - γ k : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr (g := fun x => ∑ j ∈ s, ∑ k ∈ s,
      (c j * conj (c k) * ((B ^ (2 * σ) : ℝ) : ℂ)) *
        ((trap A B x : ℂ) * (x : ℂ) ^ (((γ j - γ k : ℝ) : ℂ) * I))) fun x hx => by
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hGc x (by linarith [hx.1])]
    rw [intervalIntegral.integral_finsetSum fun j _ => ?_]
    · refine sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum fun k _ =>
        (intervalIntegrable_trap_cpow (by positivity) (by linarith) _).const_mul _]
      refine sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · have := IntervalIntegrable.sum (μ := volume) (a := A / 2) (b := 2 * B) s
        (f := fun k x => (c j * conj (c k) * ((B ^ (2 * σ) : ℝ) : ℂ)) *
          ((trap A B x : ℂ) * (x : ℂ) ^ (((γ j - γ k : ℝ) : ℂ) * I)))
        fun k _ => (intervalIntegrable_trap_cpow (by positivity) (by linarith) _).const_mul _
      convert this using 1
      ext x
      simp [Finset.sum_apply]
  have step4 : ‖∑ j ∈ s, ∑ k ∈ s,
      (c j * conj (c k) * ((B ^ (2 * σ) : ℝ) : ℂ)) *
        ∫ x in A / 2..2 * B, (trap A B x : ℂ) * (x : ℂ) ^ (((γ j - γ k : ℝ) : ℂ) * I)‖ ≤
      8 * B ^ (2 * σ) * B * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ / (1 + (γ j - γ k) ^ 2) := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    have hk := norm_integral_trap_cpow_le hA hAB (γ j - γ k)
    have hBσ : 0 ≤ B ^ (2 * σ) := Real.rpow_nonneg hB.le _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hBσ]
    calc ‖c j‖ * ‖c k‖ * B ^ (2 * σ) *
          ‖∫ x in A / 2..2 * B, (trap A B x : ℂ) * (x : ℂ) ^ (((γ j - γ k : ℝ) : ℂ) * I)‖
        ≤ ‖c j‖ * ‖c k‖ * B ^ (2 * σ) * (8 * B / (1 + (γ j - γ k) ^ 2)) := by gcongr
      _ = 8 * B ^ (2 * σ) * B * (‖c j‖ * ‖c k‖ / (1 + (γ j - γ k) ^ 2)) := by ring
  have step5 : ∫ x in A / 2..2 * B, G x ≤ ‖((∫ x in A / 2..2 * B, G x : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  rw [step3] at step5
  linarith

end Selberg.ShortPrimes
