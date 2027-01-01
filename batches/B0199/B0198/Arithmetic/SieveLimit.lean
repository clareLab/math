module

public import B0198.Arithmetic.RaySieve

@[expose] public section

namespace B0198.Arithmetic

open Finset Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {m : IntegralIdeal K}

noncomputable def sieveProduct (s : Finset (PrimeIdeal K)) : ℝ :=
  ∏ p ∈ s, (1 - (primeNorm p ^ 2)⁻¹)

theorem rayCount_sieve_limit {c : ℝ} (hc : 0 < c)
    (hl : ∀ I : IntegralIdeal K, IsCoprime I.val m.val →
      Tendsto (fun Y => rayCount m I (fun _ => True) Y / Y) atTop (𝓝 c))
    (s : Finset (PrimeIdeal K)) (hs : ∀ p ∈ s, IsCoprime p.asIdeal m.val) :
    ∀ J : IntegralIdeal K, IsCoprime J.val m.val →
      Tendsto (fun Y => rayCount m J (avoidsSquares s) Y / Y)
        atTop (𝓝 (c * sieveProduct s)) := by
  let := rayClass_finite_of_limit hc hl
  induction s using Finset.induction_on with
  | empty =>
    have he : avoidsSquares (K := K) ∅ = fun _ => True := by
      funext I
      simp [avoidsSquares]
    simpa only [sieveProduct, prod_empty, mul_one, he] using hl
  | @insert p s hp ih =>
    intro J hj
    obtain ⟨L, hL, he⟩ := rayCount_square hj hp (hs p (mem_insert_self _ _))
    specialize ih fun q hq => hs q (mem_insert_of_mem hq)
    have hq := pow_pos (primeNorm_pos p) 2
    have hy : Tendsto (fun Y : ℝ => Y / primeNorm p ^ 2) atTop atTop :=
      tendsto_id.atTop_div_const hq
    have h := (ih J hj).sub (((ih L hL).comp hy).div_const (primeNorm p ^ 2))
    have hc' : c * sieveProduct (insert p s) =
        c * sieveProduct s - c * sieveProduct s / primeNorm p ^ 2 := by
      rw [sieveProduct, prod_insert hp, sieveProduct, div_eq_mul_inv]
      ring
    rw [hc']
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with Y hY
    simp only [Function.comp_apply, he Y hY.le]
    rw [add_div, div_div_eq_mul_div, mul_div_right_comm,
      mul_div_cancel_right₀ _ hq.ne', add_sub_cancel_right]

theorem exp_bound_square (x : ℝ) (hx : 2 ≤ x) :
    Real.exp (-2 * (x ^ 2)⁻¹) ≤ 1 - (x ^ 2)⁻¹ := by
  let a := (x ^ 2)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 / 2 := by
    unfold a
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    (1 : ℝ) ≤ (1 - a) * (2 * a + 1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

theorem sieveProduct_lower (K : Type*) [Field K] [NumberField K] :
    ∃ b : ℝ, 0 < b ∧ ∀ s : Finset (PrimeIdeal K), b ≤ sieveProduct s := by
  let f (I : IntegralIdeal K) := (idealNorm I ^ 2)⁻¹
  refine ⟨Real.exp (-2 * ∑' I, f I), Real.exp_pos _, ?_⟩
  intro s
  have hu : ∑ p ∈ s, (primeNorm p ^ 2)⁻¹ ≤ ∑' I, f I := by
    have h := (summable_reciprocal_square K).sum_le_tsum (s.image integralPrime)
      (fun _ _ => by positivity)
    rw [sum_image integralPrime_injective.injOn] at h
    exact h
  calc
    _ ≤ Real.exp (-2 * ∑ p ∈ s, (primeNorm p ^ 2)⁻¹) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (by norm_num))
    _ ≤ _ := by
      rw [mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        fun p _ => exp_bound_square (primeNorm p) (primeNorm_two_le p)

end B0198.Arithmetic
