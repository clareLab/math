module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace B0206.Optimal

open Real Finset intervalIntegral

noncomputable def hilbertKernel (m : ℤ) : ℝ :=
  if m = 0 then 0 else (m : ℝ)⁻¹

theorem sin_int_mul_two_pi (m : ℤ) : sin (m * (2 * π)) = 0 := by
  have h := sin_int_mul_pi (2 * m)
  push_cast at h
  rw [show (m : ℝ) * (2 * π) = 2 * m * π by ring]
  exact h

theorem integral_sub_mul_sin (m : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, (π - t) * sin (m * t) = 2 * π * hilbertKernel m := by
  by_cases hm : m = 0
  · simp [hm, hilbertKernel]
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  simp only [hilbertKernel, hm, ↓reduceIte]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt
      (fun t => -((π - t) * cos (m * t)) / m - sin (m * t) / m ^ 2)
      ((π - t) * sin (m * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t) m t := by
      simpa using (hasDerivAt_id' t).const_mul (m : ℝ)
    have h2 := ((hasDerivAt_const t π).sub (hasDerivAt_id' t)).mul h1.cos
    have h3 := h1.sin
    simp only [Pi.sub_apply] at h2
    convert (h2.neg.div_const (m : ℝ)).sub (h3.div_const ((m : ℝ) ^ 2)) using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [mul_comm (m : ℝ) (2 * π), ← mul_comm (m : ℝ), cos_int_mul_two_pi, sin_int_mul_two_pi]
  simp only [mul_zero, cos_zero, sin_zero]
  field_simp
  ring

theorem integral_cos_int (m : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, cos (m * t) = if m = 0 then 2 * π else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  simp only [hm, ↓reduceIte]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt
      (fun t => sin (m * t) / m) (cos (m * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t) m t := by
      simpa using (hasDerivAt_id' t).const_mul (m : ℝ)
    convert h1.sin.div_const (m : ℝ) using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [sin_int_mul_two_pi]
  simp


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def trigSum (f : ℝ → ℝ) {n : ℕ} (a : Fin n → E) (t : ℝ) : E :=
  ∑ k : Fin n, f ((k : ℕ) * t) • a k

noncomputable def sineForm {n : ℕ} (a b : Fin n → E) (t : ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n, sin (((k : ℕ) - (l : ℕ) : ℝ) * t) * inner ℝ (a k) (b l)

noncomputable def hilbertForm {n : ℕ} (a b : Fin n → E) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n, hilbertKernel ((k : ℕ) - (l : ℕ) : ℤ) * inner ℝ (a k) (b l)

theorem inner_trigSum {n : ℕ} (f g : ℝ → ℝ) (a b : Fin n → E) (t : ℝ) :
    inner ℝ (trigSum f a t) (trigSum g b t) =
      ∑ k : Fin n, ∑ l : Fin n, f ((k : ℕ) * t) * g ((l : ℕ) * t) * inner ℝ (a k) (b l) := by
  rw [trigSum, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trigSum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem sineForm_eq {n : ℕ} (a b : Fin n → E) (t : ℝ) :
    sineForm a b t = inner ℝ (trigSum sin a t) (trigSum cos b t) -
      inner ℝ (trigSum cos a t) (trigSum sin b t) := by
  rw [inner_trigSum, inner_trigSum, sineForm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sub_mul, sin_sub]
  ring

theorem sum_cos_sub_inner {n : ℕ} (a : Fin n → E) (t : ℝ) :
    ∑ k : Fin n, ∑ l : Fin n, cos (((k : ℕ) - (l : ℕ) : ℝ) * t) * inner ℝ (a k) (a l) =
      ‖trigSum sin a t‖ ^ 2 + ‖trigSum cos a t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_trigSum, inner_trigSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sub_mul, cos_sub]
  ring

theorem continuous_trigSum_sin {n : ℕ} (a : Fin n → E) : Continuous (trigSum sin a) := by
  unfold trigSum
  fun_prop

theorem continuous_trigSum_cos {n : ℕ} (a : Fin n → E) : Continuous (trigSum cos a) := by
  unfold trigSum
  fun_prop

theorem integral_trigSum_norm_sq {n : ℕ} (a : Fin n → E) :
    ∫ t in (0 : ℝ)..2 * π, (‖trigSum sin a t‖ ^ 2 + ‖trigSum cos a t‖ ^ 2) =
      2 * π * ∑ k : Fin n, ‖a k‖ ^ 2 := by
  simp_rw [← sum_cos_sub_inner]
  rw [integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum fun l _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  rw [Finset.sum_eq_single k]
  · rw [integral_mul_const, real_inner_self_eq_norm_sq]
    simp
  · intro l _ hlk
    rw [integral_mul_const]
    have h := integral_cos_int ((k : ℕ) - (l : ℕ) : ℤ)
    have hne : ((k : ℕ) - (l : ℕ) : ℤ) ≠ 0 := by
      intro h0
      exact hlk (Fin.ext (by omega))
    simp only [hne, ↓reduceIte] at h
    push_cast at h
    rw [h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem inner_sub_inner_le (u v w x : E) :
    |inner ℝ u v - inner ℝ w x| ≤ (‖u‖ ^ 2 + ‖w‖ ^ 2 + (‖v‖ ^ 2 + ‖x‖ ^ 2)) / 2 := by
  have h1 := abs_real_inner_le_norm u v
  have h2 := abs_real_inner_le_norm w x
  rw [abs_le]
  constructor <;>
  nlinarith [abs_le.1 h1, abs_le.1 h2, sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖w‖ - ‖x‖)]

theorem integral_sineForm {n : ℕ} (a b : Fin n → E) :
    ∫ t in (0 : ℝ)..2 * π, (π - t) * sineForm a b t = 2 * π * hilbertForm a b := by
  have hπ := pi_pos
  simp_rw [sineForm, hilbertForm, Finset.mul_sum]
  rw [integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum fun l _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  have h := integral_sub_mul_sin ((k : ℕ) - (l : ℕ) : ℤ)
  push_cast at h
  rw [h]

theorem hilbertForm_le {n : ℕ} (a b : Fin n → E) :
    hilbertForm a b ≤ π / 2 * (∑ k : Fin n, ‖a k‖ ^ 2 + ∑ l : Fin n, ‖b l‖ ^ 2) := by
  have hπ := pi_pos
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), (π - t) * sineForm a b t ≤
      π / 2 * ((‖trigSum sin a t‖ ^ 2 + ‖trigSum cos a t‖ ^ 2) +
        (‖trigSum sin b t‖ ^ 2 + ‖trigSum cos b t‖ ^ 2)) := by
    intro t ht
    rw [sineForm_eq]
    have h := inner_sub_inner_le (trigSum sin a t) (trigSum cos b t) (trigSum cos a t)
      (trigSum sin b t)
    have hpt : |π - t| ≤ π := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    calc _ ≤ |(π - t) * (inner ℝ (trigSum sin a t) (trigSum cos b t) -
          inner ℝ (trigSum cos a t) (trigSum sin b t))| := le_abs_self _
      _ = |π - t| * |inner ℝ (trigSum sin a t) (trigSum cos b t) -
          inner ℝ (trigSum cos a t) (trigSum sin b t)| := abs_mul _ _
      _ ≤ π * ((‖trigSum sin a t‖ ^ 2 + ‖trigSum cos a t‖ ^ 2 +
          (‖trigSum cos b t‖ ^ 2 + ‖trigSum sin b t‖ ^ 2)) / 2) :=
          mul_le_mul hpt h (abs_nonneg _) hπ.le
      _ = _ := by ring
  have hsa := continuous_trigSum_sin a
  have hca := continuous_trigSum_cos a
  have hsb := continuous_trigSum_sin b
  have hcb := continuous_trigSum_cos b
  have hsf : Continuous (sineForm a b) := by
    unfold sineForm
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by positivity : (0 : ℝ) ≤ 2 * π)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hbound
  rw [integral_sineForm, integral_const_mul,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_trigSum_norm_sq, integral_trigSum_norm_sq] at hmono
  have h2π : (0 : ℝ) < 2 * π := by positivity
  nlinarith

theorem hilbertForm_smul {n : ℕ} (a b : Fin n → E) (c d : ℝ) :
    hilbertForm (fun k => c • a k) (fun l => d • b l) = c * d * hilbertForm a b := by
  simp only [hilbertForm, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem abs_hilbertForm_le {n : ℕ} (a b : Fin n → E) :
    |hilbertForm a b| ≤ π * Real.sqrt (∑ k : Fin n, ‖a k‖ ^ 2) *
      Real.sqrt (∑ l : Fin n, ‖b l‖ ^ 2) := by
  set A := Real.sqrt (∑ k : Fin n, ‖a k‖ ^ 2)
  set B := Real.sqrt (∑ l : Fin n, ‖b l‖ ^ 2)
  have hA2 : A ^ 2 = ∑ k : Fin n, ‖a k‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = ∑ l : Fin n, ‖b l‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hscale : ∀ s : ℝ, 0 < s → ∀ c : ℝ, |c| = 1 →
      c * hilbertForm a b ≤ π / 2 * (s ^ 2 * A ^ 2 + B ^ 2 / s ^ 2) := by
    intro s hs c hc
    have h := hilbertForm_le (fun k => (c * s) • a k) (fun l => s⁻¹ • b l)
    rw [hilbertForm_smul] at h
    have hn1 : ∀ k, ‖(c * s) • a k‖ ^ 2 = s ^ 2 * ‖a k‖ ^ 2 := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hc, abs_of_pos hs]
      ring
    have hn2 : ∀ l, ‖s⁻¹ • b l‖ ^ 2 = ‖b l‖ ^ 2 / s ^ 2 := by
      intro l
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
      field_simp
    simp only [hn1, hn2] at h
    rw [← Finset.mul_sum, ← Finset.sum_div, ← hA2, ← hB2] at h
    have hs0 : s ≠ 0 := hs.ne'
    calc c * hilbertForm a b = c * s * s⁻¹ * hilbertForm a b := by field_simp
      _ ≤ _ := h
  by_cases hA : A = 0
  · have hz : ∀ k, a k = 0 := by
      intro k
      have h0 : ∑ k : Fin n, ‖a k‖ ^ 2 = 0 := by rw [← hA2, hA]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 h0 k
        (Finset.mem_univ k)
      simpa using this
    simp [hilbertForm, hz, hA]
  by_cases hB : B = 0
  · have hz : ∀ l, b l = 0 := by
      intro l
      have h0 : ∑ l : Fin n, ‖b l‖ ^ 2 = 0 := by rw [← hB2, hB]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by positivity)).1 h0 l
        (Finset.mem_univ l)
      simpa using this
    simp [hilbertForm, hz, hB]
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  set s := Real.sqrt (B / A)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hBpos hApos)
  have hs2 : s ^ 2 = B / A := Real.sq_sqrt (div_pos hBpos hApos).le
  have key : π / 2 * (s ^ 2 * A ^ 2 + B ^ 2 / s ^ 2) = π * A * B := by
    rw [hs2]
    field_simp
    ring
  rw [abs_le]
  constructor
  · have h := hscale s hs (-1) (by simp)
    rw [key] at h
    linarith
  · have h := hscale s hs 1 (by simp)
    rw [key] at h
    linarith

end B0206.Optimal
