module

public import SelbergOrthogonality.ShortPrimes.MV.Eigen
public import SelbergOrthogonality.ShortPrimes.MV.Duality

@[expose] public section

noncomputable section

open Finset Complex
open scoped ComplexConjugate

namespace Selberg.ShortPrimes

theorem mvDiag_thirteen : MVDiag 13 :=
  MV.mvDiag_of_eigenBound fun _ι _ _ _freq _δ h u hu μ heig => MV.eigen_bound h u hu μ heig

theorem natCast_cpow_neg_mul_I {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * I) = exp (((-(t * Real.log n)) : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← ofReal_natCast,
    ← ofReal_log (Nat.cast_nonneg n)]
  congr 1
  push_cast
  ring

theorem log_gap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    1 / (2 * (m : ℝ)) ≤ |Real.log m - Real.log n| := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : 1 / (2 * (m : ℝ)) ≤ Real.log ((m + 1) / m) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((m : ℝ) + 1) / m) (by positivity)
    have h2 : 1 / (2 * (m : ℝ)) ≤ 1 - (((m : ℝ) + 1) / m)⁻¹ := by
      rw [inv_div, one_sub_div (by positivity)]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  rcases lt_or_gt_of_ne hmn with h | h
  · have hle : ((m : ℝ) + 1) / m ≤ n / m := by
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      gcongr
    rw [abs_sub_comm, ← Real.log_div hn0.ne' hm0.ne', abs_of_nonneg (Real.log_nonneg ?_)]
    · exact key.trans (Real.log_le_log (by positivity) hle)
    · rw [le_div_iff₀ hm0, one_mul]
      exact_mod_cast h.le
  · have hle : ((m : ℝ) + 1) / m ≤ m / n := by
      have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [div_le_div_iff₀ hm0 hn0]
      nlinarith
    rw [← Real.log_div hm0.ne' hn0.ne', abs_of_nonneg (Real.log_nonneg ?_)]
    · exact key.trans (Real.log_le_log (by positivity) hle)
    · rw [le_div_iff₀ hn0, one_mul]
      exact_mod_cast h.le

theorem norm_offDiagonal_le (N : ℕ) (c : ℕ → ℂ) (T : ℝ) :
    ‖∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if m = n then (0 : ℂ) else
        c m * conj (c n) * exp (((T * (Real.log n - Real.log m)) : ℝ) * I) /
          (((Real.log n - Real.log m) : ℝ) * I)‖ ≤
      26 * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * n := by
  set s := Icc 1 N
  let x : s → ℂ := fun m => c m * exp (((-(T * Real.log m)) : ℝ) * I)
  let freq : s → ℝ := fun m => Real.log m
  let δ : s → ℝ := fun m => 1 / (2 * (m : ℝ))
  have hpos : ∀ m : s, 1 ≤ (m : ℕ) := fun m => (mem_Icc.mp m.2).1
  have hinj : Function.Injective freq := by
    intro a b hab
    apply Subtype.ext
    have ha : (0 : ℝ) < (a : ℕ) := by exact_mod_cast hpos a
    have hb : (0 : ℝ) < (b : ℕ) := by exact_mod_cast hpos b
    exact_mod_cast Real.log_injOn_pos ha hb hab
  have hδ : ∀ r, 0 < δ r := fun r => by
    have : (0 : ℝ) < (r : ℕ) := by exact_mod_cast hpos r
    positivity
  have hadm : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s| := fun r s hrs =>
    log_gap (hpos r) (hpos s) fun h => hrs (Subtype.ext h)
  have hmv := mvDiag_thirteen s freq δ x hinj hδ hadm
  have hnx : ∀ r, ‖x r‖ = ‖c r‖ := fun r => by
    simp only [x, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hrhs : ∑ r, ‖x r‖ ^ 2 / δ r = 2 * ∑ n ∈ s, ‖c n‖ ^ 2 * n := by
    rw [mul_sum, ← sum_coe_sort s]
    refine sum_congr rfl fun r _ => ?_
    rw [hnx]
    have : (0 : ℝ) < (r : ℕ) := by exact_mod_cast hpos r
    simp only [δ]
    field_simp
  have hterm : ∀ m n : s, (if (m : ℕ) = n then (0 : ℂ) else
        c m * conj (c n) * exp (((T * (Real.log n - Real.log m)) : ℝ) * I) /
          (((Real.log n - Real.log m) : ℝ) * I)) =
      I * (if m = n then (0 : ℂ) else x m * conj (x n) / ((freq m - freq n : ℝ) : ℂ)) := by
    intro m n
    by_cases h : m = n
    · simp [h]
    · have h' : (m : ℕ) ≠ n := fun e => h (Subtype.ext e)
      rw [ite_eq_right h', ite_eq_right h]
      have hne : ((Real.log n - Real.log m : ℝ) : ℂ) ≠ 0 := by
        have := hinj.ne h
        simp only [freq] at this
        exact_mod_cast sub_ne_zero.mpr (Ne.symm this)
      have hne' : ((freq m - freq n : ℝ) : ℂ) ≠ 0 := by
        have := hinj.ne h
        exact_mod_cast sub_ne_zero.mpr this
      simp only [x, freq, map_mul, ← exp_conj, conj_ofReal, conj_I]
      have he : exp (((-(T * Real.log m)) : ℝ) * I) * exp (((-(T * Real.log n)) : ℝ) * -I) =
          exp (((T * (Real.log n - Real.log m)) : ℝ) * I) := by
        rw [← exp_add]
        congr 1
        push_cast
        ring
      rw [show c m * exp (((-(T * Real.log m)) : ℝ) * I) * (conj (c n) *
          exp (((-(T * Real.log n)) : ℝ) * -I)) = c m * conj (c n) *
          (exp (((-(T * Real.log m)) : ℝ) * I) * exp (((-(T * Real.log n)) : ℝ) * -I)) by ring,
        he]
      have hL : ((Real.log (m : ℕ) - Real.log (n : ℕ) : ℝ) : ℂ) =
          -((Real.log (n : ℕ) - Real.log (m : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hL]
      have hI : I ≠ 0 := I_ne_zero
      field_simp
      ring_nf
      rw [I_sq]
      ring
  have hsum : (∑ m ∈ s, ∑ n ∈ s, if m = n then (0 : ℂ) else
        c m * conj (c n) * exp (((T * (Real.log n - Real.log m)) : ℝ) * I) /
          (((Real.log n - Real.log m) : ℝ) * I)) =
      I * ∑ m : s, ∑ n : s, if m = n then (0 : ℂ) else
        x m * conj (x n) / ((freq m - freq n : ℝ) : ℂ) := by
    rw [mul_sum, ← sum_coe_sort s]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, ← sum_coe_sort s]
    exact sum_congr rfl fun n _ => hterm m n
  rw [hsum, norm_mul, norm_I, one_mul]
  refine hmv.trans (le_of_eq ?_)
  rw [hrhs]
  ring

theorem normSq_dirichlet (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ((‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        c m * conj (c n) * exp (((t * (Real.log n - Real.log m)) : ℝ) * I) := by
  have hS : ∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I) =
      ∑ n ∈ Icc 1 N, c n * exp (((-(t * Real.log n)) : ℝ) * I) := by
    refine sum_congr rfl fun n hn => ?_
    rw [natCast_cpow_neg_mul_I (by have := (mem_Icc.mp hn).1; omega)]
  rw [hS, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, ← exp_conj]
  simp only [conj_ofReal, map_mul, conj_I]
  rw [show c m * exp (((-(t * Real.log m)) : ℝ) * I) * (conj (c n) *
      exp (((-(t * Real.log n)) : ℝ) * -I)) = c m * conj (c n) *
      (exp (((-(t * Real.log m)) : ℝ) * I) * exp (((-(t * Real.log n)) : ℝ) * -I)) by ring,
    ← exp_add]
  congr 2
  push_cast
  ring

theorem integral_phase (u t₀ U : ℝ) :
    (∫ t in t₀..t₀ + U, exp (((t * u) : ℝ) * I)) =
      if u = 0 then (U : ℂ) else
        (exp ((((t₀ + U) * u) : ℝ) * I) - exp (((t₀ * u) : ℝ) * I)) / ((u : ℂ) * I) := by
  split_ifs with hu
  · subst hu
    simp
  · have hc : (u : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero
    have h := integral_exp_mul_complex (a := t₀) (b := t₀ + U) hc
    have h2 : ∀ t : ℝ, exp (((t * u) : ℝ) * I) = exp ((u : ℂ) * I * t) := fun t => by
      push_cast
      ring_nf
    simp_rw [h2]
    rw [h]

theorem mean_value_theorem :
    ∃ C : ℝ, ∀ (N : ℕ) (c : ℕ → ℂ) (t₀ U : ℝ),
      |(∫ t in t₀..t₀ + U, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) -
          ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * U| ≤ C * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * n := by
  refine ⟨52, fun N c t₀ U => ?_⟩
  let G : ℝ → ℕ → ℕ → ℂ := fun T m n => if m = n then (0 : ℂ) else
    c m * conj (c n) * exp (((T * (Real.log n - Real.log m)) : ℝ) * I) /
      (((Real.log n - Real.log m) : ℝ) * I)
  let F : ℝ → ℂ := fun T => ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, G T m n
  have hpos : ∀ n ∈ Icc 1 N, (0 : ℝ) < n := fun n hn => by
    have := (mem_Icc.mp hn).1
    exact_mod_cast this
  have hcont : ∀ m n : ℕ, Continuous fun t : ℝ =>
      c m * conj (c n) * exp (((t * (Real.log n - Real.log m)) : ℝ) * I) := by
    intro m n
    fun_prop
  have hrow : ∀ m ∈ Icc 1 N, (∫ t in t₀..t₀ + U, ∑ n ∈ Icc 1 N,
      c m * conj (c n) * exp (((t * (Real.log n - Real.log m)) : ℝ) * I)) =
      ((‖c m‖ ^ 2 * U : ℝ) : ℂ) + (∑ n ∈ Icc 1 N, G (t₀ + U) m n - ∑ n ∈ Icc 1 N, G t₀ m n) := by
    intro m hm
    rw [intervalIntegral.integral_finsetSum fun n _ => (hcont m n).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, integral_phase]
    rw [← sum_sub_distrib, ← add_sum_erase (Icc 1 N) _ hm, ← add_sum_erase (Icc 1 N) _ hm]
    have hrest : ∀ n ∈ (Icc 1 N).erase m, c m * conj (c n) *
        (if Real.log n - Real.log m = 0 then (U : ℂ) else
          (exp ((((t₀ + U) * (Real.log n - Real.log m)) : ℝ) * I) -
            exp (((t₀ * (Real.log n - Real.log m)) : ℝ) * I)) /
              (((Real.log n - Real.log m : ℝ) : ℂ) * I)) = G (t₀ + U) m n - G t₀ m n := by
      intro n hn
      have hmn : m ≠ n := (Ne.symm (mem_erase.mp hn).1)
      have hl : Real.log n - Real.log m ≠ 0 := by
        rw [sub_ne_zero]
        intro e
        exact hmn (by exact_mod_cast (Real.log_injOn_pos (hpos m hm)
          (hpos n (mem_erase.mp hn).2) e.symm))
      simp only [G]
      rw [ite_eq_right hl, ite_eq_right hmn, ite_eq_right hmn]
      ring
    rw [sum_congr rfl hrest]
    have h1 : ∀ T, G T m m = 0 := fun T => by simp [G]
    rw [h1, h1]
    simp only [sub_self, ite_true, zero_add]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hint : ((∫ t in t₀..t₀ + U,
      ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * U : ℝ) : ℂ) + (F (t₀ + U) - F t₀) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [normSq_dirichlet]
    rw [intervalIntegral.integral_finsetSum fun m _ =>
      (continuous_finsetSum _ fun n _ => hcont m n).intervalIntegrable _ _,
      sum_congr rfl hrow]
    simp only [F, sum_add_distrib, sum_sub_distrib]
    push_cast
    ring
  have hr : (((∫ t in t₀..t₀ + U,
      ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) - ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * U : ℝ) : ℂ) =
      F (t₀ + U) - F t₀ := by
    push_cast
    rw [hint]
    push_cast
    ring
  have hb1 := norm_offDiagonal_le N c (t₀ + U)
  have hb2 := norm_offDiagonal_le N c t₀
  calc |(∫ t in t₀..t₀ + U, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) -
          ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * U|
      = ‖F (t₀ + U) - F t₀‖ := by rw [← hr, norm_real, Real.norm_eq_abs]
    _ ≤ ‖F (t₀ + U)‖ + ‖F t₀‖ := norm_sub_le _ _
    _ ≤ 52 * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * n := by
      simp only [F, G]
      linarith

end Selberg.ShortPrimes
