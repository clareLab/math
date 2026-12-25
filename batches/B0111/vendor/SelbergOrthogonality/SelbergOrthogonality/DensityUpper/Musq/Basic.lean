module

public import SelbergDefinitions.DensityUpper.Musq.Basic
public import SelbergOrthogonality.DivisorBound
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
open Real Finset
namespace Selberg

theorem MeanSquare.of_le {f g : Coeff} (hf : MeanSquare f) (h : ∀ n, ‖g n‖ ≤ ‖f n‖) :
    MeanSquare g := fun η hη =>
  (hf η hη).of_nonneg_of_le (fun n => by positivity) fun n =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h n) 2) (by positivity)

theorem MeanSquare.one : MeanSquare 1 := fun η _ => by
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  rw [Finset.mem_singleton] at hn
  simp [ArithmeticFunction.one_apply_ne hn]

theorem meanSquare_lseries {f : Coeff} {δ : ℝ}
    (h : Summable (fun n : ℕ => ‖f n‖ ^ 2 / (n : ℝ) ^ (1 + δ))) :
    LSeriesSummable (fun n => ((‖f n‖ ^ 2 : ℝ) : ℂ)) ((1 + δ : ℝ) : ℂ) := by
  apply Summable.of_norm
  refine h.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · simp [hn]
  · rw [Complex.ofReal_re, Complex.norm_of_nonneg (by positivity)]

theorem MeanSquare.mul {f g : Coeff} (hf : MeanSquare f) (hg : MeanSquare g) :
    MeanSquare (f * g) := by
  intro η hη
  obtain ⟨C, hC, hd⟩ := divisor_bound (half_pos hη)
  have hs := (meanSquare_lseries (hf _ (half_pos hη))).convolution
    (meanSquare_lseries (hg _ (half_pos hη)))
  refine (hs.norm.mul_left C).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set S := ∑ x ∈ n.divisorsAntidiagonal, ‖f x.1‖ ^ 2 * ‖g x.2‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hconv : LSeries.convolution (fun n => ((‖f n‖ ^ 2 : ℝ) : ℂ))
      (fun n => ((‖g n‖ ^ 2 : ℝ) : ℂ)) n = (S : ℂ) := by
    simp [S, LSeries.convolution_def]
  rw [LSeries.norm_term_eq, ite_eq_right hn, hconv, Complex.norm_of_nonneg hS, Complex.ofReal_re]
  have h1 : ‖(f * g) n‖ ≤ ∑ x ∈ n.divisorsAntidiagonal, ‖f x.1‖ * ‖g x.2‖ := by
    rw [ArithmeticFunction.mul_apply]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => norm_mul _ _))
  have h2 := sq_sum_le_card_mul_sum_sq (s := n.divisorsAntidiagonal)
    (f := fun x => ‖f x.1‖ * ‖g x.2‖)
  have h3 : (#n.divisorsAntidiagonal : ℝ) ≤ C * (n : ℝ) ^ (η / 2) := by
    rw [← Nat.map_div_right_divisors, card_map]
    exact hd n
  have h4 : ‖(f * g) n‖ ^ 2 ≤ C * (n : ℝ) ^ (η / 2) * S := by
    calc ‖(f * g) n‖ ^ 2 ≤ (∑ x ∈ n.divisorsAntidiagonal, ‖f x.1‖ * ‖g x.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := by
          simp_rw [mul_pow]
          exact mul_le_mul_of_nonneg_right h3 hS
  rw [div_le_iff₀ (rpow_pos_of_pos hn' _)]
  calc ‖(f * g) n‖ ^ 2 ≤ C * (n : ℝ) ^ (η / 2) * S := h4
    _ = C * (S / (n : ℝ) ^ (1 + η / 2)) * (n : ℝ) ^ (1 + η) := by
        have hX : (0 : ℝ) < (n : ℝ) ^ (1 + η / 2) := rpow_pos_of_pos hn' _
        rw [show (1 : ℝ) + η = η / 2 + (1 + η / 2) by ring, rpow_add hn' (η / 2) (1 + η / 2)]
        generalize (n : ℝ) ^ (1 + η / 2) = X at hX ⊢
        generalize (n : ℝ) ^ (η / 2) = Y
        field_simp

theorem MeanSquare.pow {f : Coeff} (hf : MeanSquare f) : ∀ k : ℕ, MeanSquare (f ^ k)
  | 0 => by rw [pow_zero]; exact MeanSquare.one
  | k + 1 => by rw [pow_succ]; exact (hf.pow k).mul hf

theorem Ramanujan.meanSquare {a : Coeff} (ha : Ramanujan a) : MeanSquare a := by
  intro η hη
  obtain ⟨A, hA⟩ := ha (η / 4) (by positivity)
  have hs : Summable (fun n : ℕ => A ^ 2 * (n : ℝ) ^ (-(1 + η / 2))) :=
    (summable_nat_rpow.mpr (by linarith)).mul_left _
  refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero, norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [div_le_iff₀ (rpow_pos_of_pos hn' _)]
  calc ‖a n‖ ^ 2 ≤ (A * (n : ℝ) ^ (η / 4)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA n) 2
    _ = A ^ 2 * (n : ℝ) ^ (-(1 + η / 2)) * (n : ℝ) ^ (1 + η) := by
        rw [mul_pow, mul_assoc, ← rpow_add hn', ← rpow_natCast ((n : ℝ) ^ (η / 4)) 2,
          ← rpow_mul hn'.le]
        congr 2
        push_cast
        ring

end Selberg
