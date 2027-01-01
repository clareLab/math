module

public import B0198.Sums.Differencing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

variable {A B C E : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma fourth_power (F : A → B → ℂ) :
    ‖𝔼 a, 𝔼 b, F a b‖ ^ 4 ≤ 𝔼 r, 𝔼 s, 𝔼 a, 𝔼 b, (box F a r b s).re := by
  have h := copy_bound F (fun _ => 1) (by simp)
  simp only [one_mul] at h
  have u := h.trans (expect_le_expect fun a _ => expect_le_expect fun r _ =>
    Complex.re_le_norm _)
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  have v := power_two_averages (fun a r => ‖𝔼 b, F a b * conj (F r b)‖) 1
  simp only [pow_one, average_square] at v
  refine (pow_le_pow_left₀ (sq_nonneg _) u _).trans (v.trans (le_of_eq ?_))
  rw [average_swap]
  apply expect_congr rfl
  intro r _
  unfold box
  simp_rw [average_swap (fun b s => (_ * conj (F _ s * conj (F r s)) : ℂ).re)]
  rw [average_swap]

lemma fourth_sum {I : Type} [Fintype I] [Nonempty I] (f : I → ℂ) :
    ‖∑ i, f i‖ ^ 4 ≤ (Fintype.card I : ℝ) ^ 3 * ∑ i, ‖f i‖ ^ 4 := by
  have h := power_average (fun i => ‖f i‖) 2
  rw [← Fintype.card_mul_expect, norm_mul, Complex.norm_natCast, mul_pow]
  refine (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℝ)) 4).trans h)
      (by positivity : 0 ≤ (Fintype.card I : ℝ) ^ 4)).trans ?_
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, mul_assoc]
  rw [Fintype.card_mul_expect]
  exact le_rfl

open Classical in
@[expose] noncomputable def colourBox (F : A → B → ℂ) (c : A → C) (d : B → E) (r : A) (s : B)
    (a : A) (b : B) : ℂ :=
  if c a = c r ∧ d b = d s then box F a r b s else 0

lemma colour_bound [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (F : A → B → ℂ) (c : A → C) (d : B → E) :
    ‖𝔼 a, 𝔼 b, F a b‖ ^ 4 ≤ (Fintype.card (C × E) : ℝ) ^ 3 *
      𝔼 r, 𝔼 s, 𝔼 a, 𝔼 b, (colourBox F c d r s a b).re := by
  classical
  let G := fun (i : C × E) a b => if (c a, d b) = i then F a b else 0
  have h : (𝔼 a, 𝔼 b, F a b) = ∑ i, 𝔼 a, 𝔼 b, G i a b := by
    simp_rw [← expect_sum_comm]
    simp [G]
  rw [h]
  refine (fourth_sum _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum (s := univ) (fun i _ => fourth_power (G i))).trans (le_of_eq ?_)
  simp_rw [← expect_sum_comm]
  apply expect_congr rfl
  intro r _
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro a _
  apply expect_congr rfl
  intro b _
  rw [sum_eq_single (c a, d b)]
  · by_cases hc : c a = c r <;> by_cases hd : d b = d s <;>
      simp [box, colourBox, G, hc, hd, Ne.symm, eq_comm]
  · intro j _ hj
    simp [box, G, Ne.symm hj]
  · simp

end B0198.Sums
