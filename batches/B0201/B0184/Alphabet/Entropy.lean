module

public import B0184.Alphabet.Upper

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {R : Type} [Fintype R]

def H (μ : R → ℝ) := ∑ i, negMulLog (μ i)

def loss (x y : ℝ) := negMulLog x + negMulLog y - negMulLog (x + y)

def jointLoss (x y z : ℝ) :=
  negMulLog x + negMulLog y + negMulLog z - negMulLog (x + y + z)

def overlap (a b : R → ℝ) := ∑ i, loss (a i) (b i)

def tripleOverlap (a b c : R → ℝ) := ∑ i, jointLoss (a i) (b i) (c i)

theorem H_law {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → R) :
    entropy μ f = H (law μ f) := by
  apply sum_subset (subset_univ _)
  intro x _ hx
  have : law μ f x = 0 := by
    apply sum_eq_zero
    intro i hi
    exact absurd (mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩) hx
  rw [this, negMulLog_zero]

theorem H_id (μ : R → ℝ) : H μ = entropy μ id := by
  rw [H_law, show law μ id = μ by ext; simp [law_def, sum_filter]]

theorem H_product {a b : R → ℝ} (ha : IsLaw a) (hb : IsLaw b)
    {d : ℝ} (hd : 0 ≤ d) :
    H (fun z : R × R => d * (a z.1 * b z.2)) =
      H (fun i => d * a i) + H (fun i => d * b i) - negMulLog d := by
  change H (fun z => d * prodWeight a b z) = _
  rw [H_id, H_id, H_id, entropy_smul (isLaw_prodWeight ha hb).1 hd,
    entropy_smul ha.1 hd, entropy_smul hb.1 hd, ha.2, hb.2, (isLaw_prodWeight ha hb).2]
  have e : entropy (prodWeight a b) id = entropy a id + entropy b id :=
    entropy_prodWeight_pair ha hb id id
  rw [e, negMulLog]
  ring

theorem loss_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ loss x y := by
  have h := Real.log_le_log hy (show y ≤ x + y by linarith)
  unfold loss negMulLog
  nlinarith [mul_le_mul_of_nonneg_left h hx.le, mul_le_mul_of_nonneg_left h hy.le]

theorem loss_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    loss x y ≤ x * (log (x + y) - log x + 1) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + y) / y by positivity)
  rw [Real.log_div (by positivity) hy.ne', div_sub_one hy.ne'] at h
  have e := (le_div_iff₀ hy).mp h
  unfold loss negMulLog
  linarith

theorem loss_zero (x : ℝ) : loss 0 x = 0 := by simp [loss]

theorem jointLoss_diag {x : ℝ} (hx : 0 < x) : jointLoss x x x ≤ 6 * x := by
  unfold jointLoss negMulLog
  rw [show x + x + x = 3 * x by ring, Real.log_mul (by norm_num) hx.ne']
  nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]

theorem jointLoss_comm (x y z : ℝ) : jointLoss x y z = jointLoss x z y := by
  unfold jointLoss
  rw [add_right_comm x y z]
  ring

theorem jointLoss_zero {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) :
    jointLoss 0 (x * t ^ 2) (x / t ^ 2) ≤ 5 * x / t := by
  have ht0 : 0 < t := by linarith
  have e : jointLoss 0 (x * t ^ 2) (x / t ^ 2) = loss (x / t ^ 2) (x * t ^ 2) := by
    simp [jointLoss, loss, add_comm]
  rw [e]
  refine (loss_le (by positivity) (by positivity)).trans ?_
  have h : x / t ^ 2 ≤ x * t ^ 2 := by
    rw [div_le_iff₀ (by positivity), mul_assoc]
    exact le_mul_of_one_le_right hx.le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ht) (one_le_pow₀ ht))
  have hl := Real.log_le_log (show 0 < x / t ^ 2 + x * t ^ 2 by positivity)
    (show x / t ^ 2 + x * t ^ 2 ≤ 2 * (x * t ^ 2) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hx.ne' (by positivity),
    Real.log_pow] at hl
  rw [Real.log_div hx.ne' (by positivity), Real.log_pow]
  push_cast at *
  have h' := Real.log_le_sub_one_of_pos ht0
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  calc
    _ ≤ x / t ^ 2 * (5 * t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

end Alphabet

end B0184
