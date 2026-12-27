module

public import B0167.Subset.MatchingCost
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

theorem exp_neg_eq_pow (h : ℕ) : exp (-((h : ℝ))) = exp (-1) ^ h := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem geom_Ico_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ h ∈ Ico a b, r ^ h ≤ r ^ a / (1 - r) := by
  rcases le_or_gt a b with hab | hab
  · rw [geom_sum_Ico' (by linarith : r ≠ 1) hab]
    have h1 : 0 ≤ r ^ b := pow_nonneg hr0 b
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) (by linarith)

theorem sum_inv_sq_Ico_le (N : ℕ) : ∑ i ∈ Ico 9 N, 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 / 9 := by
  rcases le_or_gt 9 N with hN | hN
  · have hpt : ∀ i ∈ Ico 9 N, 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) :=
      fun i hi => by
        have hi9 : (9 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
        push_cast
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [sum_Ico_sub_succ (fun i : ℕ => 1 / (i : ℝ)) hN]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    push_cast
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    norm_num

theorem pow_four_mul_exp_le (i : ℕ) :
    ((i : ℝ) + 1) ^ 4 * exp (-((i : ℝ) + 3)) ≤ 97.5 / ((i : ℝ) + 1) ^ 2 := by
  have hx : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have h1 := Real.pow_div_factorial_le_exp ((i : ℝ) + 1) hx 6
  have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h6] at h1
  have he2 : exp (-2) < 0.1354 := by
    have := Real.exp_one_gt_d9
    have e : exp (-2) = (exp 1 ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      norm_num
    rw [e, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have e : exp (-((i : ℝ) + 3)) = exp (-2) * (exp ((i : ℝ) + 1))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    ring_nf
  rw [e, le_div_iff₀ (by positivity)]
  have hE : 0 < exp ((i : ℝ) + 1) := exp_pos _
  have h2 : ((i : ℝ) + 1) ^ 6 ≤ 720 * exp ((i : ℝ) + 1) := by
    rw [div_le_iff₀ (by norm_num)] at h1
    linarith
  have h3 : ((i : ℝ) + 1) ^ 4 * (exp (-2) * (exp ((i : ℝ) + 1))⁻¹) * ((i : ℝ) + 1) ^ 2 =
      exp (-2) * (((i : ℝ) + 1) ^ 6 * (exp ((i : ℝ) + 1))⁻¹) := by ring
  rw [h3]
  have h4 : ((i : ℝ) + 1) ^ 6 * (exp ((i : ℝ) + 1))⁻¹ ≤ 720 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hE]
    exact h2
  have h5 : 0 ≤ ((i : ℝ) + 1) ^ 6 * (exp ((i : ℝ) + 1))⁻¹ := by positivity
  nlinarith [exp_pos (-2 : ℝ)]

theorem exp_neg_one_lt : exp (-1) < 0.3679 := by
  have := Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
  norm_num at this ⊢
  linarith

theorem weight_tail_le {J : ℕ} {e : ℕ → ℝ} (_he0 : ∀ i, 0 ≤ e i)
    (hdecay : ∀ i, 9 ≤ i → e i ≤ exp (-((i : ℝ) + 3))) {i : ℕ} (hi : 9 ≤ i) :
    6 * e i + 2 * min 1 (∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h)) ≤
      63 * exp (-((i : ℝ) + 3)) := by
  set r := exp (-1) with hr
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 := exp_neg_one_lt
  have hpow : ∀ k : ℕ, exp (-((k : ℝ))) = r ^ k := exp_neg_eq_pow
  have hk : ∀ k : ℕ, exp (-((k : ℝ) + 3)) = r ^ (k + 3) := fun k => by
    rw [← hpow (k + 3)]
    push_cast
    ring_nf
  have hW : ∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h) ≤
      18 * r ^ 2 * (r ^ (i + 1) / (1 - r)) := by
    calc ∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h)
        ≤ ∑ h ∈ Ico (i + 1) (J + 1), 18 * r ^ 2 * r ^ h := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh' := Finset.mem_Ico.1 hh
          have h1 : e (h - 1) ≤ r ^ (h - 1 + 3) := (hdecay (h - 1) (by omega)).trans
            (le_of_eq (hk (h - 1)))
          have h2 : e h ≤ r ^ (h + 3) := (hdecay h (by omega)).trans (le_of_eq (hk h))
          have e1 : r ^ (h - 1 + 3) = r ^ 2 * r ^ h := by
            rw [← pow_add]
            congr 1
            omega
          have e2 : r ^ (h + 3) = r ^ 2 * r ^ h * r := by ring
          have h3 : r ^ 2 * r ^ h * r ≤ r ^ 2 * r ^ h :=
            mul_le_of_le_one_right (by positivity) (by linarith)
          rw [e1] at h1
          rw [e2] at h2
          nlinarith
      _ = 18 * r ^ 2 * ∑ h ∈ Ico (i + 1) (J + 1), r ^ h := by rw [Finset.mul_sum]
      _ ≤ 18 * r ^ 2 * (r ^ (i + 1) / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_Ico_le hr0 (by linarith) _ _) (by positivity)
  have hinv : 1 / (1 - r) ≤ 1.5823 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hei : e i ≤ r ^ (i + 3) := (hdecay i hi).trans (le_of_eq (hk i))
  have hmin : min 1 (∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h)) ≤
      18 * r ^ 2 * (r ^ (i + 1) / (1 - r)) := (min_le_right _ _).trans hW
  have e3 : 18 * r ^ 2 * (r ^ (i + 1) / (1 - r)) = 18 * r ^ (i + 3) * (1 / (1 - r)) := by
    rw [show i + 3 = 2 + (i + 1) by ring, pow_add]
    ring
  rw [e3] at hmin
  have hp : 0 ≤ r ^ (i + 3) := pow_nonneg hr0 _
  have h4 : 18 * r ^ (i + 3) * (1 / (1 - r)) ≤ 18 * r ^ (i + 3) * 1.5823 :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  rw [hk i]
  nlinarith

theorem weight_sum_le (J : ℕ) (e : ℕ → ℝ) (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1)
    (hdecay : ∀ i, 9 ≤ i → e i ≤ exp (-((i : ℝ) + 3))) :
    ∑ i ∈ range J, ((i : ℝ) + 1) ^ 4 * (6 * e i + 2 * min 1
      (∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h))) ≤ 130000 := by
  set w : ℕ → ℝ := fun i => 6 * e i + 2 * min 1
    (∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h)) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    have h1 : 0 ≤ ∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h) :=
      Finset.sum_nonneg fun h _ => by linarith [he0 (h - 1), he0 h]
    have h2 : 0 ≤ min 1 (∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h)) :=
      le_min zero_le_one h1
    simp only [hw]
    linarith [he0 i]
  have hw8 : ∀ i, w i ≤ 8 := fun i => by
    simp only [hw]
    linarith [he1 i, min_le_left 1 (∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h))]
  rw [← Finset.sum_filter_add_sum_filter_not (range J) (fun i => i < 9)]
  have hA : ∑ i ∈ (range J).filter (fun i => i < 9), ((i : ℝ) + 1) ^ 4 * w i ≤ 122664 := by
    calc ∑ i ∈ (range J).filter (fun i => i < 9), ((i : ℝ) + 1) ^ 4 * w i
        ≤ ∑ i ∈ range 9, ((i : ℝ) + 1) ^ 4 * 8 := by
          refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw8 i)
            (by positivity)).trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
          exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      _ = 122664 := by norm_num [Finset.sum_range_succ]
  have hB : ∑ i ∈ (range J).filter (fun i => ¬ i < 9), ((i : ℝ) + 1) ^ 4 * w i ≤ 683 := by
    calc ∑ i ∈ (range J).filter (fun i => ¬ i < 9), ((i : ℝ) + 1) ^ 4 * w i
        ≤ ∑ i ∈ (range J).filter (fun i => ¬ i < 9), 63 * (97.5 / ((i : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi9 : 9 ≤ i := by have := (Finset.mem_filter.1 hi).2; omega
          have h1 := weight_tail_le (J := J) he0 hdecay hi9
          have h2 := pow_four_mul_exp_le i
          have h3 : ((i : ℝ) + 1) ^ 4 * w i ≤ ((i : ℝ) + 1) ^ 4 * (63 * exp (-((i : ℝ) + 3))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          nlinarith
      _ ≤ ∑ i ∈ Ico 9 J, 63 * (97.5 / ((i : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
          have := Finset.mem_filter.1 hi
          exact Finset.mem_Ico.2 ⟨by omega, Finset.mem_range.1 this.1⟩
      _ = 63 * 97.5 * ∑ i ∈ Ico 9 J, 1 / ((i : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 63 * 97.5 * (1 / 9) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le J) (by norm_num)
      _ ≤ 683 := by norm_num
  linarith

end

end B0167
