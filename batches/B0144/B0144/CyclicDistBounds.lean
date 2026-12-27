module

public import B0144.AntidiagonalBounds

@[expose] public noncomputable section

open Finset

namespace B0144

theorem max_zero_le_sub (x : ℝ) :
    max 0 x ≤ max 0 (x + 1) ^ 2 / 2 - max 0 x ^ 2 / 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : (0 : ℝ) ≤ x + 1)]
    nlinarith
  · rw [max_eq_left h]
    have := sq_nonneg (max 0 (x + 1))
    nlinarith

theorem sum_max_zero_le (t : ℝ) (ht : 0 ≤ t) (D : ℕ) :
    ∑ k ∈ range D, max 0 (t - (k + 1)) ≤ t ^ 2 / 2 := by
  have h : ∀ D : ℕ, ∑ k ∈ range D, max 0 (t - (k + 1)) ≤
      max 0 t ^ 2 / 2 - max 0 (t - D) ^ 2 / 2 := by
    intro D
    induction D with
    | zero => simp
    | succ D ih =>
      rw [sum_range_succ]
      have := max_zero_le_sub (t - (D + 1))
      push_cast
      rw [show t - (D + 1) + 1 = t - D by ring] at this
      linarith
  have h1 := h D
  have h2 := sq_nonneg (max 0 (t - D))
  rw [max_eq_right ht] at h1
  linarith

variable {ℓ : ℕ} [NeZero ℓ]

theorem eq_of_cyclicDist_eq_zero {i j : ZMod ℓ} (h : cyclicDist i j = 0) : i = j := by
  rcases sub_eq_of_cyclicDist h with h' | h' <;> simp only [Nat.cast_zero, neg_zero] at h' <;>
    exact sub_eq_zero.mp h'

theorem sum_mul_cyclicDist_ge (w : ZMod ℓ → ZMod ℓ → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hdiag : ∀ i, w i i = 0) (M : ℝ) (hM : 0 < M)
    (hprof : ∀ δ : ℕ, 1 ≤ δ → δ < ℓ →
      ∑ i, ∑ j, (if cyclicDist i j = δ then w i j else 0) ≤ M) :
    (∑ i, ∑ j, w i j) ^ 2 / (2 * M) ≤ ∑ i, ∑ j, (cyclicDist i j : ℝ) * w i j := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  obtain ⟨T, hTdef⟩ : ∃ T, T = ∑ i, ∑ j, w i j := ⟨_, rfl⟩
  have hT : 0 ≤ T := by rw [hTdef]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => hw i j
  obtain ⟨t, htdef⟩ : ∃ t, t = T / M := ⟨_, rfl⟩
  have ht : 0 ≤ t := by rw [htdef]; exact div_nonneg hT hM.le
  have hpt : ∀ i j, t * w i j - max 0 (t - cyclicDist i j) * w i j ≤
      (cyclicDist i j : ℝ) * w i j := by
    intro i j
    rcases le_total t (cyclicDist i j) with h | h
    · rw [max_eq_left (by linarith)]
      nlinarith [hw i j]
    · rw [max_eq_right (by linarith)]
      nlinarith [hw i j]
  have hgroup : ∑ i, ∑ j, max 0 (t - cyclicDist i j) * w i j =
      ∑ δ ∈ range ℓ, max 0 (t - δ) * ∑ i, ∑ j, (if cyclicDist i j = δ then w i j else 0) := by
    have e : ∀ i j, max 0 (t - cyclicDist i j) * w i j =
        ∑ δ ∈ range ℓ, (if cyclicDist i j = δ then max 0 (t - δ) * w i j else 0) := by
      intro i j
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (cyclicDist_lt i j))]
    simp only [e, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun δ _ => ?_
    split_ifs <;> simp
  have hzero : ∑ i, ∑ j, (if cyclicDist i j = 0 then w i j else 0) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rw [eq_of_cyclicDist_eq_zero h, hdiag]
    · rfl
  have hbound : ∑ δ ∈ range ℓ, max 0 (t - δ) *
      ∑ i, ∑ j, (if cyclicDist i j = δ then w i j else 0) ≤ M * (t ^ 2 / 2) := by
    have hsplit : ∀ f : ℕ → ℝ, ∑ δ ∈ range ℓ, f δ = ∑ k ∈ range (ℓ - 1), f (k + 1) + f 0 := by
      intro f
      obtain ⟨n, hn⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, sum_range_succ']
    rw [hsplit]
    simp only [Nat.cast_zero, hzero, mul_zero, add_zero]
    calc ∑ k ∈ range (ℓ - 1), max 0 (t - ((k + 1 : ℕ) : ℝ)) *
          ∑ i, ∑ j, (if cyclicDist i j = k + 1 then w i j else 0)
        ≤ ∑ k ∈ range (ℓ - 1), max 0 (t - (k + 1)) * M := by
          refine sum_le_sum fun k hk => ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (hprof (k + 1) (by omega)
            (by rw [mem_range] at hk; omega)) (le_max_left _ _)
      _ = M * ∑ k ∈ range (ℓ - 1), max 0 (t - (k + 1)) := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => mul_comm _ _
      _ ≤ M * (t ^ 2 / 2) := mul_le_mul_of_nonneg_left (sum_max_zero_le t ht (ℓ - 1)) hM.le
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hpt i j
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  rw [← hTdef, hgroup] at hsum
  have key : T ^ 2 / (2 * M) = t * T - M * (t ^ 2 / 2) := by
    rw [htdef]
    field_simp
    ring
  rw [← hTdef, key]
  linarith

variable (A B : ZMod ℓ → ZMod ℓ → ℝ)

theorem sum_mul_cyclicDist_shiftCost_ge (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (hY : 0 < shiftCost A B 0 1 + shiftCost A B 1 0) :
    (shiftCost A B 0 0 + shiftCost A B 1 1) ^ 2 / (4 * (shiftCost A B 0 1 + shiftCost A B 1 0))
      ≤ ∑ i, ∑ j, (cyclicDist i j : ℝ) * (|A i j - B i j| + |A i j - B (i + 1) (j + 1)|) := by
  have h := sum_mul_cyclicDist_ge (fun i j => |A i j - B i j| + |A i j - B (i + 1) (j + 1)|)
    (fun i j => add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun i => by simp [hA.2.2, hB.2.2])
    (2 * (shiftCost A B 0 1 + shiftCost A B 1 0)) (by positivity)
    (fun δ _ hδ => sum_ite_cyclicDist_eq_le A B hA hB δ hδ)
  have e : ∑ i, ∑ j, (|A i j - B i j| + |A i j - B (i + 1) (j + 1)|) =
      shiftCost A B 0 0 + shiftCost A B 1 1 := by
    simp only [shiftCost, add_zero, sum_add_distrib]
  calc _ = (∑ i, ∑ j, (|A i j - B i j| + |A i j - B (i + 1) (j + 1)|)) ^ 2 /
        (2 * (2 * (shiftCost A B 0 1 + shiftCost A B 1 0))) := by rw [e]; ring
    _ ≤ _ := h

end B0144
