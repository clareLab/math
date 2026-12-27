module

public import B0167.Subset.TransportScale
public import B0167.Subset.RadiusBound
public import B0167.Subset.WeightSum

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

theorem log_two_scale_le {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    log (2 * scale n m j) ≤ j + log (2 * n / m) := by
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK := scale_lt (n := n) hm j
  have hnm : (1 : ℝ) ≤ n / m := by rw [le_div_iff₀ hm0, one_mul]; exact_mod_cast hmn
  have h2 : (1 : ℝ) ≤ 2 ^ (j - 1) := one_le_pow₀ one_le_two
  have hK1 : (1 : ℝ) ≤ scale n m j := by exact_mod_cast one_le_scale hm hmn j
  have h3 : (scale n m j : ℝ) ≤ 2 ^ (j - 1) * (2 * (n / m)) := by
    have : (2 : ℝ) ^ (j - 1) * n / m = 2 ^ (j - 1) * (n / m) := by ring
    nlinarith
  have h4 : (2 : ℝ) * scale n m j ≤ 2 ^ j * (2 * n / m) := by
    have e : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e]
    have : (2 : ℝ) * n / m = 2 * (n / m) := by ring
    rw [this]
    nlinarith
  have h5 := Real.log_le_log (by positivity) h4
  have e1 : log ((2 : ℝ) ^ j * (2 * n / m)) = j * log 2 + log (2 * n / m) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e1] at h5
  have h6 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h7 : (j : ℝ) * log 2 ≤ j := by
    have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg j)
    linarith
  linarith

theorem log_le_topLevel {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log n ≤ topLevel n m hm hmn + log (2 * n / m) := by
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hJ1, hJ⟩ := topLevel_spec (n := n) hm hmn
  set J := topLevel n m hm hmn
  have hK := scale_lt (n := n) hm J
  have hJr : (n : ℝ) < 2 * scale n m J := by exact_mod_cast hJ
  have hmJ : (m : ℝ) ≤ 2 ^ (J + 1) := by
    by_contra hcon
    push Not at hcon
    have h1 : (2 : ℝ) ^ (J - 1) * n / m < n / 4 := by
      rw [div_lt_div_iff₀ hm0 (by norm_num)]
      have e : (2 : ℝ) ^ (J + 1) = 4 * 2 ^ (J - 1) := by
        rw [show J + 1 = (J - 1) + 2 by omega, pow_add]
        norm_num
        ring
      rw [e] at hcon
      nlinarith
    have h2 : (n : ℝ) < 4 := by linarith
    have h3 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h4 : (4 : ℝ) ≤ 2 ^ (J + 1) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h1 : log m ≤ (J + 1) * log 2 := by
    have := Real.log_le_log hm0 hmJ
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have h2 : log n = log m + log (2 * n / m) - log 2 := by
    rw [Real.log_div (by positivity) hm0.ne', Real.log_mul two_ne_zero hn0.ne']
    ring
  have h6 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h7 : (J : ℝ) * log 2 ≤ J := by
    have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg J)
    linarith
  linarith

theorem levelDensity_eq {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {B : Finset (Fin n)}
    {i : ℕ} (hi : i ≤ J) (ω : Fin (J + 1) → Fin n) :
    levelDensity J T m B i ω = (n : ℝ) / m * ∑ x ∈ B, kernelProd T i x (ω ⟨i, by omega⟩) := by
  unfold levelDensity
  exact dite_eq_left hi

theorem avg_tail_crude {m : ℕ} (hmn : m ≤ n) (hm : 1 ≤ m) (q : Fin n → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) :
    avgSub n m (fun B => (if 3 / 2 < (n : ℝ) / m * ∑ x ∈ B, q x then 1 else 0) +
      max ((n : ℝ) / m * ∑ x ∈ B, q x - 2) 0) ≤ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpt : ∀ B : Finset (Fin n), (if 3 / 2 < (n : ℝ) / m * ∑ x ∈ B, q x then (1 : ℝ) else 0) +
      max ((n : ℝ) / m * ∑ x ∈ B, q x - 2) 0 ≤
        1 + (n : ℝ) / m * ∑ x, q x * (if x ∈ B then 1 else 0) := fun B => by
    have e : ∑ x ∈ B, q x = ∑ x, q x * (if x ∈ B then 1 else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ B)]
      rw [Finset.sum_eq_zero (s := univ.filter fun x => ¬ x ∈ B) fun x hx => by
        rw [ite_eq_right (mem_filter.1 hx).2, mul_zero], add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, mul_one]
    rw [← e]
    have h0 : 0 ≤ (n : ℝ) / m * ∑ x ∈ B, q x :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hq0 x)
    have h1 : (if 3 / 2 < (n : ℝ) / m * ∑ x ∈ B, q x then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have h2 : max ((n : ℝ) / m * ∑ x ∈ B, q x - 2) 0 ≤ (n : ℝ) / m * ∑ x ∈ B, q x :=
      max_le (by linarith) h0
    linarith
  refine (avgSub_le fun B _ => hpt B).trans ?_
  rw [avgSub_add, avgSub_const hmn, avgSub_mul_left, avgSub_sum]
  have hx : ∀ x, avgSub n m (fun B => q x * (if x ∈ B then (1 : ℝ) else 0)) ≤ q x * (m / n) :=
    fun x => by
      rw [avgSub_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (hq0 x)
      have h := prob_superset_le hmn {x}
      rw [Finset.card_singleton, pow_one] at h
      unfold avgSub
      rw [Finset.sum_boole]
      have e : ((powersetCard m (univ : Finset (Fin n))).filter fun B => x ∈ B) =
          (powersetCard m (univ : Finset (Fin n))).filter fun B => ({x} : Finset (Fin n)) ⊆ B := by
        ext B
        simp
      rw [e]
      exact h
  have h3 : ∑ x, avgSub n m (fun B => q x * (if x ∈ B then (1 : ℝ) else 0)) ≤ m / n := by
    calc _ ≤ ∑ x, q x * (m / n) := Finset.sum_le_sum fun x _ => hx x
      _ = m / n := by rw [← Finset.sum_mul, hq1, one_mul]
  have h4 : (n : ℝ) / m * ∑ x, avgSub n m (fun B => q x * (if x ∈ B then (1 : ℝ) else 0)) ≤ 1 := by
    calc _ ≤ (n : ℝ) / m * (m / n) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 := by field_simp
  linarith

theorem two_pow_ge (i : ℕ) (hi : 9 ≤ i) : (i : ℝ) + 3 ≤ (2 : ℝ) ^ (i - 1) / 20 := by
  have key : ∀ k : ℕ, 20 * (k + 9) + 60 ≤ 2 ^ (k + 8) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 9 := ⟨i - 9, by omega⟩
  have := key k
  rw [show k + 9 - 1 = k + 8 by omega, le_div_iff₀ (by norm_num)]
  have h : ((20 * (k + 9) + 60 : ℕ) : ℝ) ≤ ((2 ^ (k + 8) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h ⊢
  linarith

end

end B0167
