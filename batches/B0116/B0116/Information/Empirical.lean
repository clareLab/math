module

public import B0039.Info.ProdLaw
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0116

open Real Finset

noncomputable section

variable {R : Type*} {N : ℕ}

def freq (P : R → Prop) [DecidablePred P] (z : Fin N → R) : ℝ :=
  (#{i | P (z i)} : ℝ) / N

theorem freq_eq_sum (P : R → Prop) [DecidablePred P] (z : Fin N → R) :
    freq P z = ∑ i, (if P (z i) then (1 : ℝ) else 0) / N := by
  rw [freq, natCast_card_filter, sum_div]

theorem freq_nonneg (P : R → Prop) [DecidablePred P] (z : Fin N → R) : 0 ≤ freq P z := by
  unfold freq
  positivity

theorem freq_le_one (P : R → Prop) [DecidablePred P] (z : Fin N → R) : freq P z ≤ 1 := by
  unfold freq
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by exact_mod_cast hN)]
    have h := card_filter_le (univ : Finset (Fin N)) fun i => P (z i)
    rw [card_univ, Fintype.card_fin] at h
    exact_mod_cast h

section Product

variable [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
theorem sum_weight_freq (w : R → ℝ) (hw : ∑ a, w a = 1) (hN : 0 < N) (P : R → Prop)
    [DecidablePred P] :
    ∑ z : Fin N → R, (∏ i, w (z i)) * freq P z = ∑ a, w a * if P a then 1 else 0 := by
  simp only [freq_eq_sum, mul_sum]
  rw [sum_comm]
  have h : ∀ i : Fin N, ∑ z : Fin N → R, (∏ j, w (z j)) * ((if P (z i) then (1 : ℝ) else 0) / N)
      = ∑ a, w a * ((if P a then (1 : ℝ) else 0) / N) :=
    fun i => B0039.sum_prod_coord (fun _ => w) (fun _ => hw) i
      (fun a => (if P a then (1 : ℝ) else 0) / N)
  rw [sum_congr rfl fun i _ => h i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

omit [DecidableEq R] in
theorem sum_weight (w : R → ℝ) (hw : ∑ a, w a = 1) :
    ∑ z : Fin N → R, ∏ i, w (z i) = 1 :=
  B0039.sum_prod_one (fun _ => w) fun _ => hw

omit [Fintype R] [DecidableEq R] in
theorem weight_nonneg {w : R → ℝ} (hw : ∀ a, 0 ≤ w a) (z : Fin N → R) : 0 ≤ ∏ i, w (z i) :=
  prod_nonneg fun _i _ => hw _

omit [DecidableEq R] in
theorem sum_weight_indicator_le (w : R → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1)
    (hN : 0 < N) (P : R → Prop) [DecidablePred P] {δ : ℝ} (hδ : 0 < δ) :
    ∑ z : Fin N → R, (∏ i, w (z i)) *
        (if δ ≤ |freq P z - ∑ a, w a * (if P a then 1 else 0)| then 1 else 0) ≤
      1 / (N * δ ^ 2) := by
  let g : Fin N → R → ℝ := fun _ a => (if P a then (1 : ℝ) else 0) / N
  have hdev : ∀ z : Fin N → R, freq P z - ∑ a, w a * (if P a then 1 else 0) =
      ∑ i, (g i (z i) - ∑ a, w a * g i a) := by
    intro z
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [g, freq_eq_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_assoc', ← sum_div]
    field_simp
  have h := B0039.chebyshev_gen w hw0 hw g hδ
  simp only [← hdev] at h
  refine h.trans ?_
  have hvar : ∀ i : Fin N, ∑ a, w a * (g i a - ∑ b, w b * g i b) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
    intro i
    have hm0 : 0 ≤ ∑ b, w b * g i b := sum_nonneg fun b _ => mul_nonneg (hw0 b) (by
      simp only [g]; positivity)
    have hm1 : ∑ b, w b * g i b ≤ 1 / N := by
      calc ∑ b, w b * g i b ≤ ∑ b, w b * (1 / N) := sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (by
              simp only [g]
              exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (Nat.cast_nonneg _))
              (hw0 b)
        _ = 1 / N := by rw [← sum_mul, hw, one_mul]
    have hpt : ∀ a, (g i a - ∑ b, w b * g i b) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
      intro a
      have hg0 : 0 ≤ g i a := by simp only [g]; positivity
      have hg1 : g i a ≤ 1 / N := by
        simp only [g]
        exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
      have hab : |g i a - ∑ b, w b * g i b| ≤ 1 / N := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      calc (g i a - ∑ b, w b * g i b) ^ 2 = |g i a - ∑ b, w b * g i b| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = 1 / (N : ℝ) ^ 2 := by rw [div_pow, one_pow]
    calc ∑ a, w a * (g i a - ∑ b, w b * g i b) ^ 2 ≤ ∑ a, w a * (1 / (N : ℝ) ^ 2) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hw0 a)
      _ = 1 / (N : ℝ) ^ 2 := by rw [← sum_mul, hw, one_mul]
  have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => hvar i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (∑ i, ∑ a, w a * (g i a - ∑ b, w b * g i b) ^ 2) / δ ^ 2
      ≤ (N * (1 / (N : ℝ) ^ 2)) / δ ^ 2 := div_le_div_of_nonneg_right hsum (by positivity)
    _ = 1 / (N * δ ^ 2) := by field_simp

theorem exists_negMulLog_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x - y| < δ →
      |negMulLog x - negMulLog y| < ε := by
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have := h x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at this

theorem abs_negMulLog_sub_le_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) : |negMulLog x - negMulLog y| ≤ 1 := by
  have h1 := negMulLog_nonneg hx0 hx1
  have h2 := negMulLog_nonneg hy0 hy1
  have h3 := negMulLog_le_one_sub_self hx0
  have h4 := negMulLog_le_one_sub_self hy0
  rw [abs_le]
  constructor <;> linarith

theorem exists_sum_weight_negMulLog_freq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ (R : Type) [Fintype R] [DecidableEq R] (w : R → ℝ), (∀ a, 0 ≤ w a) →
      ∑ a, w a = 1 → ∀ (P : R → Prop) [DecidablePred P] (N : ℕ), 0 < N →
      ∑ z : Fin N → R, (∏ i, w (z i)) *
          |negMulLog (freq P z) - negMulLog (∑ a, w a * if P a then 1 else 0)| ≤ ε + M / N := by
  obtain ⟨δ, hδ, hu⟩ := exists_negMulLog_uniform hε
  refine ⟨1 / δ ^ 2, fun R _ _ w hw0 hw P _ N hN => ?_⟩
  set q := ∑ a, w a * if P a then (1 : ℝ) else 0 with hq
  have hq0 : 0 ≤ q := sum_nonneg fun a _ => mul_nonneg (hw0 a) (by split_ifs <;> norm_num)
  have hq1 : q ≤ 1 := by
    calc q ≤ ∑ a, w a := sum_le_sum fun a _ => by
          have := hw0 a
          split_ifs <;> simp [this]
      _ = 1 := hw
  have hpt : ∀ z : Fin N → R, |negMulLog (freq P z) - negMulLog q| ≤
      ε + (if δ ≤ |freq P z - q| then 1 else 0) := by
    intro z
    split_ifs with h
    · linarith [abs_negMulLog_sub_le_one (freq_nonneg P z) (freq_le_one P z) hq0 hq1]
    · push Not at h
      linarith [hu _ _ (freq_nonneg P z) (freq_le_one P z) hq0 hq1 h]
  have hsum := sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin N → R))) =>
    mul_le_mul_of_nonneg_left (hpt z) (weight_nonneg hw0 z)
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_weight w hw, one_mul] at hsum
  have hc := sum_weight_indicator_le w hw0 hw hN P hδ
  rw [← hq] at hc
  have e : 1 / δ ^ 2 / (N : ℝ) = 1 / (N * δ ^ 2) := by field_simp
  rw [e]
  linarith

end Product

end

end B0116
