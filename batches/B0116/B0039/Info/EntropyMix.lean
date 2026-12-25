module

public import B0039.Info.ProdLaw

@[expose] public section

namespace B0039

open Real

noncomputable section

section Mix

theorem negMulLog_sum_le {ι : Type*} (S : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ S, 0 ≤ x i) :
    negMulLog (∑ i ∈ S, x i) ≤ ∑ i ∈ S, negMulLog (x i) := by
  have e : negMulLog (∑ i ∈ S, x i) = ∑ i ∈ S, -(x i * log (∑ j ∈ S, x j)) := by
    rw [negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [e]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (hx i hi).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have hle : x i ≤ ∑ j ∈ S, x j := Finset.single_le_sum hx hi
    have hlog : log (x i) ≤ log (∑ j ∈ S, x j) := Real.log_le_log h0 hle
    have := mul_le_mul_of_nonneg_left hlog h0.le
    rw [negMulLog]
    linarith

theorem entropy_sum_le {α ι : Type*} [Fintype α] (S : Finset ι) {y : ι → α → ℝ}
    (hy : ∀ i ∈ S, ∀ a, 0 ≤ y i a) :
    entropy (fun a => ∑ i ∈ S, y i a) ≤ ∑ i ∈ S, entropy (y i) := by
  have hl := Real.log_pos one_lt_two
  unfold entropy
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_div, div_le_div_iff_of_pos_right hl]
  exact negMulLog_sum_le S fun i hi => hy i hi a

theorem entropy_smul {α : Type*} [Fintype α] (c : ℝ) (p : α → ℝ) :
    entropy (fun a => c * p a) = c * entropy p + negMulLog c / log 2 * ∑ a, p a := by
  unfold entropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Real.negMulLog_mul]
  ring

theorem entropy_mix_le {α ι : Type*} [Fintype α] (S : Finset ι) {c : ι → ℝ} {p : ι → α → ℝ}
    (hc : ∀ i ∈ S, 0 ≤ c i) (hp : ∀ i ∈ S, IsLaw (p i)) :
    entropy (fun a => ∑ i ∈ S, c i * p i a) ≤
      ∑ i ∈ S, (c i * entropy (p i) + negMulLog (c i) / log 2) := by
  refine (entropy_sum_le S (y := fun i a => c i * p i a) fun i hi a =>
    mul_nonneg (hc i hi) ((hp i hi).1 a)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  show entropy (fun a => c i * p i a) = _
  rw [entropy_smul, (hp i hi).2, mul_one]

theorem sum_negMulLog_le_kraft {ι : Type*} (S : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ S, 0 ≤ x i)
    (ℓ : ι → ℝ) (hK : ∑ i ∈ S, (2 : ℝ) ^ (-ℓ i) ≤ 1) :
    ∑ i ∈ S, negMulLog (x i) / log 2 ≤
      negMulLog (∑ i ∈ S, x i) / log 2 + ∑ i ∈ S, x i * ℓ i := by
  have hl := Real.log_pos one_lt_two
  have hX : 0 ≤ ∑ i ∈ S, x i := Finset.sum_nonneg hx
  have hz0 : (∑ i ∈ S, x i = 0) → ∀ i ∈ S, x i = 0 := fun h =>
    (Finset.sum_eq_zero_iff_of_nonneg hx).1 h
  generalize hXd : ∑ i ∈ S, x i = X at hX hz0 ⊢
  rcases hX.eq_or_lt with h0 | h0
  · have hz := hz0 h0.symm
    have e1 : ∑ i ∈ S, negMulLog (x i) / log 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, negMulLog_zero, zero_div]
    have e2 : ∑ i ∈ S, x i * ℓ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    simp only [e1, e2, ← h0, negMulLog_zero, zero_div, add_zero, le_refl]
  · have h1 : ∀ i ∈ S, negMulLog (x i) ≤
        -(x i) * log X + log 2 * (x i * ℓ i) + (X * (2 : ℝ) ^ (-ℓ i) - x i) := by
      intro i hi
      have hq2 : 0 < (2 : ℝ) ^ (-ℓ i) := Real.rpow_pos_of_pos two_pos _
      have h := negMulLog_le_of_pos (hx i hi) (mul_pos h0 hq2)
      rw [Real.log_mul h0.ne' hq2.ne', Real.log_rpow two_pos] at h
      calc negMulLog (x i) ≤ _ := h
        _ = _ := by ring
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hXd] at h2
    have h3 : X * ∑ i ∈ S, (2 : ℝ) ^ (-ℓ i) ≤ X := by
      have := mul_le_mul_of_nonneg_left hK h0.le
      linarith
    have h4 : negMulLog X = -X * log X := rfl
    rw [← Finset.sum_div, div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
    nlinarith

theorem sum_negMulLog_le_logb_card {ι : Type*} (S : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) (hs : ∑ i ∈ S, x i = 1) :
    ∑ i ∈ S, negMulLog (x i) / log 2 ≤ Real.logb 2 S.card := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hs
    exact zero_ne_one hs
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 hne)
  have e : (2 : ℝ) ^ (-Real.logb 2 S.card) = 1 / S.card := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) hc, one_div]
  have hK : ∑ _i ∈ S, (2 : ℝ) ^ (-Real.logb 2 S.card) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, e, mul_one_div_cancel hc.ne']
  have h := sum_negMulLog_le_kraft S hx (fun _ => Real.logb 2 S.card) hK.le
  rw [hs, negMulLog_one, zero_div, zero_add, ← Finset.sum_mul, hs, one_mul] at h
  exact h

theorem entropy_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {x : α → ℝ}
    (hx : ∀ a, 0 ≤ x a) (g : α → β) :
    entropy (fun b => ∑ a, x a * (if b = g a then 1 else 0)) ≤ entropy x := by
  have hl := Real.log_pos one_lt_two
  have h1 : ∀ b, negMulLog (∑ a, x a * (if b = g a then 1 else 0)) ≤
      ∑ a, negMulLog (x a * (if b = g a then 1 else 0)) := fun b =>
    negMulLog_sum_le _ fun a _ => mul_nonneg (hx a) (by split_ifs <;> norm_num)
  have h2 : ∑ b, ∑ a, negMulLog (x a * (if b = g a then 1 else 0)) = ∑ a, negMulLog (x a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∀ b, negMulLog (x a * (if b = g a then 1 else 0)) =
        if b = g a then negMulLog (x a) else 0 := by
      intro b
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_ite_eq']
    simp
  unfold entropy
  rw [← Finset.sum_div, ← Finset.sum_div, div_le_div_iff_of_pos_right hl]
  calc ∑ b, negMulLog (∑ a, x a * (if b = g a then 1 else 0))
      ≤ ∑ b, ∑ a, negMulLog (x a * (if b = g a then 1 else 0)) := Finset.sum_le_sum fun b _ => h1 b
    _ = ∑ a, negMulLog (x a) := h2

theorem entropy_marg_le {α β : Type*} [Fintype α] [Fintype β] {y : α × β → ℝ}
    (hy : ∀ p, 0 ≤ y p) : entropy (fun b => ∑ a, y (a, b)) ≤ entropy y := by
  have hl := Real.log_pos one_lt_two
  unfold entropy
  rw [← Finset.sum_div, ← Finset.sum_div, div_le_div_iff_of_pos_right hl, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_le_sum fun b _ => negMulLog_sum_le _ fun a _ => hy (a, b)

theorem negMulLog_prod {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    negMulLog (∏ i, x i) = (∏ i, x i) * ∑ i, -log (x i) := by
  by_cases h : ∀ i, x i ≠ 0
  · rw [negMulLog, Real.log_prod fun i _ => h i, Finset.sum_neg_distrib]
    ring
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : ∏ j, x j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [this, negMulLog_zero, zero_mul]

theorem entropy_prodLaw {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] {p : ι → A → ℝ}
    (hp : ∀ i, ∑ a, p i a = 1) :
    entropy (fun u : ι → A => ∏ i, p i (u i)) = ∑ i, entropy (p i) := by
  unfold entropy
  show ∑ u : ι → A, negMulLog (∏ i, p i (u i)) / log 2 = ∑ i, ∑ a, negMulLog (p i a) / log 2
  have e1 : ∀ u : ι → A, negMulLog (∏ i, p i (u i)) / log 2 =
      ∑ i, (∏ j, p j (u j)) * (-log (p i (u i)) / log 2) := by
    intro u
    rw [negMulLog_prod, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_prod_coord p hp i (fun a => -log (p i a) / log 2)]
  exact Finset.sum_congr rfl fun a _ => by rw [negMulLog]; ring

theorem entropy_vecMul_le {α β : Type*} [Fintype α] [Fintype β] {x : α → ℝ} (hx : IsLaw x)
    {K : α → β → ℝ} (hK : ∀ a, IsLaw (K a)) :
    entropy (fun b => ∑ a, x a * K a b) ≤ entropy x + ∑ a, x a * entropy (K a) := by
  refine (entropy_mix_le Finset.univ (fun a _ => hx.1 a) (fun a _ => hK a)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, add_comm]
  rfl

end Mix

end

end B0039
