module

public import B0118.Octopus.QuarticTerms

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {α : Type} [Fintype α] {n : ℕ} (ρ : Equiv.Perm (Fin n) →* Module.End ℝ (α → ℂ))

theorem realInner_sum_pairOperator (k : Fin n) (x : Fin n → ℝ) (ψ : α → ℂ) :
    realInner ψ ((∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j) ψ) =
      (∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ)) * realInner ψ ψ -
        2 * (∑ i, x i) * ∑ j, x j * swapEnergyRep ρ ψ j k +
          ∑ i, ∑ j, x i * x j * swapEnergyRep ρ ψ i j := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, realInner_sum_right, realInner_smul_right,
    realInner_pairOperator]
  have e0 : (∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ)) * realInner ψ ψ =
      ∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ) * realInner ψ ψ := by
    simp only [Finset.sum_mul]
  have e1 : ∑ i, ∑ j, x i * x j * swapEnergyRep ρ ψ i k =
      (∑ i, x i) * ∑ j, x j * swapEnergyRep ρ ψ j k := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, x i * x j * swapEnergyRep ρ ψ j k =
      (∑ i, x i) * ∑ j, x j * swapEnergyRep ρ ψ j k := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, ∑ j, x i * x j * ((pairWeight i j : ℝ) * realInner ψ ψ -
      swapEnergyRep ρ ψ i k - swapEnergyRep ρ ψ j k + swapEnergyRep ρ ψ i j) =
      ∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ) * realInner ψ ψ -
        ∑ i, ∑ j, x i * x j * swapEnergyRep ρ ψ i k - ∑ i, ∑ j, x i * x j * swapEnergyRep ρ ψ j k +
          ∑ i, ∑ j, x i * x j * swapEnergyRep ρ ψ i j := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e3, ← e0, e1, e2]
  ring

theorem sq_mul_realInner_sub_realInner (k : Fin n) (x : Fin n → ℝ) (ψ : α → ℂ) :
    (∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ)) ^ 2 * realInner ψ ψ -
      realInner ((∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j) ψ)
        ((∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j) ψ) =
      ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d * quarticTerm ρ k ψ ![a, b, c, d] := by
  have h1 : realInner ((∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j) ψ)
        ((∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j) ψ) = ∑ a, ∑ b, ∑ c, ∑ d,
      x a * x b * x c * x d * realInner (pairOperator ρ k a b ψ) (pairOperator ρ k c d ψ) := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, realInner_sum_left,
      realInner_sum_right, realInner_smul_left, realInner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
        rw [realInner_comm (pairOperator ρ k c d ψ)]
        ring
  have h2 : (∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ)) ^ 2 * realInner ψ ψ =
      ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d *
        ((pairWeight a b : ℝ) * pairWeight c d * realInner ψ ψ) := by
    rw [sq, mul_assoc]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [h1, h2]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have e : quarticTerm ρ k ψ ![a, b, c, d] =
      ((pairWeight a b * pairWeight c d : ℤ) : ℝ) * realInner ψ ψ -
        realInner (pairOperator ρ k a b ψ) (pairOperator ρ k c d ψ) := rfl
  rw [e]
  push_cast
  ring

theorem realInner_sum_pairOperator_le (hρ : IsOrthogonal ρ) (k : Fin n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hk : x k = 0) (ψ : α → ℂ) :
    realInner ((∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j) ψ)
        ((∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j) ψ) ≤
      (∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ)) ^ 2 * realInner ψ ψ := by
  have h := sq_mul_realInner_sub_realInner ρ k x ψ
  have e : ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d * quarticTerm ρ k ψ ![a, b, c, d] =
      ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) * quarticTerm ρ k ψ t := by
    rw [sum_fin_four]
    simp [Fin.prod_univ_four]
  have hsym : ∀ σ : Equiv.Perm (Fin 4),
      ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) * quarticTerm ρ k ψ t =
        ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) * quarticTerm ρ k ψ (t ∘ σ) := by
    intro σ
    let e : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) :=
      { toFun := fun t => t ∘ σ
        invFun := fun t => t ∘ σ.symm
        left_inv := fun t => by funext i; simp
        right_inv := fun t => by funext i; simp }
    refine (Fintype.sum_equiv e _ _ fun t => ?_).symm
    congr 1
    exact (Equiv.prod_comp σ fun i => x (t i)).symm
  have h24 : (24 : ℝ) * ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) * quarticTerm ρ k ψ t =
      ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) *
        ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ k ψ (t ∘ σ) := by
    have hf : Nat.factorial 4 = 24 := rfl
    calc (24 : ℝ) * ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) * quarticTerm ρ k ψ t =
        ∑ σ : Equiv.Perm (Fin 4), ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) * quarticTerm ρ k ψ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hf,
            nsmul_eq_mul]
          norm_num
      _ = ∑ σ : Equiv.Perm (Fin 4), ∑ t : Fin 4 → Fin n,
          (∏ i, x (t i)) * quarticTerm ρ k ψ (t ∘ σ) := Finset.sum_congr rfl fun σ _ => hsym σ
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
  have hnn : 0 ≤ ∑ t : Fin 4 → Fin n, (∏ i, x (t i)) *
      ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ k ψ (t ∘ σ) := by
    refine Finset.sum_nonneg fun t _ => ?_
    by_cases ht : ∃ i, t i = k
    · obtain ⟨i, hi⟩ := ht
      rw [Finset.prod_eq_zero (mem_univ i) (by rw [hi, hk]), zero_mul]
    · push Not at ht
      exact mul_nonneg (Finset.prod_nonneg fun i _ => hx (t i))
        (sum_quarticTerm_nonneg ρ hρ k ψ t ht)
  linarith

theorem octopus_inequality (hρ : IsOrthogonal ρ) (k : Fin n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hk : x k = 0) (ψ : α → ℂ) :
    ∑ i, ∑ j, x i * x j * swapEnergyRep ρ ψ i j ≤
      2 * (∑ i, x i) * ∑ j, x j * swapEnergyRep ρ ψ j k := by
  by_cases hC0 : ∑ i, x i = 0
  · have hx0 : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).1 hC0 i (mem_univ i)
    simp [hx0]
  have hCpos : 0 < ∑ i, x i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hx i) (Ne.symm hC0)
  have hIC : (∑ i, x i) ^ 2 ≤ ∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : (1 : ℝ) ≤ pairWeight i j := by
      unfold pairWeight
      split_ifs <;> norm_num
    nlinarith [mul_nonneg (hx i) (hx j)]
  have hIpos : 0 < ∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ) :=
    lt_of_lt_of_le (pow_pos hCpos 2) hIC
  have hlin := realInner_sum_pairOperator ρ k x ψ
  have hquad := realInner_sum_pairOperator_le ρ hρ k x hx hk ψ
  set I := ∑ i, ∑ j, x i * x j * (pairWeight i j : ℝ)
  set W := ∑ i, ∑ j, (x i * x j) • pairOperator ρ k i j
  have hexp : realInner (I • ψ - W ψ) (I • ψ - W ψ) =
      I ^ 2 * realInner ψ ψ - 2 * I * realInner ψ (W ψ) + realInner (W ψ) (W ψ) := by
    rw [realInner_sub_left, realInner_sub_right, realInner_sub_right, realInner_smul_left,
      realInner_smul_left, realInner_smul_right, realInner_smul_right, realInner_comm (W ψ) ψ]
    ring
  have h0 := realInner_self_nonneg (I • ψ - W ψ)
  have key : realInner ψ (W ψ) ≤ I * realInner ψ ψ := by nlinarith
  linarith

end

end B0118
