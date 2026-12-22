module

public import B0021.Multisets.Pair
public import B0021.Tensor.PowerForm
public import B0021.Tensor.Flatten
public import B0021.Bounds.Slice
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

private theorem triangle_zero_apply (n : ℕ) (e : Fin 6) :
    triangle n 0 e = if 3 ≤ e.val then n else 0 := by
  fin_cases e <;> rfl

private theorem degSumExcept_zero (g : Graph) :
    degSumExcept 0 g = degrees g 1 + degrees g 2 + degrees g 3 := by
  simp [degSumExcept, Fin.sum_univ_four]

private theorem degSumExcept_one (g : Graph) :
    degSumExcept 1 g = degrees g 0 + degrees g 2 + degrees g 3 := by
  simp [degSumExcept, Fin.sum_univ_four]

private theorem swap_symm_values :
    (Equiv.swap (0 : Fin 4) 1).symm 1 = 0 ∧ (Equiv.swap (0 : Fin 4) 1).symm 2 = 2 ∧
      (Equiv.swap (0 : Fin 4) 1).symm 3 = 3 := by
  decide

private theorem one_lt_sq_and_cube_le {N s : ℕ} (hN : 0 < N) (hs : (N + 1) ^ 2 ≤ s) :
    1 < s ^ 2 ∧ N ^ 3 ≤ s ^ 2 := by
  have h₁ : 2 ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h₂ : N ^ 3 ≤ (N + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) (by omega))
  have h₃ : (N + 1) ^ 4 ≤ s ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact Nat.pow_le_pow_left hs 2
  refine ⟨?_, h₂.trans h₃⟩
  have h₄ : 1 < s := lt_of_lt_of_le (by decide) (h₁.trans hs)
  calc 1 < s := h₄
    _ ≤ s * s := Nat.le_mul_self s
    _ = s ^ 2 := (sq s).symm

private theorem restricts_block (K : Type*) [CommSemiring K] (s D h : ℕ) [NeZero s] {N : ℕ}
    (ρ : Equiv.Perm (Fin 4)) (q : Fin N → Graph) (k₀ : Fin N) :
    Restricts (castTensor K (powerForm s D h ρ q))
      (castTensor K (rowTensor s (powerLayout D ρ q fun _ : Fin h => k₀))) := by
  rw [powerForm, castTensor_directSum]
  exact restricts_directSum_block _ _

private theorem upper_rank (s D : ℕ) [NeZero s] {N n : ℕ} (hN : 0 < N)
    (hs : (N + 1) ^ 2 ≤ s) {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D)
    (hq : ∀ k e, q k e ≤ D) (π : Equiv.Perm (Fin 4)) (i : Fin 4) (k₀ : Fin N)
    (hk : degrees (q k₀) (π.symm i) = 3 * n) (hb : ∀ k, degrees (p k) i ≤ 2 * n)
    {K : Type*} [Field K] (m h : ℕ)
    (hr : Restricts (tensorPower (relabel 1 (castTensor K (graphFamilyTensor s D p))) m)
      (tensorPower (relabel π (castTensor K (graphFamilyTensor s D q))) h)) :
    6 * n * h ≤ (4 * n + 2) * m := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨hQ, hr3⟩ := one_lt_sq_and_cube_le hN hs
  have h₁ := restricts_trans (restricts_of_powerForm K s D m 1 p)
    (restricts_trans hr (restricts_powerForm K s D h π q))
  have h₃ := rank_flatten_le_of_restricts (restricts_trans h₁ (restricts_block K s D h π q k₀)) i
  rw [powerForm, castTensor_directSum] at h₃
  have h₄ := le_rank_flatten_rowTensor (K := K) s (powerLayout D π q fun _ : Fin h => k₀) i
  have h₅ := rank_flatten_directSum_le
    (fun f : Fin m → Fin N => castTensor K (rowTensor s (powerLayout D 1 p f))) i
  have hpos : 0 < s ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne s)) 2
  have h₆ : ∑ f : Fin m → Fin N,
      (flatten (castTensor K (rowTensor s (powerLayout D 1 p f))) i).rank ≤
        N ^ m * (s ^ 2) ^ (2 * n * m) := by
    calc _ ≤ ∑ _f : Fin m → Fin N, (s ^ 2) ^ (2 * n * m) := by
          refine sum_le_sum fun f _ => (rank_flatten_rowTensor_le s _ i).trans ?_
          refine Nat.pow_le_pow_right hpos ?_
          rw [degree_powerLayout D 1 p hp]
          calc ∑ j, degrees (p (f j)) ((1 : Equiv.Perm (Fin 4)).symm i)
              ≤ ∑ _j : Fin m, 2 * n := sum_le_sum fun j _ => hb (f j)
            _ = 2 * n * m := by
              rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ = N ^ m * (s ^ 2) ^ (2 * n * m) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul]
  rw [degree_powerLayout D π q hq] at h₄
  simp only [hk, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₄
  rw [mul_comm h (3 * n)] at h₄
  exact exponent_bound_of_rank hQ hr3 (h₄.trans (h₃.trans (h₅.trans h₆)))

private theorem upper_slice (s D : ℕ) [NeZero s] {N n : ℕ} (hN : 0 < N)
    (hs : (N + 1) ^ 2 ≤ s) {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D)
    (hq : ∀ k e, q k e ≤ D) (σ ρ : Equiv.Perm (Fin 4)) (k₀ : Fin N)
    (hk : q k₀ = triangle n (ρ.symm 0))
    (hb : ∀ k, degrees (p k) (σ.symm 1) + degrees (p k) (σ.symm 2) +
      degrees (p k) (σ.symm 3) ≤ 4 * n + 1)
    {K : Type*} [Field K] (m h : ℕ)
    (hr : Restricts (tensorPower (relabel σ (castTensor K (graphFamilyTensor s D p))) m)
      (tensorPower (relabel ρ (castTensor K (graphFamilyTensor s D q))) h)) :
    6 * n * h ≤ (4 * n + 2) * m := by
  obtain ⟨hQ, hr3⟩ := one_lt_sq_and_cube_le hN hs
  have hT : ∀ e : Fin 6, #{r | powerLayout D ρ q (fun _ : Fin h => k₀) r = some e} =
      if 3 ≤ e.val then n * h else 0 := by
    intro e
    rw [count_powerLayout D ρ q hq, hk, mapGraph_triangle, Equiv.apply_symm_apply,
      triangle_zero_apply]
    split_ifs <;> simp [mul_comm]
  have hR : Restricts (castTensor K (powerForm s D m σ p))
      (paddedMatMul K ((s ^ 2) ^ (n * h))) :=
    restricts_trans (restricts_of_powerForm K s D m σ p)
      (restricts_trans hr (restricts_trans (restricts_powerForm K s D h ρ q)
        (restricts_trans (restricts_block K s D h ρ q k₀)
          (restricts_paddedMatMul_of_triangle s _ (n * h) hT))))
  have h₂ := sq_le_of_restricts_paddedMatMul s (powerLayout D σ p) _ hR
  have h₃ : ∀ f : Fin m → Fin N, min (degree (powerLayout D σ p f) 1)
      (min (degree (powerLayout D σ p f) 2) (degree (powerLayout D σ p f) 3)) ≤
        (4 * n + 1) * m / 3 := by
    intro f
    rw [degree_powerLayout D σ p hp, degree_powerLayout D σ p hp,
      degree_powerLayout D σ p hp]
    have hsum : ∑ j, degrees (p (f j)) (σ.symm 1) + ∑ j, degrees (p (f j)) (σ.symm 2) +
        ∑ j, degrees (p (f j)) (σ.symm 3) ≤ (4 * n + 1) * m := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc _ ≤ ∑ _j : Fin m, (4 * n + 1) := sum_le_sum fun j _ => hb (f j)
        _ = (4 * n + 1) * m := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    generalize (4 * n + 1) * m = X at hsum ⊢
    simp only [Nat.min_def]
    split_ifs <;> omega
  have hpos : 0 < s ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne s)) 2
  have h₄ : ∑ f : Fin m → Fin N, (s ^ 2) ^ min (degree (powerLayout D σ p f) 1)
      (min (degree (powerLayout D σ p f) 2) (degree (powerLayout D σ p f) 3)) ≤
        N ^ m * (s ^ 2) ^ ((4 * n + 1) * m / 3) := by
    calc _ ≤ ∑ _f : Fin m → Fin N, (s ^ 2) ^ ((4 * n + 1) * m / 3) :=
          sum_le_sum fun f _ => Nat.pow_le_pow_right hpos (h₃ f)
      _ = N ^ m * (s ^ 2) ^ ((4 * n + 1) * m / 3) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul]
  exact exponent_bound_of_slice hQ hr3 (h₂.trans h₄)

theorem graphFamilyTensor_upper (s D : ℕ) [NeZero s] {N n : ℕ} (hN : 0 < N) (hs : (N + 1) ^ 2 ≤ s)
    {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D)
    (π : Equiv.Perm (Fin 4))
    (ht : ObstructionCase n (univ.val.map p) (univ.val.map q) π.symm)
    {K : Type*} [Field K] (m h : ℕ)
    (hr : Restricts (tensorPower (castTensor K (graphFamilyTensor s D p)) m)
      (tensorPower (relabel π (castTensor K (graphFamilyTensor s D q))) h)) :
    6 * n * h ≤ (4 * n + 2) * m := by
  have hmem : ∀ {r : Fin N → Graph} (k : Fin N), r k ∈ univ.val.map r :=
    fun k => Multiset.mem_map_of_mem _ (mem_univ_val k)
  rcases ht with ⟨i, hi, g, hg, hgi⟩ | ⟨hb, ht⟩ | ⟨hb, ht⟩
  · obtain ⟨k₀, -, rfl⟩ := Multiset.mem_map.mp hg
    exact upper_rank s D hN hs hp hq π i k₀ hgi (fun k => hi _ (hmem k)) m h hr
  · obtain ⟨k₀, -, hk⟩ := Multiset.mem_map.mp ht
    refine upper_slice s D hN hs hp hq 1 π k₀ hk (fun k => ?_) m h hr
    have hk' := hb _ (hmem k)
    rw [degSumExcept_zero] at hk'
    exact hk'
  · obtain ⟨k₀, -, hk⟩ := Multiset.mem_map.mp ht
    have hr' := restricts_relabel (Equiv.swap 0 1) hr
    rw [relabel_tensorPower, relabel_tensorPower, relabel_relabel] at hr'
    refine upper_slice s D hN hs hp hq (Equiv.swap 0 1) (Equiv.swap 0 1 * π) k₀ ?_
      (fun k => ?_) m h hr'
    · rw [hk, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
        Equiv.swap_apply_left]
    · obtain ⟨h₁, h₂, h₃⟩ := swap_symm_values
      rw [h₁, h₂, h₃]
      have hk' := hb _ (hmem k)
      rw [degSumExcept_one] at hk'
      exact hk'

end

end B0021
