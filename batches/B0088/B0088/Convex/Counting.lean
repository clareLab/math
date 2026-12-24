module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0088

open Finset

theorem sum_pow_fin_le {K : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∑ j : Fin (K + 1), θ ^ (j : ℕ) ≤ (1 - θ)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j => θ ^ j), geom_sum_eq hθ1.ne]
  rw [div_le_iff_of_neg (by linarith), inv_mul_eq_div, div_eq_mul_inv]
  have h1 : (1 - θ) * (1 - θ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h2 : 0 ≤ θ ^ (K + 1) := pow_nonneg hθ0 _
  nlinarith [h1]

theorem card_filter_sum_le (m K : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (((univ : Finset (Fin m → Fin (K + 1))).filter fun k => ∑ i, (k i : ℕ) ≤ K).card : ℝ) ≤
      θ⁻¹ ^ K * (1 - θ)⁻¹ ^ m := by
  have hpos : ∀ k : Fin m → Fin (K + 1), 0 ≤ θ ^ (∑ i, (k i : ℕ)) * θ⁻¹ ^ K :=
    fun k => by positivity
  calc (((univ : Finset (Fin m → Fin (K + 1))).filter fun k => ∑ i, (k i : ℕ) ≤ K).card : ℝ)
      = ∑ k ∈ (univ : Finset (Fin m → Fin (K + 1))).filter (fun k => ∑ i, (k i : ℕ) ≤ K),
          (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ (univ : Finset (Fin m → Fin (K + 1))).filter (fun k => ∑ i, (k i : ℕ) ≤ K),
          θ ^ (∑ i, (k i : ℕ)) * θ⁻¹ ^ K := by
        refine sum_le_sum fun k hk => ?_
        have hk' := (mem_filter.mp hk).2
        have h1 : θ ^ K ≤ θ ^ (∑ i, (k i : ℕ)) := pow_le_pow_of_le_one hθ0.le hθ1.le hk'
        have h2 : θ ^ K * θ⁻¹ ^ K = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ0.ne', one_pow]
        nlinarith [pow_pos (inv_pos.mpr hθ0) K]
    _ ≤ ∑ k : Fin m → Fin (K + 1), θ ^ (∑ i, (k i : ℕ)) * θ⁻¹ ^ K :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hpos k
    _ = θ⁻¹ ^ K * ∏ _i : Fin m, ∑ j : Fin (K + 1), θ ^ (j : ℕ) := by
        rw [← sum_mul, mul_comm]
        congr 1
        have h := prod_univ_sum (fun _ : Fin m => (univ : Finset (Fin (K + 1))))
          (fun _ j => θ ^ (j : ℕ))
        rw [Fintype.piFinset_univ] at h
        rw [h]
        exact sum_congr rfl fun k _ => (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ θ⁻¹ ^ K * (1 - θ)⁻¹ ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans ?_ (Fin.prod_const m (1 - θ)⁻¹).le
        exact prod_le_prod₀ (fun _ _ => sum_nonneg fun j _ => by positivity)
          fun _ _ => sum_pow_fin_le hθ0.le hθ1

theorem card_hamming_le {m : ℕ} (σ₀ : Fin m → Bool) (K : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) :
    (((univ : Finset (Fin m → Bool)).filter fun σ =>
        (univ.filter fun i => σ i ≠ σ₀ i).card ≤ K).card : ℝ) ≤ θ⁻¹ ^ K * (1 + θ) ^ m := by
  set e : (Fin m → Bool) → ℕ := fun σ => ∑ i, if σ i ≠ σ₀ i then 1 else 0
  have hcard : ∀ σ : Fin m → Bool, (univ.filter fun i => σ i ≠ σ₀ i).card = e σ := by
    intro σ
    rw [card_filter]
  have hpos : ∀ σ : Fin m → Bool, 0 ≤ θ ^ e σ * θ⁻¹ ^ K := fun σ => by positivity
  calc (((univ : Finset (Fin m → Bool)).filter fun σ =>
        (univ.filter fun i => σ i ≠ σ₀ i).card ≤ K).card : ℝ)
      = ∑ σ ∈ (univ : Finset (Fin m → Bool)).filter (fun σ =>
          (univ.filter fun i => σ i ≠ σ₀ i).card ≤ K), (1 : ℝ) := by simp
    _ ≤ ∑ σ ∈ (univ : Finset (Fin m → Bool)).filter (fun σ =>
          (univ.filter fun i => σ i ≠ σ₀ i).card ≤ K), θ ^ e σ * θ⁻¹ ^ K := by
        refine sum_le_sum fun σ hσ => ?_
        have hk' := (mem_filter.mp hσ).2
        rw [hcard] at hk'
        have h1 : θ ^ K ≤ θ ^ e σ := pow_le_pow_of_le_one hθ0.le hθ1 hk'
        have h2 : θ ^ K * θ⁻¹ ^ K = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ0.ne', one_pow]
        nlinarith [pow_pos (inv_pos.mpr hθ0) K]
    _ ≤ ∑ σ : Fin m → Bool, θ ^ e σ * θ⁻¹ ^ K :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ => hpos σ
    _ = θ⁻¹ ^ K * ∏ i : Fin m, ∑ b : Bool, θ ^ (if b ≠ σ₀ i then 1 else 0) := by
        rw [← sum_mul, mul_comm]
        congr 1
        have h := prod_univ_sum (fun _ : Fin m => (univ : Finset Bool))
          (fun i b => θ ^ (if b ≠ σ₀ i then 1 else 0))
        rw [Fintype.piFinset_univ] at h
        rw [h]
        exact sum_congr rfl fun σ _ => (prod_pow_eq_pow_sum _ _ _).symm
    _ = θ⁻¹ ^ K * (1 + θ) ^ m := by
        congr 1
        refine (prod_congr rfl fun i _ => ?_).trans (Fin.prod_const m (1 + θ))
        cases h : σ₀ i <;> simp [add_comm]

theorem pow_le_of_pow_ge {a c : ℝ} {k K m : ℕ} (ha : 0 ≤ a) (hc : 1 ≤ c) (h : a ≤ c ^ k)
    (hK : k * K ≤ m) : a ^ K ≤ c ^ m :=
  calc a ^ K ≤ (c ^ k) ^ K := pow_le_pow_left₀ ha h K
    _ = c ^ (k * K) := (pow_mul c k K).symm
    _ ≤ c ^ m := pow_le_pow_right₀ hc hK

end B0088
