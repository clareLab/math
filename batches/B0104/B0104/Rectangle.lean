module

public import B0104.WeightedCover
public import B0104.Exact

@[expose] public section

namespace B0104

open Finset
open scoped Classical

theorem exists_rectangle_weighted_cover {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (M : Matrix I (J × K) ℝ) (A : I → J × K → Prop) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (B : Finset J) (C : Finset K),
      B.card ≤ (Matrix.of fun (p : I × K) (j : J) => M p.1 (j, p.2)).rank ∧
      C.card ≤ (Matrix.of fun (p : I × J) (k : K) => M p.1 (p.2, k)).rank ∧
      ∑ i, w i * ∑ t, (if A i t then M i t ^ 2 else 0) ≤
        ∑ i, if (∃ t ∈ B ×ˢ C, A i t) then w i * ∑ t, M i t ^ 2 else 0 := by
  obtain ⟨B, hB, h1⟩ := exists_weighted_cover (Matrix.of fun (p : I × K) (j : J) => M p.1 (j, p.2))
    (fun p j => A p.1 (j, p.2)) (fun p => w p.1) (fun p => hw p.1)
  obtain ⟨C, hC, h2⟩ := exists_weighted_cover (Matrix.of fun (p : I × J) (k : K) => M p.1 (p.2, k))
    (fun p k => ∃ j ∈ B, A p.1 (j, k)) (fun p => w p.1) (fun p => hw p.1)
  refine ⟨B, C, hB, hC, ?_⟩
  simp only [Matrix.of_apply] at h1 h2
  have e1 : ∑ i, w i * ∑ t, (if A i t then M i t ^ 2 else 0) =
      ∑ p : I × K, w p.1 * ∑ j, (if A p.1 (j, p.2) then M p.1 (j, p.2) ^ 2 else 0) := by
    simp only [Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have e2 : ∑ p : I × K,
        (if ∃ j ∈ B, A p.1 (j, p.2) then w p.1 * ∑ j, M p.1 (j, p.2) ^ 2 else 0) =
      ∑ p : I × J, w p.1 * ∑ k, (if ∃ j ∈ B, A p.1 (j, k) then M p.1 (p.2, k) ^ 2 else 0) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have e3 : ∑ p : I × J, (if ∃ k ∈ C, ∃ j ∈ B, A p.1 (j, k) then
        w p.1 * ∑ k, M p.1 (p.2, k) ^ 2 else 0) =
      ∑ i, if (∃ t ∈ B ×ˢ C, A i t) then w i * ∑ t, M i t ^ 2 else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (∃ k ∈ C, ∃ j ∈ B, A i (j, k)) ↔ ∃ t ∈ B ×ˢ C, A i t := by
      constructor
      · rintro ⟨k, hk, j, hj, h⟩
        exact ⟨(j, k), mem_product.mpr ⟨hj, hk⟩, h⟩
      · rintro ⟨⟨j, k⟩, ht, h⟩
        obtain ⟨hj, hk⟩ := mem_product.mp ht
        exact ⟨k, hk, j, hj, h⟩
    by_cases hH : ∃ k ∈ C, ∃ j ∈ B, A i (j, k)
    · rw [ite_eq_left (hiff.mp hH), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => ite_eq_left hH
    · rw [ite_eq_right fun h => hH (hiff.mpr h)]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right hH
  calc ∑ i, w i * ∑ t, (if A i t then M i t ^ 2 else 0) = _ := e1
    _ ≤ _ := h1
    _ = _ := e2
    _ ≤ _ := by convert h2
    _ = _ := e3

theorem exists_rectangle_le {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : I → J × K → Prop) (a : I → ℝ) (W M : Matrix I (J × K) ℝ)
    (hW : ∀ i, a i ^ 2 ≤ ∑ t, W i t ^ 2 ∧ ∀ t, W i t ≠ 0 → A i t) :
    ∃ (B : Finset J) (C : Finset K),
      B.card ≤ (Matrix.of fun (p : I × K) (j : J) => M p.1 (j, p.2)).rank ∧
      C.card ≤ (Matrix.of fun (p : I × J) (k : K) => M p.1 (p.2, k)).rank ∧
      ∑ i ∈ univ.filter (fun i => ∀ t ∈ B ×ˢ C, ¬ A i t), a i ^ 2 ≤
        ∑ i, ∑ t, (W i t - M i t) ^ 2 := by
  choose τ hτ0 hτ1 hτ2 using fun i => exists_comparison (W i) (M i) (A i)
    (fun t ht => by by_contra h; exact ht ((hW i).2 t h))
  obtain ⟨B, C, hB, hC, hcap⟩ := exists_rectangle_weighted_cover M A τ hτ0
  refine ⟨B, C, hB, hC, ?_⟩
  rw [Finset.sum_filter]
  have hper : ∀ i, (if ∀ t ∈ B ×ˢ C, ¬ A i t then a i ^ 2 else 0) +
      (if ∃ t ∈ B ×ˢ C, A i t then τ i * ∑ t, M i t ^ 2 else 0) ≤ ∑ t, W i t ^ 2 := by
    intro i
    by_cases hh : ∃ t ∈ B ×ˢ C, A i t
    · have hn : ¬ ∀ t ∈ B ×ˢ C, ¬ A i t := fun h => by
        obtain ⟨t, ht, hA⟩ := hh
        exact h t ht hA
      rw [ite_eq_right hn, ite_eq_left hh, zero_add]
      exact hτ1 i
    · have hn : ∀ t ∈ B ×ˢ C, ¬ A i t := fun t ht hA => hh ⟨t, ht, hA⟩
      rw [ite_eq_left hn, ite_eq_right hh, add_zero]
      exact (hW i).1
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hper i
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hτ2 i
  rw [Finset.sum_add_distrib] at h1 h2
  linarith

theorem rectangleCoverage {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : I → J × K → Prop) (a : I → ℝ) (ha : ∀ i, a i ≠ 0 → ∃ t, A i t) (r s : ℕ) (D : ℝ) :
    (∃ W M : Matrix I (J × K) ℝ, (∀ i, a i ^ 2 ≤ ∑ t, W i t ^ 2 ∧ ∀ t, W i t ≠ 0 → A i t) ∧
        (Matrix.of fun (p : I × K) (j : J) => M p.1 (j, p.2)).rank ≤ r ∧
        (Matrix.of fun (p : I × J) (k : K) => M p.1 (p.2, k)).rank ≤ s ∧
        ∑ i, ∑ t, (W i t - M i t) ^ 2 ≤ D) ↔
      ∃ (B : Finset J) (C : Finset K), B.card ≤ r ∧ C.card ≤ s ∧
        ∑ i ∈ univ.filter (fun i => ∀ t ∈ B ×ˢ C, ¬ A i t), a i ^ 2 ≤ D := by
  constructor
  · rintro ⟨W, M, hW, hr, hs, hD⟩
    obtain ⟨B, C, hB, hC, hsum⟩ := exists_rectangle_le A a W M hW
    exact ⟨B, C, hB.trans hr, hC.trans hs, hsum.trans hD⟩
  · rintro ⟨B, C, hB, hC, hD⟩
    obtain ⟨W, M, hW, hM, heq⟩ := exists_realisation A a ha (B ×ˢ C)
    refine ⟨W, M, hW, ?_, ?_, by rw [heq]; convert hD⟩
    · refine (rank_le_card_of_apply_eq_zero _ B fun p j hj => ?_).trans hB
      exact hM p.1 (j, p.2) fun h => hj (mem_product.mp h).1
    · refine (rank_le_card_of_apply_eq_zero _ C fun p k hk => ?_).trans hC
      exact hM p.1 (p.2, k) fun h => hk (mem_product.mp h).2

end B0104
