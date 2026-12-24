module

public import B0087.PermVector
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0087

open Finset Equiv Submodule

variable {I : Type*} [DecidableEq I]

def LineSums [Fintype I] (z : I × I → ℝ) (s : ℝ) : Prop :=
  (∀ i, ∑ j, z (i, j) = s) ∧ ∀ j, ∑ i, z (i, j) = s

theorem exists_lineSums [Fintype I] {z : I × I → ℝ}
    (hz : z ∈ span ℝ (Set.range (permVector (I := I)))) :
    ∃ s, LineSums z s := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨1, permVector_row_sum p, permVector_col_sum p⟩
  | zero => exact ⟨0, fun i => by simp, fun j => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs1, hs2⟩ := hx
    obtain ⟨t, ht1, ht2⟩ := hy
    refine ⟨s + t, fun i => ?_, fun j => ?_⟩
    · simp [Finset.sum_add_distrib, hs1, ht1]
    · simp [Finset.sum_add_distrib, hs2, ht2]
  | smul a x _ hx =>
    obtain ⟨s, hs1, hs2⟩ := hx
    refine ⟨a * s, fun i => ?_, fun j => ?_⟩
    · simp [← Finset.mul_sum, hs1]
    · simp [← Finset.mul_sum, hs2]

theorem mem_span_support_of_nonneg [Fintype I] {z : I × I → ℝ}
    (hz : z ∈ span ℝ (Set.range (permVector (I := I)))) (hnn : ∀ c, 0 ≤ z c) :
    z ∈ span ℝ (permVector '' {p : Perm I | ∀ c, z c = 0 → permVector p c = 0}) := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [show z = 0 from funext fun c => isEmptyElim c.1]
    exact zero_mem _
  obtain ⟨s, hs⟩ := exists_lineSums hz
  have hs0 : 0 ≤ s := by
    rw [← hs.1 i₀]
    exact Finset.sum_nonneg fun j _ => hnn (i₀, j)
  rcases hs0.eq_or_lt with rfl | hspos
  · rw [show z = 0 from funext fun c =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn (c.1, j)).mp (hs.1 c.1) c.2 (mem_univ _)]
    exact zero_mem _
  have hM : Matrix.of (fun i j => s⁻¹ * z (i, j)) ∈ doublyStochastic ℝ I := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => mul_nonneg (inv_nonneg.mpr hspos.le) (hnn _), fun i => ?_, fun j => ?_⟩
    · show ∑ j, s⁻¹ * z (i, j) = 1
      rw [← Finset.mul_sum, hs.1 i, inv_mul_cancel₀ hspos.ne']
    · show ∑ i, s⁻¹ * z (i, j) = 1
      rw [← Finset.mul_sum, hs.2 j, inv_mul_cancel₀ hspos.ne']
  obtain ⟨w, hw0, -, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hentry : ∀ c : I × I, ∑ σ, w σ * permVector σ c = s⁻¹ * z c := fun c => by
    have h := congr_fun (congr_fun hw c.1) c.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h
    exact h
  have hz_eq : z = ∑ σ, (s * w σ) • permVector σ := funext fun c => by
    rw [Finset.sum_apply]
    have h : ∑ σ, ((s * w σ) • permVector σ) c = s * ∑ σ, w σ * permVector σ c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [h, hentry c, ← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
  have key : ∑ σ, (s * w σ) • permVector σ ∈
      span ℝ (permVector '' {p : Perm I | ∀ c, z c = 0 → permVector p c = 0}) := by
    refine Submodule.sum_mem _ fun σ _ => ?_
    rcases (hw0 σ).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, zero_smul]
      exact zero_mem _
    · refine smul_mem _ _ (subset_span ⟨σ, fun c hc => ?_, rfl⟩)
      have hsum : ∑ τ, w τ * permVector τ c = 0 := by rw [hentry c, hc, mul_zero]
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
        mul_nonneg (hw0 τ) (permVector_nonneg τ c)).mp hsum σ (mem_univ σ)
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
  rwa [← hz_eq] at key

end B0087
