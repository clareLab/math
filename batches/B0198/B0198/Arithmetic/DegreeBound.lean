module

public import B0198.Arithmetic.SignatureBound

public section

namespace B0198.Arithmetic

open NumberField InfinitePlace Module Finset Units.dirichletUnitTheorem
open scoped Classical

universe u

theorem degreeBound {W : ℝ → ℂ} {A H : ℝ} (p n : ℕ)
    (ha : 1 ≤ A) (h0 : W 0 = 0) (hw : ∀ x, A < x → W x = 0)
    (hh : 0 < H) (hH : ∀ x, ‖W x‖ ≤ H)
    (h : ∀ (L : Type u) [Field L] [NumberField L], finrank ℚ L = n →
      ∃ (B : logSpace L → ℝ) (z : ℂ) (C : ℝ), 0 < C ∧ SignedEstimate B W z p C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K = n →
      ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ R : ℝ, 1 ≤ R →
        ‖weightedSum χ W (R ^ n)‖ * R ^ p ≤
          D * discriminantModulus χ.modulus ^ (p + 1) * R ^ n := by
  have he (s : ℕ × ℕ × ℕ) :
      ∃ D : ℝ, 0 < D ∧ ∀ (K : Type u) [Field K] [NumberField K],
        finrank ℚ K = n → placeCounts K = s →
        ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ R : ℝ, 1 ≤ R →
          ‖weightedSum χ W (R ^ n)‖ * R ^ p ≤
            D * discriminantModulus χ.modulus ^ (p + 1) * R ^ n := by
    by_cases hs : ∃ (L : Type u) (_ : Field L) (_ : NumberField L),
        finrank ℚ L = n ∧ placeCounts L = s
    · obtain ⟨L, _, _, hl, rfl⟩ := hs
      obtain ⟨B, z, C, hc, hB⟩ := h L hl
      obtain ⟨D, hd, hD⟩ := signatureBound ha h0 hw hh hH hB hc hl
      exact ⟨D, hd, fun K _ _ _ => hD K⟩
    · refine ⟨1, one_pos, fun K _ _ hk ht => False.elim ?_⟩
      exact hs ⟨K, inferInstance, inferInstance, hk, ht⟩
  choose D hd hD using he
  let S := range (n + 1) ×ˢ (range (n + 1) ×ˢ range 3)
  refine ⟨(∑ s ∈ S, D s) + 1,
    add_pos_of_nonneg_of_pos (sum_nonneg fun s _ => (hd s).le) one_pos, ?_⟩
  intro K _ _ hk χ hn R hr
  have hm : placeCounts K ∈ S := by
    have hu := card_add_two_mul_card_eq_rank K
    simp only [S, placeCounts, mem_product, mem_range, mult]
    split <;> omega
  have hp := one_pos.trans_le (discriminantModulus_one χ.modulus)
  have hc : D (placeCounts K) ≤ (∑ s ∈ S, D s) + 1 :=
    (single_le_sum (f := D) (fun s _ => (hd s).le) hm).trans (le_add_of_nonneg_right zero_le_one)
  exact (hD _ K hk rfl χ hn R hr).trans (by gcongr)

theorem weightedSum_degree {W : ℝ → ℂ} {A H : ℝ} (p n : ℕ)
    (ha : 1 ≤ A) (h0 : W 0 = 0) (hw : ∀ x, A < x → W x = 0)
    (hh : 0 < H) (hH : ∀ x, ‖W x‖ ≤ H)
    (h : ∀ (L : Type u) [Field L] [NumberField L], finrank ℚ L = n →
      ∃ (B : logSpace L → ℝ) (z : ℂ) (C : ℝ), 0 < C ∧ SignedEstimate B W z p C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K = n →
      ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
        ‖weightedSum χ W Y‖ ≤ D * discriminantModulus χ.modulus ^ (p + 1) *
          Y ^ (1 - (p : ℝ) / n) := by
  obtain ⟨D, hd, ht⟩ := degreeBound p n ha h0 hw hh hH h
  refine ⟨D, hd, fun K _ _ hk χ hn Y hy => ?_⟩
  have hp := one_pos.trans_le hy
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk ▸ Module.finrank_pos (R := ℚ) (M := K))
  let R := Y ^ (n : ℝ)⁻¹
  have hr : 1 ≤ R := Real.one_le_rpow hy (by positivity)
  have hr' : R ^ n = Y := by rw [← Real.rpow_natCast]; exact Real.rpow_inv_rpow hp.le hN.ne'
  have hu := ht K hk χ hn R hr
  rw [hr'] at hu
  have hc : Y ^ ((p : ℝ) / n) = R ^ p := by
    rw [div_eq_inv_mul, Real.rpow_mul hp.le, Real.rpow_natCast]
  rw [Real.rpow_sub hp, Real.rpow_one, hc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact hu

end B0198.Arithmetic
