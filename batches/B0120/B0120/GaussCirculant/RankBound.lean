module

public import B0120.GaussCirculant.Gauss
public import B0120.Statements.Main

@[expose] public section

namespace B0120

open Module

theorem gaussCirculantRankBound : Statements.GaussCirculantRankBound := by
  intro F K X Y _ _ _ _ _ _ _ _ _ _ ψ hψ hcard M
  classical
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = ∑ γ, (finrank K ↥(LinearMap.range (M γ)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = ∑ t, (finrank K ↥(LinearMap.range
      (∑ γ, gaussSum (t * γ) ψ • M γ)) : ℝ) := ⟨_, rfl⟩
  rw [← hSd, ← hTd]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq2
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Fintype.card F).ne'
  have hS0 : 0 ≤ S := by rw [hSd]; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hT0 : 0 ≤ T := by rw [hTd]; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hν0 : (0 : ℝ) ≤ ncRank M := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hS0 with hS | hS
  · have hν : ncRank M = 0 := by
      have h := ncRank_le_finrank_iSup M
      have h0 : ⨆ γ, LinearMap.range (M γ) = ⊥ := by
        refine iSup_eq_bot.2 fun γ => ?_
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.cast_nonneg
          (finrank K ↥(LinearMap.range (M i))))).1 (by rw [← hSd]; exact hS.symm) γ
            (Finset.mem_univ _)
        exact Submodule.finrank_eq_zero.1 (by exact_mod_cast this)
      rw [h0, finrank_bot] at h
      omega
    rw [hν, ← hS]
    simp
  rcases eq_or_lt_of_le hT0 with hT | hT
  · have h := gaussCirculant_le_weighted hψ hcard M (a := 1) (b := Fintype.card F * S ^ 2)
      (l := 2 * S) one_pos (mul_pos (by linarith) (pow_pos hS 2)) (by linarith) (by ring)
    rw [← hSd, ← hTd, ← hT] at h
    have h1 : (2 * S) * ncRank M ≤ S := by
      rw [mul_zero, add_zero, one_mul, le_div_iff₀ (by linarith)] at h
      nlinarith [mul_nonneg hS.le hν0]
    have h2 : ncRank M < 1 := by
      have : (ncRank M : ℝ) < 1 := by nlinarith
      exact_mod_cast this
    have h3 : ncRank M = 0 := by omega
    rw [h3, ← hT]
    simp
  · have hST : 0 < S * T / Fintype.card F := div_pos (mul_pos hS hT) (by linarith)
    obtain ⟨l, hld⟩ : ∃ l : ℝ, l = 2 * Real.sqrt (S * T / Fintype.card F) := ⟨_, rfl⟩
    have hl : 0 < l := by rw [hld]; exact mul_pos two_pos (Real.sqrt_pos.2 hST)
    have hqST : (Fintype.card F : ℝ) * (S * T / Fintype.card F) = S * T := by field_simp
    have hl2 : (Fintype.card F : ℝ) * l ^ 2 = 4 * T * S := by
      rw [hld, mul_pow, Real.sq_sqrt hST.le]
      linear_combination 4 * hqST
    have h := gaussCirculant_le_weighted hψ hcard M hT hS hl hl2
    rw [← hSd, ← hTd] at h
    have h1 : ((Fintype.card F : ℝ) - 1) * (l * ncRank M) ≤ 2 * S * T := by
      rw [le_div_iff₀ (by linarith)] at h
      linarith
    have h2 : (((Fintype.card F : ℝ) - 1) * (l * ncRank M)) ^ 2 ≤ (2 * S * T) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (mul_nonneg hl.le hν0)) h1 2
    have e : (((Fintype.card F : ℝ) - 1) * (l * ncRank M)) ^ 2 * Fintype.card F =
        ((Fintype.card F : ℝ) - 1) ^ 2 * (ncRank M : ℝ) ^ 2 * (4 * T * S) := by
      rw [← hl2]; ring
    have h3 : ((Fintype.card F : ℝ) - 1) ^ 2 * (ncRank M : ℝ) ^ 2 * (4 * T * S) ≤
        (Fintype.card F * S * T) * (4 * T * S) := by
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ Fintype.card F)
      rw [e] at this
      linarith
    exact le_of_mul_le_mul_right h3 (mul_pos (mul_pos four_pos hT) hS)

end B0120
