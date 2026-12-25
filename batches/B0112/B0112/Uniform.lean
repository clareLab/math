module

public import B0112.Linear.Kernel
public import B0112.Linear.Restriction
public import B0112.Statements.Main
public import B0038.Verify

@[expose] public section

namespace B0112

open Matrix Module

universe u

theorem exists_close_solution_pair (ε : ℝ) (hε : 0 < ε) (s w : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : Type u) [Field F] (f : Fin s → MvPolynomial (Fin 2) F), (∑ j, degreeSum (f j)) ≤ w →
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
        ((A * B - B * A).rank : ℝ) < δ * n →
        (∀ j, ((orderedEval (f j) A B).rank : ℝ) < δ * n) →
        ∃ m ≤ n, 1 ≤ m ∧ ((n - m : ℕ) : ℝ) < ε * n ∧
          ∃ C D : Matrix (Fin m) (Fin m) F, C * D = D * C ∧ (∀ j, orderedEval (f j) C D = 0) ∧
            ((A - inclusion m n * C * projection m n).rank : ℝ) < ε * n ∧
            ((B - inclusion m n * D * projection m n).rank : ℝ) < ε * n := by
  set ε₁ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  set ε₀ := ε₁ / (2 * (1 + 3 * w)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hwε₀ : (1 + 3 * (w : ℝ)) * ε₀ = ε₁ / 2 := by
    rw [hε₀]
    field_simp
  obtain ⟨δ₀, hδ₀, H⟩ := B0038.R0087.{u} ε₀ hε₀0
  set δ := min δ₀ (ε₁ / (6 * (s + 1))) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by positivity)
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hsδ : (s : ℝ) * δ ≤ ε₁ / 6 := by
    have h₁ : δ ≤ ε₁ / (6 * (s + 1)) := min_le_right _ _
    have h₂ : ((s : ℝ) + 1) * (ε₁ / (6 * (s + 1))) = ε₁ / 6 := by
      field_simp
    have h₃ : (s : ℝ) * δ ≤ ((s : ℝ) + 1) * δ := by nlinarith
    have h₄ : ((s : ℝ) + 1) * δ ≤ ((s : ℝ) + 1) * (ε₁ / (6 * (s + 1))) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    linarith
  refine ⟨δ, hδ0, ?_⟩
  intro F _ f hw n A B hc hf
  have hn : (0 : ℝ) < n := by
    by_contra h
    have h₁ : δ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (not_lt.1 h)
    have h₂ : (0 : ℝ) ≤ ((A * B - B * A).rank : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨C, D, hCD, hAC, hBD, -, -⟩ :=
    H F n A B (hc.trans_le (mul_le_mul_of_nonneg_right hδδ₀ hn.le))
  set W : Submodule F (Fin n → F) :=
    ⨅ j ∈ (Finset.univ : Finset (Fin s)), LinearMap.ker (orderedEval (f j) C D).mulVecLin
    with hW
  have hWmem : ∀ v, v ∈ W ↔ ∀ j, orderedEval (f j) C D *ᵥ v = 0 := by
    intro v
    simp [W, Submodule.mem_iInf]
  have hCW : ∀ v ∈ W, C *ᵥ v ∈ W := by
    intro v hv
    rw [hWmem] at hv ⊢
    intro j
    rw [Matrix.mulVec_mulVec, ← (commute_orderedEval_left (f j) C D hCD).eq,
      ← Matrix.mulVec_mulVec, hv j, Matrix.mulVec_zero]
  have hDW : ∀ v ∈ W, D *ᵥ v ∈ W := by
    intro v hv
    rw [hWmem] at hv ⊢
    intro j
    rw [Matrix.mulVec_mulVec, ← (commute_orderedEval_right (f j) C D hCD).eq,
      ← Matrix.mulVec_mulVec, hv j, Matrix.mulVec_zero]
  obtain ⟨C₀, D₀, hCD₀, hf₀, hX, hY⟩ := exists_restriction C D hCD W hCW hDW
  have hmn : finrank F W ≤ n := by
    have h := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at h
  have hcodim : n ≤ finrank F W + ∑ j, (orderedEval (f j) C D).rank :=
    finrank_iInf_ker_add_sum_rank_ge Finset.univ _
  set l := max (A - C).rank (B - D).rank with hl
  have hlε : (l : ℝ) < ε₀ * n := by
    rw [hl, Nat.cast_max]
    exact max_lt hAC hBD
  have hrank : ∀ j, (orderedEval (f j) C D).rank ≤
      (orderedEval (f j) A B).rank + degreeSum (f j) * l :=
    fun j => rank_orderedEval_le (f j) A B C D l (le_max_left _ _) (le_max_right _ _)
  have hsum : ((∑ j, (orderedEval (f j) C D).rank : ℕ) : ℝ) ≤ s * δ * n + w * l := by
    calc ((∑ j, (orderedEval (f j) C D).rank : ℕ) : ℝ)
        ≤ ∑ j, (((orderedEval (f j) A B).rank : ℝ) + (degreeSum (f j) : ℝ) * l) := by
          push_cast
          exact Finset.sum_le_sum fun j _ => by exact_mod_cast hrank j
      _ = ∑ j, ((orderedEval (f j) A B).rank : ℝ) + ((∑ j, degreeSum (f j) : ℕ) : ℝ) * l := by
          rw [Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ _j : Fin s, δ * n + (w : ℝ) * l := by
          refine add_le_add (Finset.sum_le_sum fun j _ => (hf j).le) ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (Nat.cast_nonneg _)
      _ = s * δ * n + w * l := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hc : ((n - finrank F W : ℕ) : ℝ) ≤ s * δ * n + w * l := by
    have h : n - finrank F W ≤ ∑ j, (orderedEval (f j) C D).rank := by omega
    exact le_trans (by exact_mod_cast h) hsum
  have hwl : (w : ℝ) * l ≤ w * (ε₀ * n) :=
    mul_le_mul_of_nonneg_left hlε.le (Nat.cast_nonneg _)
  have hsδn : (s : ℝ) * δ * n ≤ ε₁ / 6 * n := mul_le_mul_of_nonneg_right hsδ hn.le
  have hwε₀' : (w : ℝ) * ε₀ ≤ ε₁ / 6 := by
    have h₁ : (6 * (w : ℝ)) * ε₀ ≤ (2 + 6 * (w : ℝ)) * ε₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hε₀0.le
    nlinarith
  have hwε₀n : (w : ℝ) * (ε₀ * n) ≤ ε₁ / 6 * n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hwε₀' hn.le
  have hεn : 0 < ε₁ * n := mul_pos hε₁0 hn
  have hcn : ((n - finrank F W : ℕ) : ℝ) < ε₁ * n := by linarith
  have hfinal : ∀ X Y : Matrix (Fin n) (Fin n) F, ((X - Y).rank : ℝ) < ε₀ * n →
      ((X - Y).rank : ℝ) + 3 * ((n - finrank F W : ℕ) : ℝ) < ε * n := by
    intro X Y h
    have h₁ : (ε₀ : ℝ) * n + 3 * (w * (ε₀ * n)) = ε₁ / 2 * n := by
      rw [← hwε₀]
      ring
    have h₂ : ε₁ * n ≤ ε * n := mul_le_mul_of_nonneg_right hε₁ε hn.le
    linarith
  refine ⟨finrank F W, hmn, ?_, ?_, C₀, D₀, hCD₀, ?_, ?_, ?_⟩
  · have h₁ : ((n - finrank F W : ℕ) : ℝ) < n :=
      lt_of_lt_of_le hcn (mul_le_of_le_one_left hn.le hε₁1)
    have h₂ : n - finrank F W < n := by exact_mod_cast h₁
    omega
  · exact lt_of_lt_of_le hcn (mul_le_mul_of_nonneg_right hε₁ε hn.le)
  · intro j
    refine hf₀ (f j) fun v hv => ?_
    exact (hWmem v).1 hv j
  · have h₁ : ((A - inclusion (finrank F W) n * C₀ * projection (finrank F W) n).rank : ℝ) ≤
        ((A - C).rank : ℝ) + 3 * ((n - finrank F W : ℕ) : ℝ) := by exact_mod_cast hX A
    exact lt_of_le_of_lt h₁ (hfinal A C hAC)
  · have h₁ : ((B - inclusion (finrank F W) n * D₀ * projection (finrank F W) n).rank : ℝ) ≤
        ((B - D).rank : ℝ) + 3 * ((n - finrank F W : ℕ) : ℝ) := by exact_mod_cast hY B
    exact lt_of_le_of_lt h₁ (hfinal B D hBD)

theorem quotientsRankStableUniformly : Statements.QuotientsRankStableUniformly.{u} := by
  intro ε hε s w
  obtain ⟨δ, hδ, H⟩ := exists_close_solution_pair ε hε s w
  refine ⟨δ, hδ, fun F _ f hw n A B hc hf => ?_⟩
  obtain ⟨m, hmn, hm, hnm, C, D, hCD, hf₀, hA, hB⟩ := H F f hw n A B hc hf
  refine ⟨m, hmn, hm, hnm, C, D, hCD, hf₀, ?_, ?_⟩
  · rw [← padding_eq]
    exact hA
  · rw [← padding_eq]
    exact hB

end B0112
