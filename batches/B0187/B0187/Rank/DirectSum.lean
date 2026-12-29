module

public import B0187.Rank.Approximation

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

variable {k : Type*} [Field k] {m : ℕ}

theorem directSum_sub (A B C D : Matrix (Fin m) (Fin m) k) :
    directSum A B - directSum C D = directSum (A - C) (B - D) := by
  ext i j
  simp only [directSum, Matrix.sub_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

theorem directSum_smul (c : k) (A B : Matrix (Fin m) (Fin m) k) :
    c • directSum A B = directSum (c • A) (c • B) := by
  ext i j
  simp only [directSum, Matrix.smul_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

theorem directSum_mul (A B C D : Matrix (Fin m) (Fin m) k) :
    directSum A B * directSum C D = directSum (A * C) (B * D) := by
  simp [directSum, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

theorem rank_directSum (A B : Matrix (Fin m) (Fin m) k) :
    (directSum A B).rank = A.rank + B.rank := by
  rw [directSum, Matrix.rank_submatrix, rank_fromBlocks_zero]

variable {n : ℕ → ℕ} {ω : Ultrafilter ℕ}
  {M N : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}

theorem expandedRank_directSum (i : ℕ) :
    expandedRank (n := fun j => n j + n j) (fun j => directSum (M j) (N j)) i =
      (expandedRank M i + expandedRank N i) / 2 := by
  simp only [expandedRank, rank_directSum, Nat.cast_add]
  rw [← add_div, div_div, mul_two]

theorem isNegligible_directSum_iff :
    IsNegligible ω (n := fun j => n j + n j) (fun j => directSum (M j) (N j)) ↔
      IsNegligible ω M ∧ IsNegligible ω N := by
  simp only [IsNegligible, funext (expandedRank_directSum (M := M) (N := N))]
  constructor
  · intro h
    have h' := h.mul_const 2
    simp only [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), zero_mul] at h'
    exact ⟨squeeze_zero (expandedRank_nonneg _) (fun i =>
      le_add_of_nonneg_right (expandedRank_nonneg N i)) h',
      squeeze_zero (expandedRank_nonneg _) (fun i =>
        le_add_of_nonneg_left (expandedRank_nonneg M i)) h'⟩
  · rintro ⟨h, h'⟩
    simpa using (h.add h').div_const 2

theorem scalar_negligible_iff (hn : ∀ i, 0 < n i) (c : k) :
    (IsNegligible ω (k := k) (n := n) fun _ => c • 1) ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    have h1 : expandedRank (n := n) (k := k) (fun _ => c • 1) = fun _ => 1 := by
      funext i
      rw [expandedRank, Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero hc), Matrix.rank_one, Fintype.card_fin,
        div_self (by exact_mod_cast (hn i).ne')]
    rw [IsNegligible, h1] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · rintro rfl
    simpa using (isNegligible_zero (k := k) (ω := ω) (n := n))

end

end B0187
