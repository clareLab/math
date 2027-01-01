module

public import B0194.Rank.Intersection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped Classical

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

theorem IntegralRanks.denominator (h : IntegralRanks G) : RankDenominator G 1 := by
  intro m n A
  simpa using h m n A

theorem IntegralRanks.nat_rank (h : IntegralRanks G) (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    ∃ n : ℕ, vnRank A = n := by
  obtain ⟨z, hz⟩ := h.denominator.matrix A
  rw [Nat.cast_one, one_mul] at hz
  have hn : 0 ≤ (z : ℝ) := by
    rw [← hz, vnRank_eq_vnDim]
    exact vnDim_nonneg _
  have hz' : 0 ≤ z := by exact_mod_cast hn
  refine ⟨z.toNat, hz.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hz').symm

theorem exists_column_not_le (A : Matrix ι κ (MonoidAlgebra ℂ G)) (Y : InvariantSubspace ι G)
    (hy : ¬closedRange A ≤ Y) :
    ∃ B : Matrix ι Unit (MonoidAlgebra ℂ G), closedRange B ≤ closedRange A ∧
      ¬closedRange B ≤ Y := by
  have hn : ∃ j, convolveCLM A (lp.single 2 (j, 1) 1) ∉ Y.1 := by
    by_contra! h
    exact hy (Submodule.topologicalClosure_minimal _ (range_le_of_columns A Y h) Y.2.1)
  obtain ⟨j, hj⟩ := hn
  let B : Matrix ι Unit (MonoidAlgebra ℂ G) := fun i _ => A i j
  have he (k : Unit) : convolveCLM B (lp.single 2 (k, 1) 1) =
      convolveCLM A (lp.single 2 (j, 1) 1) := by
    refine lp.ext (funext fun ⟨i, g⟩ => ?_)
    rw [convolveCLM_single_one, convolveCLM_single_one]
  refine ⟨B, Submodule.topologicalClosure_minimal _
    (range_le_of_columns (inst := inferInstance) B (closedRange A) ?_) (closedRange A).2.1, ?_⟩
  · intro k
    rw [he]
    exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  · intro hb
    apply hj
    rw [← he ()]
    exact hb (Submodule.le_topologicalClosure _ ⟨_, rfl⟩)

theorem IntegralRanks.exists_submatrix_rank (h : IntegralRanks G)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (n : ℕ) (hn : (n : ℝ) ≤ vnRank A) :
    ∃ (J : Type) (_ : Fintype J) (B : Matrix ι J (MonoidAlgebra ℂ G)),
      closedRange B ≤ closedRange A ∧ Fintype.card J = n ∧ vnRank B = n := by
  induction n with
  | zero =>
    let B : Matrix ι Empty (MonoidAlgebra ℂ G) := 0
    have hr : vnRank B = 0 := by
      have h1 := vnRank_add_vnDim_ker' B
      rw [Fintype.card_eq_zero, Nat.cast_zero] at h1
      have h2 := vnDim_nonneg (convolveCLM B).ker
      have h3 : 0 ≤ vnRank B := vnDim_nonneg _
      linarith
    refine ⟨Empty, inferInstance, B, ?_, Fintype.card_eq_zero, by rw [hr, Nat.cast_zero]⟩
    exact Submodule.topologicalClosure_minimal _
      (range_le_of_columns (inst := inferInstance) B _ fun j => nomatch j) (closedRange A).2.1
  | succ n ih =>
    push_cast at hn
    obtain ⟨J, _, B, hb, hj, hr⟩ := ih (by linarith)
    have hne : ¬closedRange A ≤ closedRange B := by
      intro he
      have hh := isDimension.mono he
      rw [dim_closedRange, dim_closedRange, hr] at hh
      linarith
    obtain ⟨C, hc, hne'⟩ := exists_column_not_le A _ hne
    refine ⟨J ⊕ Unit, inferInstance, fromCols B C, by
      rw [closedRange_fromCols]; exact sup_le hb hc, by simp [hj], ?_⟩
    have hl : dim (closedRange B) < dim (closedRange B ⊔ closedRange C) := by
      by_contra! hh
      have he := eq_of_le_of_dim_le _ _ le_sup_left hh
      exact hne' (le_sup_right.trans he.ge)
    have hle := isDimension.modular (closedRange B) (closedRange C)
    have hn' : 0 ≤ dim (closedRange B ⊓ closedRange C) := vnDim_nonneg _
    have hu := vnRank_add_vnDim_ker' C
    rw [Fintype.card_unit, Nat.cast_one] at hu
    have hk := vnDim_nonneg (convolveCLM C).ker
    rw [← closedRange_fromCols, dim_closedRange, dim_closedRange, hr] at hl
    rw [← closedRange_fromCols, dim_closedRange, dim_closedRange, dim_closedRange, hr] at hle
    obtain ⟨m, hm⟩ := h.nat_rank (fromCols B C)
    have hnm : n < m := by rw [hm] at hl; exact_mod_cast hl
    have hh : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hnm
    push_cast
    linarith

theorem IntegralRanks.exists_injective (h : IntegralRanks G)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    ∃ (J : Type) (_ : Fintype J) (B : Matrix ι J (MonoidAlgebra ℂ G)),
      closedRange B = closedRange A ∧ (convolveCLM B).ker = ⊥ := by
  obtain ⟨n, hn⟩ := h.nat_rank A
  obtain ⟨J, _, B, hb, hj, hr⟩ := h.exists_submatrix_rank A n hn.ge
  refine ⟨J, inferInstance, B, eq_of_le_of_dim_le _ _ hb ?_, eq_bot_of_vnDim_eq_zero _
    (convolveCLM B).isClosed_ker (invariant_convolution_kernel B) ?_⟩
  · rw [dim_closedRange, dim_closedRange, hn, hr]
  · have he := vnRank_add_vnDim_ker' B
    rw [hj, hr] at he
    linarith

end B0194
