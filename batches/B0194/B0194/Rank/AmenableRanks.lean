module

public import B0194.Rank.AmenableKernel
public import B0194.Rank.IntegralCenter

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped Classical

variable {G : Type*} [Group G] [NoZeroDivisors (MonoidAlgebra ℂ G)]

theorem IsAmenable.dim_projected_line (h : IsAmenable G) {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ G) m 1) (B : Mat (MonoidAlgebra ℂ G) m n) :
    dim (projectedKernel A B) = 0 ∨ dim (projectedKernel A B) = 1 := by
  let X := projectedKernel A B
  have hn : 0 ≤ dim X := vnDim_nonneg _
  rcases hn.eq_or_lt with he | hp
  · exact Or.inl he.symm
  right
  obtain ⟨x, hx, hx', hf⟩ := h.exists_finite_support A B hp
  obtain ⟨c, hc⟩ := exists_column x hf
  have hne : c 0 ≠ 0 := by
    intro hz
    apply hx'
    refine lp.ext (funext fun ⟨i, g⟩ => ?_)
    rw [← hc, Subsingleton.elim i 0, hz]
    rfl
  let M : Mat (MonoidAlgebra ℂ G) 1 1 := fun _ _ => c 0
  have hl : closedRange M ≤ X := by
    refine Submodule.topologicalClosure_minimal _
      (range_le_of_columns (inst := inferInstance) M X ?_) X.2.1
    intro j
    have he : convolveCLM M (lp.single 2 (j, 1) 1) = x := by
      refine lp.ext (funext fun ⟨i, g⟩ => ?_)
      rw [convolveCLM_single_one, ← hc, Subsingleton.elim i 0]
    rwa [he]
  have hr := isDimension.mono hl
  have hu := vnDim_mono (show X.1 ≤ ⊤ from le_top)
  rw [vnDim_top, Fintype.card_fin, Nat.cast_one] at hu
  rw [dim_closedRange, show vnRank M = 1 from h.scalar_rank hne] at hr
  exact le_antisymm hu hr

theorem IsAmenable.integralRanks (h : IsAmenable G) : IntegralRanks G := by
  intro m n
  induction n with
  | zero =>
    intro A
    refine ⟨0, ?_⟩
    have hn := vnRank_add_vnDim_ker A
    rw [Nat.cast_zero] at hn
    have hl := vnDim_nonneg (convolveCLM A).ker
    have hu : 0 ≤ vnRank A := vnDim_nonneg _
    rw [Int.cast_zero]
    linarith
  | succ n ih =>
    intro M
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      (Equiv.sumComm (Fin 1) (Fin n)).trans finSumFinEquiv
    let A : Mat (MonoidAlgebra ℂ G) m 1 := fun i j => M i (e (Sum.inl j))
    let B : Mat (MonoidAlgebra ℂ G) m n := fun i j => M i (e (Sum.inr j))
    have hr : vnRank (fromCols A B) = vnRank M := by
      have he : fromCols A B = M.submatrix (Equiv.refl _) e := by
        refine Matrix.ext fun i j => ?_
        cases j <;> rfl
      rw [he, vnRank_submatrix_equiv]
    obtain ⟨z, hz⟩ := ih B
    have hd := dim_projectedKernel A B
    rw [SylvesterRank.ppLength, rankOf_vnRankSylvester, rankOf_vnRankSylvester,
      hr, hz, Fintype.card_fin, Nat.cast_one] at hd
    rcases h.dim_projected_line A B with h0 | h1
    · exact ⟨z + 1, by push_cast; linarith⟩
    · exact ⟨z, by linarith⟩

omit [NoZeroDivisors (MonoidAlgebra ℂ G)] in
theorem integralRanks_of_amenable_indicable (h : IsAmenable G) (hi : LocallyIndicable G) :
    IntegralRanks G := by
  have : UniqueProds G := hi.uniqueProds
  exact h.integralRanks

end B0194
