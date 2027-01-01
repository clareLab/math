module

public import B0177.Relation.Ring

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R] (r : SylvesterRank R)

section Blocks

variable {S : Type*} [Ring S]

theorem fromBlocks_eq_sum {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] (A : Matrix ι κ S)
    (C : Matrix ι κ' S) (B : Matrix ι' κ' S) :
    fromBlocks A C 0 B =
      fromRows (1 : Matrix ι ι S) (0 : Matrix ι' ι S) * A * fromCols (1 : Matrix κ κ S) 0 +
      fromRows (1 : Matrix ι ι S) (0 : Matrix ι' ι S) * C * fromCols (0 : Matrix κ' κ S) 1 +
      fromRows (0 : Matrix ι ι' S) (1 : Matrix ι' ι' S) * B * fromCols (0 : Matrix κ' κ S) 1 := by
  rw [fromRows_mul (1 : Matrix ι ι S), fromRows_mul (1 : Matrix ι ι S),
    fromRows_mul (0 : Matrix ι ι' S), fromRows_mul_fromCols, fromRows_mul_fromCols,
    fromRows_mul_fromCols, fromBlocks_add, fromBlocks_add]
  simp

theorem submatrix_eq_one_submatrix_mul_mul {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix ι κ S) {ι'' κ'' : Type*} (σ : ι'' → ι) (τ : κ'' → κ) :
    M.submatrix σ τ =
      (1 : Matrix ι ι S).submatrix σ id * M * (1 : Matrix κ κ S).submatrix id τ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem one_submatrix_mul_one_submatrix {ι ι' : Type} [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (σ : ι' ≃ ι) :
    (1 : Matrix ι' ι' S).submatrix σ.symm id * (1 : Matrix ι ι S).submatrix σ id = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
  · simp [Matrix.one_apply]
  · intro b _ hb
    simp [Matrix.one_apply, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem one_submatrix_mul_one_submatrix' {κ κ' : Type} [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (τ : κ' ≃ κ) :
    (1 : Matrix κ κ S).submatrix id τ * (1 : Matrix κ' κ' S).submatrix id τ.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ.symm j)]
  · simp [Matrix.one_apply]
  · intro b _ hb
    simp [Matrix.one_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Blocks

namespace RelationHom

section Semantics

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_comp_matrixGraph_sol {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : Matrix δ γ R) (φ : PPFormula R (γ ⊕ β)) (Q : Matrix β α R) (y : δ → M) (x : α → M) :
    Sum.elim y x ∈ (PPFormula.comp (matrixGraph P) (PPFormula.comp φ (matrixGraph Q))).sol M ↔
      ∃ v u, y = smulVec P v ∧ Sum.elim v u ∈ φ.sol M ∧ u = smulVec Q x := by
  simp only [mem_comp_sol, mem_matrixGraph_sol]
  constructor
  · rintro ⟨v, hv, u, hu, hx⟩
    exact ⟨v, u, hv, hu, hx⟩
  · rintro ⟨v, u, hv, hu, hx⟩
    exact ⟨v, hv, u, hu, hx⟩

theorem smulVec_fromRows_one_zero {ι ι' : Type} [Fintype ι] [DecidableEq ι] (v : ι → M) :
    smulVec (fromRows (1 : Matrix ι ι R) (0 : Matrix ι' ι R)) v = Sum.elim v 0 := by
  rw [fromRows_smulVec, one_smulVec, zero_smulVec]

theorem smulVec_fromRows_zero_one {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] (v : ι' → M) :
    smulVec (fromRows (0 : Matrix ι ι' R) (1 : Matrix ι' ι' R)) v = Sum.elim (0 : ι → M) v := by
  rw [fromRows_smulVec, one_smulVec, zero_smulVec]

theorem smulVec_fromCols_one_zero {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    (x : κ → M) (x' : κ' → M) :
    smulVec (fromCols (1 : Matrix κ κ R) (0 : Matrix κ κ' R)) (Sum.elim x x') = x := by
  rw [fromCols_smulVec, one_smulVec, zero_smulVec, add_zero]

theorem smulVec_fromCols_zero_one {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ']
    (x : κ → M) (x' : κ' → M) :
    smulVec (fromCols (0 : Matrix κ' κ R) (1 : Matrix κ' κ' R)) (Sum.elim x x') = x' := by
  rw [fromCols_smulVec, one_smulVec, zero_smulVec, zero_add]

end Semantics

theorem map_fromRows_one_zero {ι ι' : Type} [DecidableEq ι] :
    (fromRows (1 : Matrix ι ι R) (0 : Matrix ι' ι R)).map (scalar r) = fromRows 1 0 := by
  rw [fromRows_map, Matrix.map_one (scalar r) (map_zero _) (map_one _),
    Matrix.map_zero (scalar r) (map_zero _)]

theorem map_fromRows_zero_one {ι ι' : Type} [DecidableEq ι'] :
    (fromRows (0 : Matrix ι ι' R) (1 : Matrix ι' ι' R)).map (scalar r) = fromRows 0 1 := by
  rw [fromRows_map, Matrix.map_one (scalar r) (map_zero _) (map_one _),
    Matrix.map_zero (scalar r) (map_zero _)]

theorem map_fromCols_one_zero {κ κ' : Type} [DecidableEq κ] :
    (fromCols (1 : Matrix κ κ R) (0 : Matrix κ κ' R)).map (scalar r) = fromCols 1 0 := by
  rw [fromCols_map, Matrix.map_one (scalar r) (map_zero _) (map_one _),
    Matrix.map_zero (scalar r) (map_zero _)]

theorem map_fromCols_zero_one {κ κ' : Type} [DecidableEq κ'] :
    (fromCols (0 : Matrix κ' κ R) (1 : Matrix κ' κ' R)).map (scalar r) = fromCols 0 1 := by
  rw [fromCols_map, Matrix.map_one (scalar r) (map_zero _) (map_one _),
    Matrix.map_zero (scalar r) (map_zero _)]

theorem map_one_submatrix_left {ι ι'' : Type} [DecidableEq ι] (σ : ι'' → ι) :
    ((1 : Matrix ι ι R).submatrix σ _root_.id).map (scalar r) =
      (1 : Matrix ι ι (EndRing r)).submatrix σ _root_.id := by
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem map_one_submatrix_right {κ κ'' : Type} [DecidableEq κ] (τ : κ'' → κ) :
    ((1 : Matrix κ κ R).submatrix _root_.id τ).map (scalar r) =
      (1 : Matrix κ κ (EndRing r)).submatrix _root_.id τ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

def blockTriangular (F : RelationHom r κ ι) (G : RelationHom r κ' ι) (H : RelationHom r κ' ι') :
    RelationHom r (κ ⊕ κ') (ι ⊕ ι') :=
  comp r (graph r (fromRows (1 : Matrix ι ι R) (0 : Matrix ι' ι R)))
      (comp r F (graph r (fromCols (1 : Matrix κ κ R) (0 : Matrix κ κ' R)))) +
    comp r (graph r (fromRows (1 : Matrix ι ι R) (0 : Matrix ι' ι R)))
      (comp r G (graph r (fromCols (0 : Matrix κ' κ R) (1 : Matrix κ' κ' R)))) +
    comp r (graph r (fromRows (0 : Matrix ι ι' R) (1 : Matrix ι' ι' R)))
      (comp r H (graph r (fromCols (0 : Matrix κ' κ R) (1 : Matrix κ' κ' R))))

theorem rank_blockTriangular_ge (F : RelationHom r κ ι) (G : RelationHom r κ' ι)
    (H : RelationHom r κ' ι') : rank r F + rank r H ≤ rank r (blockTriangular r F G H) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r F
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r G
  obtain ⟨χ, hχ, rfl⟩ := exists_mk r H
  simp only [blockTriangular, graph, comp_mk, add_mk, rank_mk]
  rw [dim_eq_zeroFiber_add_proj r (out _)]
  have hχ' : Admitted r (restrictDom χ (dom ψ)) := by
    refine admitted_of_implies r hχ (inf_implies_left χ _) (le_antisymm (dim_le_card r _) ?_)
    have h1 := dim_inf_ge r (dom χ) (dom ψ)
    rw [hχ.1, hψ.1] at h1
    have h2 : ((dom χ).inf (dom ψ)).Implies (dom (restrictDom χ (dom ψ))) := by
      intro M _ _ x hx
      rw [mem_inf_sol, mem_dom_sol] at hx
      obtain ⟨⟨c, hc⟩, hd⟩ := hx
      exact (mem_dom_sol _ x).2 ⟨c, (mem_restrictDom_sol χ _ c x).2 ⟨hc, hd⟩⟩
    have h3 := dim_le_of_implies r h2
    linarith
  rw [← dim_out_eq_of_implies r hχ hχ' (inf_implies_left χ _)]
  refine add_le_add (dim_le_of_implies r fun M _ _ a ha => ?_)
    (dim_le_of_implies r fun M _ _ c hc => ?_)
  · rw [mem_out_sol] at ha
    obtain ⟨x₁, hx₁⟩ := ha
    rw [mem_zeroFiber_sol, mem_out_sol]
    refine ⟨Sum.elim x₁ 0, (mem_add_sol _ _ _ _).2 ⟨Sum.elim a 0, 0, (mem_add_sol _ _ _ _).2
      ⟨Sum.elim a 0, 0, (mem_comp_matrixGraph_sol _ _ _ _ _).2 ⟨a, x₁, ?_, hx₁, ?_⟩,
        (mem_comp_matrixGraph_sol _ _ _ _ _).2 ⟨0, 0, ?_, ?_, ?_⟩, add_zero _⟩,
      (mem_comp_matrixGraph_sol _ _ _ _ _).2 ⟨0, 0, ?_, ?_, ?_⟩, add_zero _⟩⟩
    · rw [smulVec_fromRows_one_zero]
    · rw [smulVec_fromCols_one_zero]
    · rw [smulVec_zero]
    · rw [Sum.elim_zero_zero]
      exact zero_mem_sol ψ
    · rw [smulVec_fromCols_zero_one]
    · rw [smulVec_zero]
    · rw [Sum.elim_zero_zero]
      exact zero_mem_sol χ
    · rw [smulVec_fromCols_zero_one]
  · rw [mem_out_sol] at hc
    obtain ⟨x₂, hx₂⟩ := hc
    rw [mem_restrictDom_sol, mem_dom_sol] at hx₂
    obtain ⟨hc, b, hb⟩ := hx₂
    rw [mem_proj_sol]
    refine ⟨b, (mem_out_sol _ _).2 ⟨Sum.elim (0 : κ → M) x₂, (mem_add_sol _ _ _ _).2 ⟨Sum.elim b 0,
      Sum.elim (0 : ι → M) c, (mem_add_sol _ _ _ _).2 ⟨0, Sum.elim b 0,
        (mem_comp_matrixGraph_sol _ _ _ _ _).2 ⟨0, 0, ?_, ?_, ?_⟩,
        (mem_comp_matrixGraph_sol _ _ _ _ _).2 ⟨b, x₂, ?_, hb, ?_⟩, zero_add _⟩,
      (mem_comp_matrixGraph_sol _ _ _ _ _).2 ⟨c, x₂, ?_, hc, ?_⟩, ?_⟩⟩⟩
    · rw [smulVec_zero]
    · rw [Sum.elim_zero_zero]
      exact zero_mem_sol φ
    · rw [smulVec_fromCols_one_zero]
    · rw [smulVec_fromRows_one_zero]
    · rw [smulVec_fromCols_zero_one]
    · rw [smulVec_fromRows_zero_one]
    · rw [smulVec_fromCols_zero_one]
    · rw [sumElim_add_sumElim, add_zero, zero_add]

theorem rank_blockTriangular_zero_le (F : RelationHom r κ ι) (H : RelationHom r κ' ι') :
    rank r (blockTriangular r F 0 H) ≤ rank r F + rank r H := by
  rw [blockTriangular, zero_comp, comp_zero, add_zero]
  refine (rank_add_le r _ _).trans (add_le_add ?_ ?_)
  · exact (rank_comp_le_right r _ _).trans (rank_comp_le_left r _ _)
  · exact (rank_comp_le_right r _ _).trans (rank_comp_le_left r _ _)

theorem assemble_fromBlocks (A : Matrix ι κ (EndRing r)) (C : Matrix ι κ' (EndRing r))
    (B : Matrix ι' κ' (EndRing r)) :
    assemble r (fromBlocks A C 0 B) =
      blockTriangular r (assemble r A) (assemble r C) (assemble r B) := by
  rw [fromBlocks_eq_sum, ← map_fromRows_one_zero, ← map_fromRows_zero_one,
    ← map_fromCols_one_zero,
    ← map_fromCols_zero_one, assemble_add, assemble_add, assemble_mul_map, assemble_mul_map,
    assemble_mul_map, blockTriangular]

theorem rank_assemble_submatrix (M : Matrix ι κ (EndRing r)) (σ : ι' ≃ ι) (τ : κ' ≃ κ) :
    rank r (assemble r (M.submatrix σ τ)) = rank r (assemble r M) := by
  rw [submatrix_eq_one_submatrix_mul_mul, ← map_one_submatrix_left, ← map_one_submatrix_right,
    assemble_mul_map]
  exact rank_comp_graph_of_inverse r _ _ ((1 : Matrix ι' ι' R).submatrix σ.symm id) _
    ((1 : Matrix κ' κ' R).submatrix id τ.symm) (one_submatrix_mul_one_submatrix σ)
    (one_submatrix_mul_one_submatrix' τ)

end RelationHom

open RelationHom

def endRank : SylvesterRank (EndRing r) where
  rank X := RelationHom.rank r (assemble r X)
  rank_nonneg X := rank_nonneg r _
  rank_zero m n := by rw [assemble_zero, RelationHom.rank_zero]
  rank_one := by
    rw [← Matrix.map_one (scalar r) (map_zero _) (map_one _), assemble_map, rank_graph,
      r.rankOn_fin, r.rank_one]
  rank_mul_le_left A B := by
    rw [assemble_mul]
    exact rank_comp_le_left r _ _
  rank_mul_le_right A B := by
    rw [assemble_mul]
    exact rank_comp_le_right r _ _
  rank_directSum A B := by
    rw [directSum, rank_assemble_submatrix, assemble_fromBlocks, assemble_zero]
    exact le_antisymm (rank_blockTriangular_zero_le r _ _) (rank_blockTriangular_ge r _ _ _)
  le_rank_upperTriangular A C B := by
    rw [upperTriangular, rank_assemble_submatrix, assemble_fromBlocks]
    exact rank_blockTriangular_ge r _ _ _

theorem endRank_rank {m n : ℕ} (X : RM (EndRing r) m n) :
    (endRank r).rank X = RelationHom.rank r (assemble r X) := rfl

theorem endRank_inducedBy : r.InducedBy (scalar r) (endRank r) := by
  intro m n A
  rw [endRank_rank, assemble_map, rank_graph, r.rankOn_fin]

theorem endRank_isFaithful : (endRank r).IsFaithful := by
  intro m n A hA
  ext i j
  have h := entry_eq r A i j
  have h1 : RelationHom.rank r (A i j) ≤ 0 := by
    rw [h, ← hA]
    exact (rank_comp_le_right r _ _).trans (rank_comp_le_left r _ _)
  exact eq_zero_of_rank_eq_zero r (le_antisymm h1 (rank_nonneg r _))

end B0177
