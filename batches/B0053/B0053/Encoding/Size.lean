module

public import B0053.Encoding.Formula

@[expose] public section

namespace B0053

variable {t N : ℕ} {G : CycleUnion N}

theorem length_selectorBlocks_le (G : CycleUnion N) (τ : Table t N) :
    (selectorBlocks G τ).length ≤ 1458 := by
  have hR : (flagZeroRows G τ).length ≤ 729 := by
    refine (List.length_filter_le _ _).trans ?_
    simp only [rowList, Finset.length_toList]
    exact card_rows_le G τ
  have h := length_flatMap_le (flagZeroRows G τ) (fun σ =>
    [[(BaseVar.select τ σ, false), (BaseVar.flag τ.1.castSucc τ.2.2, false)]] ::
      if τ.1.val = 0 then [[[(BaseVar.select τ σ, false)]]] else []) 2 (fun σ _ => by
        split_ifs <;> simp)
  unfold selectorBlocks
  omega

theorem length_tableBlocks_le (G : CycleUnion N) (τ : Table t N) :
    (tableBlocks G τ).length ≤ 17842 := by
  have h1 := length_tableConstraints_le G τ
  have h2 := length_selectorBlocks_le G τ
  simp only [tableBlocks, List.length_append, List.length_map]
  omega

theorem length_blocks_le (t : ℕ) (G : CycleUnion N) (ht : 1 ≤ t) :
    (blocks t G).length ≤ 17846 * (t * N ^ 2) := by
  have hN : 1 ≤ N := G.pos
  have hu : ((unitConstraints t G).map Constraint.clauses).length = N + 1 := by
    simp [unitConstraints]
  have he : ((List.finRange t).flatMap fun i => (List.finRange N).flatMap fun j =>
      (List.finRange (2 * N)).map fun e => edgeBlock (t := t) (N := N) i j e).length ≤
      t * (N * (2 * N * 1)) :=
    length_flatMap_finRange_le t _ _ fun i => length_flatMap_finRange_le N _ _ fun j => by simp
  have ht' : ((List.finRange t).flatMap fun i => (List.finRange N).flatMap fun j =>
      (List.finRange N).flatMap fun v => tableBlocks G (i, j, v)).length ≤
      t * (N * (N * 17842)) := length_flatMap_finRange_le t _ _ fun i =>
    length_flatMap_finRange_le N _ (N * 17842) fun j =>
      length_flatMap_finRange_le N (fun v => tableBlocks G (i, j, v)) 17842 fun v =>
        length_tableBlocks_le G (i, j, v)
  have e1 : t * (N * (2 * N * 1)) = 2 * (t * N ^ 2) := by ring
  have e2 : t * (N * (N * 17842)) = 17842 * (t * N ^ 2) := by ring
  have hNX : N ≤ t * N ^ 2 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ ht)
  unfold blocks
  simp only [List.length_append]
  omega

theorem card_copy (t : ℕ) (G : CycleUnion N) :
    Fintype.card (Copy t G) = ∑ q, (blockVars (block t G q)).card := by
  simp [Copy]

theorem card_copy_le (t : ℕ) (G : CycleUnion N) :
    Fintype.card (Copy t G) ≤ 3 * (blocks t G).length := by
  rw [card_copy]
  calc ∑ q, (blockVars (block t G q)).card ≤ ∑ _q : Fin (blocks t G).length, 3 :=
        Finset.sum_le_sum fun q _ => (blocks_bounded (block_mem q)).card_le
    _ = 3 * (blocks t G).length := by simp [mul_comm]

theorem card_usedVar_le_copy (t : ℕ) (G : CycleUnion N) :
    Fintype.card (UsedVar t G) ≤ Fintype.card (Copy t G) := by
  classical
  rw [card_copy, Fintype.card_coe]
  unfold allVars
  exact Finset.card_biUnion_le

theorem root_mem_allVars (τ : Table t N) :
    BaseVar.node τ none (rowList G τ) ∈ allVars t G := by
  classical
  have hK : [[(BaseVar.node τ none (rowList G τ), true)]] ∈ blocks t G :=
    table_mem_blocks (τ := τ) (C := .clause [(BaseVar.node τ none (rowList G τ), true)])
      (by unfold tableConstraints; exact List.mem_cons_self)
  obtain ⟨q, hq⟩ := exists_block hK
  unfold allVars
  refine Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, mem_blockVars.2
    ⟨[(BaseVar.node τ none (rowList G τ), true)], ?_, (BaseVar.node τ none (rowList G τ), true),
      List.mem_singleton_self _, rfl⟩⟩
  rw [hq]
  exact List.mem_singleton_self _

theorem le_card_usedVar (t : ℕ) (G : CycleUnion N) :
    t * N ^ 2 ≤ Fintype.card (UsedVar t G) := by
  classical
  rw [Fintype.card_coe]
  have hinj : Function.Injective fun τ : Table t N => BaseVar.node τ none (rowList G τ) := by
    intro τ τ' h
    simp only [BaseVar.node.injEq] at h
    exact h.1
  have hsub : (Finset.univ : Finset (Table t N)).image
      (fun τ => BaseVar.node τ none (rowList G τ)) ⊆ allVars t G := by
    intro c hc
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hc
    exact root_mem_allVars τ
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have e : t * N ^ 2 = t * (N * N) := by ring
  omega

theorem numVars_eq (t : ℕ) (G : CycleUnion N) :
    numVars t G = Fintype.card (Copy t G) + (Fintype.card (Copy t G) +
      Fintype.card (UsedVar t G)) := by
  simp [numVars, Var]

theorem length_blockClauses_le (t : ℕ) (G : CycleUnion N) :
    (blockClauses t G).length ≤ 4 * (blocks t G).length := by
  unfold blockClauses
  have h := length_flatMap_finRange_le (blocks t G).length (fun q =>
    (block t G q).map fun cl => cl.filterMap (copyLiteral q)) 4 fun q => by
      rw [List.length_map]
      exact (blocks_bounded (block_mem q)).length_le
  omega

theorem length_connectorClauses (t : ℕ) (G : CycleUnion N) :
    (connectorClauses t G).length = 3 * Fintype.card (Copy t G) := by
  unfold connectorClauses
  rw [List.length_flatMap]
  simp [equivalenceClauses, mul_comm]

theorem numVars_bounds (t : ℕ) (G : CycleUnion N) (ht : 1 ≤ t) :
    t * N ^ 2 ≤ numVars t G ∧ numVars t G ≤ 2 ^ 18 * (t * N ^ 2) := by
  have h1 := le_card_usedVar t G
  have h2 := card_usedVar_le_copy t G
  have h3 := card_copy_le t G
  have h4 := length_blocks_le t G ht
  rw [numVars_eq]
  constructor <;> omega

theorem length_formula_bounds (t : ℕ) (G : CycleUnion N) (ht : 1 ≤ t) :
    t * N ^ 2 ≤ (formula t G).length ∧ (formula t G).length ≤ 2 ^ 18 * (t * N ^ 2) := by
  have h1 := le_card_usedVar t G
  have h2 := card_usedVar_le_copy t G
  have h3 := card_copy_le t G
  have h4 := length_blocks_le t G ht
  have h5 := length_blockClauses_le t G
  have h6 := length_connectorClauses t G
  simp only [formula, List.length_map, List.length_append]
  constructor <;> omega

end B0053
