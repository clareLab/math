module

public import B0053.Encoding.Size
public import B0053.Encoding.Lift

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ} {G : CycleUnion N}

def IsSum {α : Type} (C : Constraint α) : Prop :=
  ∃ p a b, C = .sum p a b

noncomputable def sumIndices (G : CycleUnion N) (τ : Table t N) :
    Finset (Fin (tableConstraints G τ).length) := by
  classical
  exact Finset.univ.filter fun k => IsSum ((tableConstraints G τ).get k)

theorem mem_sumIndices {τ : Table t N} {k : Fin (tableConstraints G τ).length} :
    k ∈ sumIndices G τ ↔ IsSum ((tableConstraints G τ).get k) := by
  classical
  simp [sumIndices]

abbrev SumSite (t : ℕ) (G : CycleUnion N) :=
  Σ τ : Table t N, {k // k ∈ sumIndices G τ}

theorem isSum_sumSite (w : SumSite t G) : IsSum ((tableConstraints G w.1).get w.2.1) :=
  mem_sumIndices.1 w.2.2

noncomputable def sumP (w : SumSite t G) : BaseVar t N × Bool :=
  (isSum_sumSite w).choose

noncomputable def sumA (w : SumSite t G) : BaseVar t N × Bool :=
  (isSum_sumSite w).choose_spec.choose

noncomputable def sumB (w : SumSite t G) : BaseVar t N × Bool :=
  (isSum_sumSite w).choose_spec.choose_spec.choose

theorem get_sumSite (w : SumSite t G) :
    (tableConstraints G w.1).get w.2.1 = .sum (sumP w) (sumA w) (sumB w) :=
  (isSum_sumSite w).choose_spec.choose_spec.choose_spec

theorem sumSite_mem_blocks (w : SumSite t G) :
    (Constraint.sum (sumP w) (sumA w) (sumB w)).clauses ∈ blocks t G := by
  rw [← get_sumSite]
  exact table_mem_blocks (List.get_mem _ _)

noncomputable def sumSiteBlock (w : SumSite t G) : Fin (blocks t G).length :=
  (exists_block (sumSite_mem_blocks w)).choose

theorem block_sumSiteBlock (w : SumSite t G) :
    block t G (sumSiteBlock w) = (Constraint.sum (sumP w) (sumA w) (sumB w)).clauses :=
  (exists_block (sumSite_mem_blocks w)).choose_spec

noncomputable def copyLit (q : Fin (blocks t G).length) (l : BaseVar t N × Bool)
    (h : l.1 ∈ blockVars (block t G q)) : Fin (numVars t G) × Bool :=
  (varIndex t G (.inl ⟨q, l.1, h⟩), l.2)

theorem unit_mem_formula {q : Fin (blocks t G).length} {l : BaseVar t N × Bool}
    (hcl : [l] ∈ block t G q) :
    [copyLit q l (mem_blockVars_of_mem hcl (List.mem_singleton_self _))] ∈ formula t G := by
  have h1 : l.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem hcl (List.mem_singleton_self _)
  have h := blockClause_mem hcl
  simp only [List.filterMap_cons, List.filterMap_nil, copyLiteral_of_mem h1, List.map_cons,
    List.map_nil] at h
  exact h

theorem pair_mem_formula {q : Fin (blocks t G).length} {l1 l2 : BaseVar t N × Bool}
    (hcl : [l1, l2] ∈ block t G q) :
    [copyLit q l1 (mem_blockVars_of_mem hcl (by simp)),
      copyLit q l2 (mem_blockVars_of_mem hcl (by simp))] ∈ formula t G := by
  have h1 : l1.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem hcl (by simp)
  have h2 : l2.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem hcl (by simp)
  have h := blockClause_mem hcl
  simp only [List.filterMap_cons, List.filterMap_nil, copyLiteral_of_mem h1,
    copyLiteral_of_mem h2, List.map_cons, List.map_nil] at h
  exact h

theorem triple_mem_formula {q : Fin (blocks t G).length} {l1 l2 l3 : BaseVar t N × Bool}
    (hcl : [l1, l2, l3] ∈ block t G q) :
    [copyLit q l1 (mem_blockVars_of_mem hcl (by simp)),
      copyLit q l2 (mem_blockVars_of_mem hcl (by simp)),
      copyLit q l3 (mem_blockVars_of_mem hcl (by simp))] ∈ formula t G := by
  have h1 : l1.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem hcl (by simp)
  have h2 : l2.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem hcl (by simp)
  have h3 : l3.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem hcl (by simp)
  have h := blockClause_mem hcl
  simp only [List.filterMap_cons, List.filterMap_nil, copyLiteral_of_mem h1,
    copyLiteral_of_mem h2, copyLiteral_of_mem h3, List.map_cons, List.map_nil] at h
  exact h

theorem mem_sumSite_clauses (w : SumSite t G) :
    [neg (sumA w), sumP w] ∈ block t G (sumSiteBlock w) ∧
      [neg (sumB w), sumP w] ∈ block t G (sumSiteBlock w) ∧
      [neg (sumA w), neg (sumB w)] ∈ block t G (sumSiteBlock w) ∧
      [neg (sumP w), sumA w, sumB w] ∈ block t G (sumSiteBlock w) := by
  rw [block_sumSiteBlock]
  simp [Constraint.clauses]

noncomputable def pLit (w : SumSite t G) : Fin (numVars t G) × Bool :=
  copyLit (sumSiteBlock w) (sumP w) (mem_blockVars_of_mem (mem_sumSite_clauses w).1 (by simp))

noncomputable def aLit (w : SumSite t G) : Fin (numVars t G) × Bool :=
  copyLit (sumSiteBlock w) (sumA w) (mem_blockVars_of_mem (mem_sumSite_clauses w).2.2.2 (by simp))

noncomputable def bLit (w : SumSite t G) : Fin (numVars t G) × Bool :=
  copyLit (sumSiteBlock w) (sumB w) (mem_blockVars_of_mem (mem_sumSite_clauses w).2.2.2 (by simp))

theorem sumSite_formula (w : SumSite t G) :
    [neg (aLit w), pLit w] ∈ formula t G ∧ [neg (bLit w), pLit w] ∈ formula t G ∧
      [neg (aLit w), neg (bLit w)] ∈ formula t G ∧
      [neg (pLit w), aLit w, bLit w] ∈ formula t G := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_sumSite_clauses w
  exact ⟨pair_mem_formula h1, pair_mem_formula h2, pair_mem_formula h3, triple_mem_formula h4⟩

noncomputable def sumSitesOf (G : CycleUnion N) (i : Fin t) (j : Fin N) : List (SumSite t G) :=
  (List.finRange N).flatMap fun v =>
    (Finset.univ : Finset {k // k ∈ sumIndices G (i, j, v)}).toList.map fun k => ⟨(i, j, v), k⟩

theorem mem_sumSitesOf (w : SumSite t G) : w ∈ sumSitesOf G w.1.1 w.1.2.1 :=
  List.mem_flatMap.2 ⟨w.1.2.2, List.mem_finRange _,
    List.mem_map.2 ⟨w.2, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩⟩

theorem card_sumIndices_le (τ : Table t N) : (sumIndices G τ).card ≤ 16384 :=
  (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans
    (length_tableConstraints_le G τ))

theorem length_sumSitesOf_le (i : Fin t) (j : Fin N) :
    (sumSitesOf G i j).length ≤ N * 16384 := by
  refine length_flatMap_finRange_le N _ 16384 fun v => ?_
  rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_coe]
  exact card_sumIndices_le _

theorem card_sumSite_le (t : ℕ) (G : CycleUnion N) :
    Fintype.card (SumSite t G) ≤ 16384 * (t * N ^ 2) := by
  rw [Fintype.card_sigma]
  calc ∑ τ : Table t N, Fintype.card {k // k ∈ sumIndices G τ}
      ≤ ∑ _τ : Table t N, 16384 := Finset.sum_le_sum fun τ _ => by
        rw [Fintype.card_coe]
        exact card_sumIndices_le τ
    _ = 16384 * (t * N ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
        ring

theorem exists_sumSite {τ : Table t N} {p a b : BaseVar t N × Bool}
    (h : Constraint.sum p a b ∈ tableConstraints G τ) :
    ∃ w : SumSite t G, w.1 = τ ∧ sumP w = p ∧ sumA w = a ∧ sumB w = b := by
  obtain ⟨k, hk⟩ := List.get_of_mem h
  have hs : k ∈ sumIndices G τ := mem_sumIndices.2 ⟨p, a, b, hk⟩
  refine ⟨⟨τ, k, hs⟩, rfl, ?_⟩
  have e := get_sumSite (G := G) ⟨τ, k, hs⟩
  rw [hk] at e
  simp only [Constraint.sum.injEq] at e
  exact ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩

end B0094
