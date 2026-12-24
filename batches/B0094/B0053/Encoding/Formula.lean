module

public import B0053.Encoding.Blocks
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0053

open scoped Classical

variable {t N : ℕ} {G : CycleUnion N}

theorem block_mem (q : Fin (blocks t G).length) : block t G q ∈ blocks t G :=
  List.get_mem _ _

theorem exists_block {K : Block t N} (hK : K ∈ blocks t G) : ∃ q, block t G q = K :=
  List.get_of_mem hK

theorem mem_blockVars_of_mem {q : Fin (blocks t G).length} {cl : List (BaseVar t N × Bool)}
    (hcl : cl ∈ block t G q) {l : BaseVar t N × Bool} (hl : l ∈ cl) :
    l.1 ∈ blockVars (block t G q) :=
  mem_blockVars.2 ⟨cl, hcl, l, hl, rfl⟩

theorem copyLiteral_of_mem {q : Fin (blocks t G).length} {l : BaseVar t N × Bool}
    (h : l.1 ∈ blockVars (block t G q)) : copyLiteral q l = some (.inl ⟨q, l.1, h⟩, l.2) := by
  unfold copyLiteral
  simp [h]

theorem copyLiteral_of_not_mem {q : Fin (blocks t G).length} {l : BaseVar t N × Bool}
    (h : l.1 ∉ blockVars (block t G q)) : copyLiteral q l = none := by
  unfold copyLiteral
  simp [h]

theorem mem_filterMap_copy {q : Fin (blocks t G).length} {cl : List (BaseVar t N × Bool)}
    {y : Var t G × Bool} :
    y ∈ cl.filterMap (copyLiteral q) ↔
      ∃ l ∈ cl, ∃ h : l.1 ∈ blockVars (block t G q), y = (.inl ⟨q, l.1, h⟩, l.2) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hy⟩
    by_cases h : l.1 ∈ blockVars (block t G q)
    · rw [copyLiteral_of_mem h] at hy
      exact ⟨l, hl, h, (Option.some.inj hy).symm⟩
    · rw [copyLiteral_of_not_mem h] at hy
      cases hy
  · rintro ⟨l, hl, h, rfl⟩
    exact ⟨l, hl, copyLiteral_of_mem h⟩

theorem blockClause_mem {q : Fin (blocks t G).length} {cl : List (BaseVar t N × Bool)}
    (hcl : cl ∈ block t G q) :
    (cl.filterMap (copyLiteral q)).map (fun l => (varIndex t G l.1, l.2)) ∈ formula t G :=
  List.mem_map.2 ⟨_, List.mem_append.2 (Or.inl (List.mem_flatMap.2
    ⟨q, List.mem_finRange _, List.mem_map.2 ⟨cl, hcl, rfl⟩⟩)), rfl⟩

theorem equivalenceClause_mem (x : Copy t G) {cl : List (Var t G × Bool)}
    (hcl : cl ∈ equivalenceClauses x) :
    cl.map (fun l => (varIndex t G l.1, l.2)) ∈ formula t G :=
  List.mem_map.2 ⟨cl, List.mem_append.2 (Or.inr (List.mem_flatMap.2
    ⟨x, Finset.mem_toList.2 (Finset.mem_univ _), hcl⟩)), rfl⟩

theorem mem_formula {c : Clause (numVars t G)} (hc : c ∈ formula t G) :
    (∃ q : Fin (blocks t G).length, ∃ cl ∈ block t G q,
      c = (cl.filterMap (copyLiteral q)).map (fun l => (varIndex t G l.1, l.2))) ∨
    ∃ x : Copy t G, ∃ cl ∈ equivalenceClauses x, c = cl.map (fun l => (varIndex t G l.1, l.2)) := by
  simp only [formula, List.mem_map, List.mem_append, blockClauses, connectorClauses,
    List.mem_flatMap, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_univ] at hc
  rcases hc with ⟨cl', ⟨q, cl, hcl, rfl⟩ | ⟨x, hx⟩, rfl⟩
  · exact Or.inl ⟨q, cl, hcl, rfl⟩
  · exact Or.inr ⟨x, cl', hx, rfl⟩

theorem width_le_three (t : ℕ) (G : CycleUnion N) : WidthAtMost (formula t G) 3 := by
  intro c hc
  rcases mem_formula hc with ⟨q, cl, hcl, rfl⟩ | ⟨x, cl, hcl, rfl⟩
  · rw [List.length_map]
    exact (List.length_filterMap_le _ _).trans
      ((blocks_bounded (block_mem q)).width_le cl hcl)
  · rw [List.length_map]
    simp only [equivalenceClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;> simp

theorem varCount_append (L L' : List (List (Var t G × Bool))) (v : Var t G) :
    varCount (L ++ L') v = varCount L v + varCount L' v := by
  simp [varCount]

theorem varCount_flatMap {α : Type*} (L : List α) (f : α → List (List (Var t G × Bool)))
    (v : Var t G) : varCount (L.flatMap f) v = (L.map fun a => varCount (f a) v).sum := by
  induction L with
  | nil => simp [varCount]
  | cons a L ih => simp [List.flatMap_cons, varCount_append, ih]

theorem occurrences_formula (x : Fin (numVars t G)) :
    occurrences (formula t G) x =
      varCount (blockClauses t G ++ connectorClauses t G) ((varIndex t G).symm x) := by
  simp only [occurrences, formula, varCount, List.map_map]
  congr 1
  refine List.map_congr_left fun cl _ => ?_
  simp only [Function.comp_apply, List.countP_map]
  refine List.countP_congr fun l _ => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact (Equiv.eq_symm_apply _).symm

theorem countP_copy_self (q : Fin (blocks t G).length) (c : BaseVar t N)
    (h : c ∈ blockVars (block t G q)) (cl : List (BaseVar t N × Bool)) :
    (cl.filterMap (copyLiteral q)).countP (fun l => decide (l.1 = .inl ⟨q, c, h⟩)) =
      cl.countP (fun l => decide (l.1 = c)) := by
  induction cl with
  | nil => simp
  | cons l cl ih =>
    by_cases hl : l.1 ∈ blockVars (block t G q)
    · rw [List.filterMap_cons, copyLiteral_of_mem hl]
      simp only [List.countP_cons, ih]
      congr 1
      simp
    · rw [List.filterMap_cons, copyLiteral_of_not_mem hl]
      simp only [List.countP_cons, ih]
      have hne : l.1 ≠ c := fun e => hl (e ▸ h)
      simp [hne]

theorem countP_copy_ne {q q' : Fin (blocks t G).length} (hq : q ≠ q') (c : BaseVar t N)
    (h : c ∈ blockVars (block t G q')) (cl : List (BaseVar t N × Bool)) :
    (cl.filterMap (copyLiteral q)).countP (fun l => decide (l.1 = .inl ⟨q', c, h⟩)) = 0 := by
  rw [List.countP_eq_zero]
  intro y hy
  obtain ⟨l, -, hl, rfl⟩ := mem_filterMap_copy.1 hy
  simp only [decide_eq_true_eq, Sum.inl.injEq, Sigma.mk.injEq]
  exact fun e => hq e.1

theorem countP_copy_inr (q : Fin (blocks t G).length) (w : Copy t G ⊕ UsedVar t G)
    (cl : List (BaseVar t N × Bool)) :
    (cl.filterMap (copyLiteral q)).countP (fun l => decide (l.1 = .inr w)) = 0 := by
  rw [List.countP_eq_zero]
  intro y hy
  obtain ⟨l, -, hl, rfl⟩ := mem_filterMap_copy.1 hy
  simp

theorem varCount_blockClauses_inl (u : Copy t G) :
    varCount (blockClauses t G) (.inl u) = varCount (block t G u.1) u.2.1 := by
  obtain ⟨q', c, h⟩ := u
  unfold blockClauses
  rw [varCount_flatMap, ← Fin.sum_univ_def, Finset.sum_eq_single q']
  · simp only [varCount, List.map_map]
    congr 1
    refine List.map_congr_left fun cl _ => ?_
    simp only [Function.comp_apply]
    exact countP_copy_self q' c h cl
  · intro q _ hq
    simp only [varCount, List.map_map]
    refine List.sum_eq_zero fun m hm => ?_
    obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hm
    exact countP_copy_ne hq c h cl
  · simp

theorem varCount_blockClauses_inr (w : Copy t G ⊕ UsedVar t G) :
    varCount (blockClauses t G) (.inr w) = 0 := by
  unfold blockClauses
  rw [varCount_flatMap]
  refine List.sum_eq_zero fun m hm => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
  simp only [varCount, List.map_map]
  refine List.sum_eq_zero fun m hm => ?_
  obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hm
  exact countP_copy_inr q w cl

theorem varCount_equivalenceClauses (x : Copy t G) (v : Var t G) :
    varCount (equivalenceClauses x) v = 2 * (if previous x = v then 1 else 0) +
      2 * (if (.inl x : Var t G) = v then 1 else 0) +
        2 * (if (.inr (.inl x) : Var t G) = v then 1 else 0) := by
  simp only [varCount, equivalenceClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split_ifs <;> omega

theorem previous_isRight (x : Copy t G) : ∃ w, previous x = .inr w := by
  unfold previous
  split_ifs <;> exact ⟨_, rfl⟩

theorem base_previous (x : Copy t G) : (previous x).base = x.2.1 := by
  unfold previous
  split_ifs <;> rfl

theorem previous_eq_inl {x : Copy t G} (h : (before x).Nonempty) :
    previous x = .inr (.inl ⟨(before x).max' h, x.2.1,
      (mem_before.1 ((before x).max'_mem h)).2⟩) := by
  unfold previous
  simp [h]

theorem previous_eq_inr {x : Copy t G} (h : ¬ (before x).Nonempty) :
    previous x = .inr (.inr ⟨x.2.1, mem_allVars x⟩) := by
  unfold previous
  simp [h]

theorem previous_inj_of_lt {x y : Copy t G} (hr : x.2.1 = y.2.1) (hlt : x.1 < y.1) :
    previous x ≠ previous y := by
  have hm : x.1 ∈ before y := mem_before.2 ⟨hlt, hr ▸ x.2.2⟩
  have hb : (before y).Nonempty := ⟨_, hm⟩
  have hle : x.1 ≤ (before y).max' hb := (before y).le_max' _ hm
  intro e
  rw [previous_eq_inl hb] at e
  by_cases ha : (before x).Nonempty
  · rw [previous_eq_inl ha] at e
    simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at e
    have h1 := (mem_before.1 ((before x).max'_mem ha)).1
    rw [e.1] at h1
    exact absurd (lt_of_lt_of_le h1 hle) (lt_irrefl _)
  · rw [previous_eq_inr ha] at e
    cases e

theorem previous_injective : Function.Injective (previous : Copy t G → Var t G) := by
  intro x y e
  have hr : x.2.1 = y.2.1 := by rw [← base_previous x, ← base_previous y, e]
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hlt
  · exact absurd e (previous_inj_of_lt hr hlt)
  · obtain ⟨q, c, h⟩ := x
    obtain ⟨q', c', h'⟩ := y
    simp only at hr heq
    subst heq
    subst hr
    rfl
  · exact absurd e.symm (previous_inj_of_lt hr.symm hlt)

theorem varCount_connectorClauses (v : Var t G) :
    varCount (connectorClauses t G) v =
      2 * (∑ x : Copy t G, if previous x = v then 1 else 0) +
        2 * (∑ x : Copy t G, if (.inl x : Var t G) = v then 1 else 0) +
          2 * (∑ x : Copy t G, if (.inr (.inl x) : Var t G) = v then 1 else 0) := by
  unfold connectorClauses
  rw [varCount_flatMap, Finset.sum_map_toList]
  simp only [varCount_equivalenceClauses, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem sum_previous_le (v : Var t G) :
    ∑ x : Copy t G, (if previous x = v then 1 else 0) ≤ 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  exact Finset.card_le_one.2 fun x hx y hy =>
    previous_injective ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)

theorem occurrences_le_five (t : ℕ) (G : CycleUnion N) : OccurrencesAtMost (formula t G) 5 := by
  intro x
  rw [occurrences_formula, varCount_append, varCount_connectorClauses]
  have hp := sum_previous_le (t := t) (G := G) ((varIndex t G).symm x)
  generalize (varIndex t G).symm x = v at hp ⊢
  rcases v with u | u | r
  · rw [varCount_blockClauses_inl]
    have hb := (blocks_bounded (block_mem u.1)).count_le u.2.1
    have h0 : ∑ x : Copy t G, (if previous x = .inl u then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      obtain ⟨w, hw⟩ := previous_isRight x
      simp [hw]
    have h1 : ∑ x : Copy t G, (if (.inl x : Var t G) = .inl u then 1 else 0) = 1 := by
      simp
    have h2 : ∑ x : Copy t G, (if (.inr (.inl x) : Var t G) = .inl u then 1 else 0) = 0 := by
      simp
    omega
  · rw [varCount_blockClauses_inr]
    have h1 : ∑ x : Copy t G, (if (.inl x : Var t G) = .inr (.inl u) then 1 else 0) = 0 := by
      simp
    have h2 : ∑ x : Copy t G,
        (if (.inr (.inl x) : Var t G) = .inr (.inl u) then 1 else 0) = 1 := by
      simp
    omega
  · rw [varCount_blockClauses_inr]
    have h1 : ∑ x : Copy t G, (if (.inl x : Var t G) = .inr (.inr r) then 1 else 0) = 0 := by
      simp
    have h2 : ∑ x : Copy t G,
        (if (.inr (.inl x) : Var t G) = .inr (.inr r) then 1 else 0) = 0 := by
      simp
    omega

end B0053
