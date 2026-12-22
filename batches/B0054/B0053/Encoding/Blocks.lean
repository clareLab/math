module

public import B0053.Encoding.Defs
public import B0053.Encoding.Base

@[expose] public section

namespace B0053

open scoped Classical

variable {t N : ℕ}

def varCount {α : Type*} [DecidableEq α] (L : List (List (α × Bool))) (v : α) : ℕ :=
  (L.map fun cl => cl.countP fun l => decide (l.1 = v)).sum

structure BoundedBlock (K : Block t N) : Prop where
  length_le : K.length ≤ 4
  width_le : ∀ cl ∈ K, cl.length ≤ 3
  card_le : (blockVars K).card ≤ 3
  count_le : ∀ c, varCount K c ≤ 3

theorem mem_blockVars {K : Block t N} {c : BaseVar t N} :
    c ∈ blockVars K ↔ ∃ cl ∈ K, ∃ l ∈ cl, l.1 = c := by
  unfold blockVars
  simp only [List.mem_toFinset, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨l, ⟨cl, hcl, hl⟩, rfl⟩
    exact ⟨cl, hcl, l, hl, rfl⟩
  · rintro ⟨cl, hcl, l, hl, rfl⟩
    exact ⟨l, ⟨cl, hcl, hl⟩, rfl⟩

theorem card_blockVars_le {K : Block t N} {s : Finset (BaseVar t N)} (hs : s.card ≤ 3)
    (h : ∀ cl ∈ K, ∀ l ∈ cl, l.1 ∈ s) : (blockVars K).card ≤ 3 := by
  refine (Finset.card_le_card fun c hc => ?_).trans hs
  obtain ⟨cl, hcl, l, hl, rfl⟩ := mem_blockVars.1 hc
  exact h cl hcl l hl

theorem boundedBlock_unit (l : BaseVar t N × Bool) : BoundedBlock [[l]] := by
  refine ⟨by simp, by simp, card_blockVars_le (s := {l.1}) (by simp) (by
    simp only [List.forall_mem_cons]; simp), fun c => ?_⟩
  unfold varCount
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.countP_cons,
    List.countP_nil]
  split_ifs <;> omega

theorem boundedBlock_pair (l l' : BaseVar t N × Bool) : BoundedBlock [[l, l']] := by
  refine ⟨by simp, by simp, card_blockVars_le (s := {l.1, l'.1}) (Finset.card_le_two.trans
    (by omega)) (by simp only [List.forall_mem_cons]; simp), fun c => ?_⟩
  unfold varCount
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.countP_cons,
    List.countP_nil]
  split_ifs <;> omega

theorem boundedBlock_equal {p a : BaseVar t N × Bool} (hpa : p.1 ≠ a.1) :
    BoundedBlock (Constraint.equal p a).clauses := by
  refine ⟨by simp [Constraint.clauses], by simp [Constraint.clauses],
    card_blockVars_le (s := {p.1, a.1}) (Finset.card_le_two.trans (by omega))
      (by simp only [Constraint.clauses, List.forall_mem_cons]; simp [neg]),
    fun c => ?_⟩
  unfold varCount
  simp only [Constraint.clauses, neg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.countP_cons, List.countP_nil]
  by_cases h1 : p.1 = c
  · have h2 : a.1 ≠ c := fun h => hpa (h1.trans h.symm)
    simp [h1, h2]
  · by_cases h2 : a.1 = c <;> simp [h1, h2]

theorem boundedBlock_sum {p a b : BaseVar t N × Bool} (hpa : p.1 ≠ a.1) (hpb : p.1 ≠ b.1)
    (hab : a.1 ≠ b.1) : BoundedBlock (Constraint.sum p a b).clauses := by
  refine ⟨by simp [Constraint.clauses], by simp [Constraint.clauses],
    card_blockVars_le (s := {p.1, a.1, b.1}) Finset.card_le_three
      (by simp only [Constraint.clauses, List.forall_mem_cons]; simp [neg]),
    fun c => ?_⟩
  unfold varCount
  simp only [Constraint.clauses, neg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.countP_cons, List.countP_nil]
  by_cases h1 : p.1 = c
  · have h2 : a.1 ≠ c := fun h => hpa (h1.trans h.symm)
    have h3 : b.1 ≠ c := fun h => hpb (h1.trans h.symm)
    simp [h1, h2, h3]
  · by_cases h2 : a.1 = c
    · have h3 : b.1 ≠ c := fun h => hab (h2.trans h.symm)
      simp [h1, h2, h3]
    · by_cases h3 : b.1 = c <;> simp [h1, h2, h3]

theorem chain_bounded (τ : Table t N) (tag : Option (FlowVar t N × ℕ)) :
    ∀ (l : List (FlowVar t N → ℕ)) (p : BaseVar t N × Bool), l.Nodup →
      (∀ σ, p.1 ≠ .select τ σ) → (∀ l', p.1 = .node τ tag l' → l.length ≤ l'.length) →
      ∀ C ∈ chain τ tag p l, BoundedBlock C.clauses := by
  intro l
  induction l with
  | nil =>
    intro p _ _ _ C hC
    simp only [chain, List.mem_singleton] at hC
    subst hC
    exact boundedBlock_unit _
  | cons ρ l ih =>
    match l, ih with
    | [], _ =>
      intro p _ hs _ C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      exact boundedBlock_equal (hs ρ)
    | [σ], _ =>
      intro p hl hs _ C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      have hne : ρ ≠ σ := by simpa using hl
      exact boundedBlock_sum (hs ρ) (hs σ) (by simpa using hne)
    | σ :: σ' :: l, ih =>
      intro p hl hs hn C hC
      simp only [chain, List.mem_cons] at hC
      rcases hC with rfl | hC
      · refine boundedBlock_sum (hs ρ) (fun h => ?_) (by simp)
        have := hn _ h
        simp at this
      · exact ih (.node τ tag (σ :: σ' :: l), true) (List.nodup_cons.1 hl).2 (by simp)
          (fun l' h => by simp only [BaseVar.node.injEq] at h; rw [h.2.2]) C hC

theorem table_bounded (G : CycleUnion N) (τ : Table t N) :
    ∀ C ∈ tableConstraints G τ, BoundedBlock C.clauses := by
  have hnd : (rowList G τ).Nodup := Finset.nodup_toList _
  intro C hC
  simp only [tableConstraints, List.mem_cons, List.mem_append, List.mem_flatMap] at hC
  rcases hC with rfl | hC | ⟨x, -, c, -, hC⟩
  · exact boundedBlock_unit _
  · exact chain_bounded τ none _ _ hnd (by simp)
      (fun l' h => by simp only [BaseVar.node.injEq] at h; rw [h.2.2]) C hC
  · refine chain_bounded τ _ _ _ (hnd.filter _) (fun σ => ?_) (fun l' h => ?_) C hC
    · cases x <;> simp [valueLit]
    · cases x <;> simp [valueLit] at h

theorem modulus_cases (i : ℕ) : modulus i = 2 ∨ modulus i = 3 := by
  unfold modulus
  split_ifs <;> simp

theorem edge_bounded (i : Fin t) (j : Fin N) (e : Fin (2 * N)) :
    BoundedBlock (edgeBlock i j e) := by
  have hv : ∀ cl ∈ edgeBlock i j e, ∀ l ∈ cl,
      l.1 ∈ ({.value i j e 0, .value i j e 1, .value i j e 2} : Finset (BaseVar t N)) := by
    unfold edgeBlock edgeConstraints
    rcases modulus_cases i.val with h | h <;> rw [h] <;>
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil, Constraint.clauses,
        List.forall_mem_cons] <;> simp
  refine ⟨?_, ?_, card_blockVars_le Finset.card_le_three hv, fun x => ?_⟩
  · unfold edgeBlock edgeConstraints
    rcases modulus_cases i.val with h | h <;> rw [h] <;>
      simp [List.range_succ, Constraint.clauses]
  · unfold edgeBlock edgeConstraints
    rcases modulus_cases i.val with h | h <;> rw [h] <;>
      simp [List.range_succ, Constraint.clauses]
  · unfold varCount edgeBlock edgeConstraints
    by_cases h0 : BaseVar.value i j e 0 = x
    · subst h0
      rcases modulus_cases i.val with h | h <;> rw [h] <;>
        simp [List.range_succ, Constraint.clauses]
    · by_cases h1 : BaseVar.value i j e 1 = x
      · subst h1
        rcases modulus_cases i.val with h | h <;> rw [h] <;>
          simp [List.range_succ, Constraint.clauses]
      · by_cases h2 : BaseVar.value i j e 2 = x
        · subst h2
          rcases modulus_cases i.val with h | h <;> rw [h] <;>
            simp [List.range_succ, Constraint.clauses]
        · rcases modulus_cases i.val with h | h <;> rw [h] <;>
            simp [List.range_succ, Constraint.clauses, h0, h1, h2]

theorem unit_bounded (t : ℕ) (G : CycleUnion N) :
    ∀ C ∈ unitConstraints t G, BoundedBlock C.clauses := by
  intro C hC
  simp only [unitConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hC
  rcases hC with ⟨v, rfl⟩ | rfl <;> exact boundedBlock_unit _

theorem selectorBlocks_bounded (G : CycleUnion N) (τ : Table t N) :
    ∀ K ∈ selectorBlocks G τ, BoundedBlock K := by
  intro K hK
  simp only [selectorBlocks, List.mem_flatMap, List.mem_cons] at hK
  obtain ⟨σ, -, hK | hK⟩ := hK
  · subst hK
    exact boundedBlock_pair _ _
  · split_ifs at hK
    · simp only [List.mem_singleton] at hK
      subst hK
      exact boundedBlock_unit _
    · simp at hK

theorem mem_blocks {G : CycleUnion N} {K : Block t N} (hK : K ∈ blocks t G) :
    (∃ C ∈ unitConstraints t G, K = C.clauses) ∨
      (∃ i j e, K = edgeBlock i j e) ∨
      ∃ τ : Table t N, (∃ C ∈ tableConstraints G τ, K = C.clauses) ∨ K ∈ selectorBlocks G τ := by
  simp only [blocks, tableBlocks, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hK
  rcases hK with (⟨C, hC, rfl⟩ | ⟨i, j, e, rfl⟩) | ⟨i, j, v, (⟨C, hC, rfl⟩ | hK)⟩
  · exact Or.inl ⟨C, hC, rfl⟩
  · exact Or.inr (Or.inl ⟨i, j, e, rfl⟩)
  · exact Or.inr (Or.inr ⟨(i, j, v), Or.inl ⟨C, hC, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨(i, j, v), Or.inr hK⟩)

theorem blocks_bounded {G : CycleUnion N} {K : Block t N} (hK : K ∈ blocks t G) :
    BoundedBlock K := by
  rcases mem_blocks hK with ⟨C, hC, rfl⟩ | ⟨i, j, e, rfl⟩ | ⟨τ, ⟨C, hC, rfl⟩ | hK⟩
  · exact unit_bounded t G C hC
  · exact edge_bounded i j e
  · exact table_bounded G τ C hC
  · exact selectorBlocks_bounded G τ K hK

theorem unit_mem_blocks {G : CycleUnion N} {C : Constraint (BaseVar t N)}
    (hC : C ∈ unitConstraints t G) : C.clauses ∈ blocks t G := by
  unfold blocks
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨C, hC, rfl⟩))))

theorem tableBlocks_mem_blocks {G : CycleUnion N} (τ : Table t N) {K : Block t N}
    (hK : K ∈ tableBlocks G τ) : K ∈ blocks t G := by
  unfold blocks
  refine List.mem_append.2 (Or.inr ?_)
  exact List.mem_flatMap.2 ⟨τ.1, List.mem_finRange _, List.mem_flatMap.2 ⟨τ.2.1,
    List.mem_finRange _, List.mem_flatMap.2 ⟨τ.2.2, List.mem_finRange _, hK⟩⟩⟩

theorem table_mem_blocks {G : CycleUnion N} {τ : Table t N} {C : Constraint (BaseVar t N)}
    (hC : C ∈ tableConstraints G τ) : C.clauses ∈ blocks t G :=
  tableBlocks_mem_blocks τ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨C, hC, rfl⟩)))

theorem selectorClause_mem_blocks {G : CycleUnion N} {τ : Table t N} {σ : FlowVar t N → ℕ}
    (hσ : σ ∈ flagZeroRows G τ) :
    [[(BaseVar.select τ σ, false), (BaseVar.flag τ.1.castSucc τ.2.2, false)]] ∈ blocks t G := by
  refine tableBlocks_mem_blocks τ (List.mem_append.2 (Or.inr ?_))
  exact List.mem_flatMap.2 ⟨σ, hσ, List.mem_cons_self⟩

theorem selectorUnit_mem_blocks {G : CycleUnion N} {τ : Table t N} {σ : FlowVar t N → ℕ}
    (hσ : σ ∈ flagZeroRows G τ) (h0 : τ.1.val = 0) :
    [[(BaseVar.select τ σ, false)]] ∈ blocks t G := by
  refine tableBlocks_mem_blocks τ (List.mem_append.2 (Or.inr ?_))
  refine List.mem_flatMap.2 ⟨σ, hσ, List.mem_cons_of_mem _ ?_⟩
  simp only [h0, ↓reduceIte]
  exact List.mem_singleton_self _

end B0053
