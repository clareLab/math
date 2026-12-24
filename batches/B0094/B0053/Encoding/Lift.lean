module

public import B0053.Encoding.Formula

@[expose] public section

namespace B0053

variable {t N : ℕ} {G : CycleUnion N}

theorem lift_varIndex (a : FlowAssignment t N) (v : Var t G) :
    lift G a (varIndex t G v) = baseValue G a v.base := by
  simp [lift]

theorem dep_varIndex (v : Var t G) : dep G (varIndex t G v) = baseDep G v.base := by
  simp [dep]

theorem card_dep_le (G : CycleUnion N) (x : Fin (numVars t G)) : (dep G x).card ≤ 6 :=
  card_baseDep_le G _

theorem lift_congr (G : CycleUnion N) (a b : FlowAssignment t N) (x : Fin (numVars t G))
    (h : ∀ y ∈ dep G x, a y = b y) : lift G a x = lift G b x :=
  baseValue_congr G a b _ h

theorem mem_flagZeroRows {τ : Table t N} {σ : FlowVar t N → ℕ} :
    σ ∈ flagZeroRows G τ ↔ σ ∈ rows G τ ∧ σ (.flag τ.1.castSucc τ.2.2) = 0 := by
  simp [flagZeroRows, rowList]

theorem flag_false_of_select (a : FlowAssignment t N) {τ : Table t N} {σ : FlowVar t N → ℕ}
    (hσ : σ ∈ flagZeroRows G τ) (hs : baseValue G a (.select τ σ) = true) :
    flagValue a τ.1.castSucc τ.2.2 = false := by
  have h0 := (mem_flagZeroRows.1 hσ).2
  have hr : rowCode G τ a = σ := by simpa [baseValue] using hs
  have hin : FlowVar.flag τ.1.castSucc τ.2.2 ∈ tableScope G τ := Finset.mem_insert_self _ _
  rw [← hr] at h0
  simp only [rowCode, ite_eq_left hin, code] at h0
  unfold flagValue
  cases h : a (.flag τ.1.castSucc τ.2.2)
  · rfl
  · rw [h] at h0
    simp at h0

theorem selectorClause_sat (a : FlowAssignment t N) {τ : Table t N} {σ : FlowVar t N → ℕ}
    (hσ : σ ∈ flagZeroRows G τ) :
    ∃ l ∈ [(BaseVar.select τ σ, false), (BaseVar.flag τ.1.castSucc τ.2.2, false)],
      baseValue G a l.1 = l.2 := by
  cases hs : baseValue G a (.select τ σ)
  · exact ⟨_, List.mem_cons_self, hs⟩
  · refine ⟨(BaseVar.flag τ.1.castSucc τ.2.2, false), by simp, ?_⟩
    simpa [baseValue] using flag_false_of_select a hσ hs

theorem baseClauses_of_block {K : Block t N} (hK : K ∈ blocks t G) {cl : List (BaseVar t N × Bool)}
    (hcl : cl ∈ K) :
    cl ∈ baseClauses t G ∨ ∃ τ : Table t N, ∃ σ ∈ flagZeroRows G τ,
      cl = [(BaseVar.select τ σ, false), (BaseVar.flag τ.1.castSucc τ.2.2, false)] ∨
        (τ.1.val = 0 ∧ cl = [(BaseVar.select τ σ, false)]) := by
  have hbase : ∀ C ∈ baseConstraints t G, cl ∈ C.clauses → cl ∈ baseClauses t G :=
    fun C hC h => List.mem_flatMap.2 ⟨C, hC, h⟩
  rcases mem_blocks hK with ⟨C, hC, rfl⟩ | ⟨i, j, e, rfl⟩ | ⟨τ, ⟨C, hC, rfl⟩ | hK⟩
  · refine Or.inl (hbase C ?_ hcl)
    unfold baseConstraints
    exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hC)))
  · obtain ⟨C, hC, h⟩ := List.mem_flatMap.1 hcl
    refine Or.inl (hbase C ?_ h)
    unfold baseConstraints
    refine List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr ?_)))
    exact List.mem_flatMap.2 ⟨i, List.mem_finRange _, List.mem_flatMap.2 ⟨j,
      List.mem_finRange _, List.mem_flatMap.2 ⟨e, List.mem_finRange _, hC⟩⟩⟩
  · refine Or.inl (hbase C ?_ hcl)
    unfold baseConstraints
    refine List.mem_append.2 (Or.inr ?_)
    exact List.mem_flatMap.2 ⟨τ.1, List.mem_finRange _, List.mem_flatMap.2 ⟨τ.2.1,
      List.mem_finRange _, List.mem_flatMap.2 ⟨τ.2.2, List.mem_finRange _, hC⟩⟩⟩
  · simp only [selectorBlocks, List.mem_flatMap, List.mem_cons] at hK
    obtain ⟨σ, hσ, hK | hK⟩ := hK
    · subst hK
      simp only [List.mem_singleton] at hcl
      exact Or.inr ⟨τ, σ, hσ, Or.inl hcl⟩
    · split_ifs at hK with h0
      · simp only [List.mem_singleton] at hK
        subst hK
        simp only [List.mem_singleton] at hcl
        exact Or.inr ⟨τ, σ, hσ, Or.inr ⟨h0, hcl⟩⟩
      · simp at hK

theorem lift_sat_local (G : CycleUnion N) (a : FlowAssignment t N) (c : Clause (numVars t G))
    (hc : c ∈ formula t G) (hv : ¬ ∃ l ∈ c, lift G a l.1 = l.2) :
    ¬ UnitsHold G a ∨
      ∃ τ, ¬ TableHolds G τ a ∧ ∃ l ∈ c, dep G l.1 = tableScope G τ := by
  rcases mem_formula hc with ⟨q, cl, hcl, rfl⟩ | ⟨x, cl, hcl, rfl⟩
  · have hlit : ∀ l (hl : l ∈ cl),
        (varIndex t G (.inl ⟨q, l.1, mem_blockVars_of_mem hcl hl⟩), l.2) ∈
        (cl.filterMap (copyLiteral q)).map (fun l => (varIndex t G l.1, l.2)) := by
      intro l hl
      exact List.mem_map.2 ⟨_, mem_filterMap_copy.2 ⟨l, hl, _, rfl⟩, rfl⟩
    have hv' : ∀ l ∈ cl, baseValue G a l.1 ≠ l.2 := by
      intro l hl h
      apply hv
      refine ⟨_, hlit l hl, ?_⟩
      rw [lift_varIndex]
      exact h
    rcases baseClauses_of_block (block_mem q) hcl with hbase | ⟨τ, σ, hσ, rfl | ⟨h0, rfl⟩⟩
    · rcases base_violated G a cl hbase hv' with h | ⟨τ, hτ, l, hl, hdep⟩
      · exact Or.inl h
      · refine Or.inr ⟨τ, hτ, _, hlit l hl, ?_⟩
        rw [dep_varIndex]
        exact hdep
    · obtain ⟨l, hl, h⟩ := selectorClause_sat a hσ
      exact absurd h (hv' l hl)
    · left
      intro hU
      have hs : baseValue G a (.select τ σ) = true := by
        have := hv' _ (List.mem_singleton_self _)
        simpa using this
      have hf := flag_false_of_select a hσ hs
      have e : τ.1.castSucc = 0 := Fin.ext (by simpa using h0)
      rw [e, hU.1 τ.2.2] at hf
      exact Bool.noConfusion hf
  · exfalso
    apply hv
    have hr : ∀ v ∈ [previous x, .inl x, .inr (.inl x)], lift G a (varIndex t G v) =
        baseValue G a x.2.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · rw [lift_varIndex, base_previous]
      · rw [lift_varIndex]
        rfl
      · rw [lift_varIndex]
        rfl
    simp only [equivalenceClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;>
    · cases hb : baseValue G a x.2.1
      · exact ⟨_, List.mem_cons_self, by rw [hr _ (by simp), hb]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hr _ (by simp), hb]⟩

end B0053
