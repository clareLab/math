import B0004.Compiler

namespace B0004

open Finset Statements

section Generic

variable {S : Type} (sys : System S)

def cycleLen : ℕ := (sys.cycles.map fun ρ => ρ.1.length).sum

lemma card_cyclePos : Fintype.card (CyclePos sys.cycles) = 3 * cycleLen sys := by
  rw [Fintype.card_sigma]
  have h : ∀ r : Fin sys.cycles.length,
      Fintype.card (Fin (sys.cycles.get r).len) = 3 * (sys.cycles.get r).1.length :=
    fun r => Fintype.card_fin _
  rw [Finset.sum_congr rfl (fun r _ => h r), ← mul_sum]
  congr 1
  rw [cycleLen, ← Fin.sum_univ_fun_getElem sys.cycles (fun ρ => ρ.1.length)]
  rfl

lemma cycleLen_eq : cycleLen sys = (sys.eqs.map fun e => e.1.length).sum +
    (sys.conds.map fun γ => 8 + γ.rhs.length).sum := by
  rw [cycleLen, System.cycles, List.map_append, List.sum_append, List.map_map, sum_map_flatMap]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro e _
    simp
  · rw [← Fin.sum_univ_fun_getElem sys.conds (fun γ => 8 + γ.rhs.length), Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro g _
    simp [Function.comp_def]
    omega

variable [DecidableEq S]

lemma card_compile_le : sys.compile.card ≤ 12 * cycleLen sys + 6 * sys.conds.length := by
  have h1 : (cycleCNF sys.cycles).card ≤ 4 * Fintype.card (CyclePos sys.cycles) := by
    refine (card_biUnion_le).trans ?_
    calc ∑ p : CyclePos sys.cycles, (xorCNF (Sum.inr p) (Sum.inl ((sys.cycles.get p.1).pos p.2))
          (Sum.inr ⟨p.1, (sys.cycles.get p.1).next p.2⟩) ((sys.cycles.get p.1).rhsAt p.2)).card
        ≤ ∑ _p : CyclePos sys.cycles, 4 := sum_le_sum fun p _ => xorCNF_card _ _ _ _
      _ = 4 * Fintype.card (CyclePos sys.cycles) := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have h2 : sys.condCNF.card ≤ 6 * sys.conds.length := by
    refine (card_biUnion_le).trans ?_
    calc ∑ q : Fin sys.conds.length × Fin 3, ({{(Sum.inl (condBit q.1 q.2 0), true),
          (Sum.inl (condBit q.1 q.2 1), false), (Sum.inl (condBit q.1 q.2 2), true)},
          {(Sum.inl (condBit q.1 q.2 0), false), (Sum.inl (condBit q.1 q.2 1), true),
          (Sum.inl (condBit q.1 q.2 2), true)}} : CNF sys.Var).card
        ≤ ∑ _q : Fin sys.conds.length × Fin 3, 2 := sum_le_sum fun q _ => card_le_two
      _ = 6 * sys.conds.length := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          smul_eq_mul]
        ring
  calc sys.compile.card ≤ (cycleCNF sys.cycles).card + sys.condCNF.card := card_union_le _ _
    _ ≤ 4 * Fintype.card (CyclePos sys.cycles) + 6 * sys.conds.length := add_le_add h1 h2
    _ = 12 * cycleLen sys + 6 * sys.conds.length := by rw [card_cyclePos]; ring

lemma vars_card_le (F : CNF sys.Var) (h : ∀ c ∈ F, c.card ≤ 3) : F.vars.card ≤ 3 * F.card := by
  refine (card_biUnion_le).trans ?_
  calc ∑ c ∈ F, (c.image Prod.fst).card ≤ ∑ _c ∈ F, 3 :=
        sum_le_sum fun c hc => card_image_le.trans (h c hc)
    _ = 3 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma compile_exact (hne : ∀ r : Fin sys.cycles.length, 0 < (sys.cycles.get r).1.length) :
    sys.compile.Exact3 := by
  intro c hc
  rcases mem_union.1 hc with hc | hc
  · simp only [cycleCNF, mem_biUnion, mem_univ, true_and] at hc
    obtain ⟨⟨r, j⟩, hc⟩ := hc
    refine xorCNF_exact (by simp) ?_ (by simp) _ c hc
    intro h
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    have hj := j.isLt
    have hq := hne r
    have hv := congrArg Fin.val h
    simp only [XorCycle.next] at hv
    have hlen : (sys.cycles.get r).len = 3 * (sys.cycles.get r).1.length := rfl
    by_cases hl : (j : ℕ) + 1 < (sys.cycles.get r).len
    · rw [Nat.mod_eq_of_lt hl] at hv
      omega
    · have : (j : ℕ) + 1 = (sys.cycles.get r).len := by omega
      rw [this, Nat.mod_self] at hv
      omega
  · simp only [System.condCNF, mem_biUnion, mem_univ, true_and, mem_insert,
      mem_singleton] at hc
    obtain ⟨⟨g, j⟩, hc⟩ := hc
    have hd : ∀ m m' : Fin 3, m ≠ m' →
        (Sum.inl (condBit g j m) : sys.Var) ≠ Sum.inl (condBit g j m') := by
      intro m m' hm h
      apply hm
      have := condBit_inj (S := S) g j (Sum.inl_injective h)
      exact this
    rcases hc with rfl | rfl
    · exact clause3_exact (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide)) _ _ _
    · exact clause3_exact (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide)) _ _ _

lemma condBits_le_vars : 9 * sys.conds.length ≤ sys.compile.vars.card := by
  have hsub : (univ : Finset (Fin sys.conds.length × Fin 9)).image
      (fun q => (Sum.inl (Sum.inr q) : sys.Var)) ⊆ sys.compile.vars := by
    intro v hv
    simp only [mem_image, mem_univ, true_and] at hv
    obtain ⟨⟨g, k⟩, rfl⟩ := hv
    have hk := k.isLt
    let j : Fin 3 := ⟨k / 3, by omega⟩
    let m : Fin 3 := ⟨k % 3, by omega⟩
    have hgk : (Sum.inl (Sum.inr (g, k)) : sys.Var) = Sum.inl (condBit g j m) := by
      simp only [condBit, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and]
      apply Fin.ext
      simp only [j, m]
      omega
    rw [hgk]
    have hc : ({(Sum.inl (condBit g j 0), true), (Sum.inl (condBit g j 1), false),
        (Sum.inl (condBit g j 2), true)} : Clause sys.Var) ∈ sys.compile := by
      apply mem_union_right
      simp only [System.condCNF, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨(g, j), Or.inl rfl⟩
    have hm := m.isLt
    have hl : ∃ b, ((Sum.inl (condBit g j m) : sys.Var), b) ∈
        ({(Sum.inl (condBit g j 0), true), (Sum.inl (condBit g j 1), false),
          (Sum.inl (condBit g j 2), true)} : Clause sys.Var) := by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h | h | h <;> rw [h] <;> simp
    obtain ⟨b, hb⟩ := hl
    exact mem_vars_of hc hb
  have := card_le_card hsub
  rw [card_image_of_injective _ (fun a b h => by simpa using h), card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at this
  omega

end Generic

end B0004
