import B0004.Moments
import B0004.Search
import B0004.Statements.Vector

namespace B0004

open Finset Statements

section Generic

variable {S : Type} [DecidableEq S] [Fintype S] (sys : System S)

lemma bsol_nonempty_iff : (BSol sys).Nonempty ↔ (SymSol sys).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨lam y, symSol_of_bsol sys hy⟩
  · rintro ⟨l, hl⟩
    simp only [SymSol, mem_filter, mem_univ, true_and] at hl
    have hc := card_fiber sys l hl.1
    have hpos : 0 < ((BSol sys).filter fun y => lam y = l).card := by
      rw [hc]
      apply Nat.mul_pos (pow_pos pcnt_pos _)
      apply prod_pos
      intro g _
      by_cases ha : l (sys.conds.get g).cond = true
      · have := hl.2 _ (List.get_mem _ g) ha
        rw [ha, this]
        exact cnt_true_false_pos
      · rw [Bool.eq_false_iff.mpr ha, cnt_false]
        exact cnt_false_pos
    obtain ⟨y, hy⟩ := card_pos.1 hpos
    exact ⟨y, (mem_filter.1 hy).1⟩

lemma sol_nonempty_iff (hsys : SysOK sys) : (Sol sys.compile).Nonempty ↔ (BSol sys).Nonempty := by
  have h := card_sol_compile sys hsys
  rw [← card_pos, ← card_pos]
  constructor
  · intro hp
    have h1 : (0 : ℝ) < (Sol sys.compile).card := by exact_mod_cast hp
    rw [h] at h1
    have h2 : (0 : ℝ) < (BSol sys).card := by
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ sys.cycles.length)
      linarith
    exact_mod_cast h2
  · intro hp
    have h1 : (0 : ℝ) < (BSol sys).card := by exact_mod_cast hp
    have h2 : (0 : ℝ) < (Sol sys.compile).card := by rw [h]; positivity
    exact_mod_cast h2

lemma compile_sat_iff (hsys : SysOK sys) : sys.compile.Sat ↔ (SymSol sys).Nonempty := by
  rw [sat_iff_sol, sol_nonempty_iff sys hsys, bsol_nonempty_iff]

end Generic

section Counts

variable {V : Type} [DecidableEq V]

lemma xor_clause_not_two (x : V → Bool) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r : Bool) (hx : (x a ^^ x b ^^ x c) = r) :
    ∀ cl ∈ xorCNF a b c r, (cl.filter fun l => x l.1 = l.2).card ≠ 2 := by
  intro cl hcl
  simp only [xorCNF, mem_image, mem_filter, mem_univ, true_and] at hcl
  obtain ⟨⟨t1, t2, t3⟩, ht, rfl⟩ := hcl
  have hne : (a, !t1) ≠ (b, !t2) ∧ (a, !t1) ≠ (c, !t3) ∧ (b, !t2) ≠ (c, !t3) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp_all
  rw [card_filter_three hne.1 hne.2.1 hne.2.2]
  dsimp only at ht ⊢
  revert hx ht
  cases x a <;> cases x b <;> cases x c <;> cases t1 <;> cases t2 <;> cases t3 <;> cases r <;>
    simp

lemma gadget_counts (r s w d : Bool) (hp : (r ^^ s ^^ w) = d)
    (hc : (r = true ∨ s = false ∨ w = true) ∧ (r = false ∨ s = true ∨ w = true)) :
    ((if r = true then 1 else 0) + (if s = false then 1 else 0) + (if w = true then 1 else 0) = 2
      ↔ d = true) ∧
    ((if r = false then 1 else 0) + (if s = true then 1 else 0) + (if w = true then 1 else 0) = 2
      ↔ d = true) := by
  revert hp hc
  cases r <;> cases s <;> cases w <;> cases d <;> simp

end Counts

section TwoTrue

variable {S : Type} [DecidableEq S] (sys : System S)

def gadgetClause (q : Fin sys.conds.length × Fin 3) (b : Bool) : Clause sys.Var :=
  {(Sum.inl (condBit q.1 q.2 0), !b), (Sum.inl (condBit q.1 q.2 1), b),
    (Sum.inl (condBit q.1 q.2 2), true)}

lemma condCNF_eq :
    sys.condCNF = univ.biUnion fun q => {gadgetClause sys q false, gadgetClause sys q true} := by
  rfl

omit [DecidableEq S] in
lemma condBit_eq {G : ℕ} {g g' : Fin G} {j j' m m' : Fin 3}
    (h : (condBit g j m : Base S G) = condBit g' j' m') : g = g' ∧ j = j' := by
  simp only [condBit, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  refine ⟨h.1, Fin.ext (by have := m.isLt; have := m'.isLt; omega)⟩

lemma gadgetClause_inj {q q' : Fin sys.conds.length × Fin 3} {b b' : Bool}
    (h : gadgetClause sys q b = gadgetClause sys q' b') : q = q' ∧ b = b' := by
  have hmem : ((Sum.inl (condBit q.1 q.2 0), !b) : Lit sys.Var) ∈ gadgetClause sys q' b' := by
    rw [← h]; simp [gadgetClause]
  simp only [gadgetClause, mem_insert, mem_singleton, Prod.mk.injEq, Sum.inl.injEq] at hmem
  have hq : q = q' := by
    rcases hmem with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      exact Prod.ext (condBit_eq h1).1 (condBit_eq h1).2
  subst hq
  refine ⟨rfl, ?_⟩
  rcases hmem with ⟨_, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · cases b <;> cases b' <;> simp_all
  · simp [condBit] at h1
  · simp [condBit] at h1

lemma gadgetClause_count (x : sys.Var → Bool) (q : Fin sys.conds.length × Fin 3) (b : Bool)
    (hloc : GadgetOK (gz (fun c => x (.inl c)) q.1)
      (lam (fun c => x (.inl c)) (sys.conds.get q.1).cond)
      (xorL (lam (fun c => x (.inl c))) (sys.conds.get q.1).rhs)) :
    ((gadgetClause sys q b).filter fun l => x l.1 = l.2).card = 2 ↔
      lam (fun c => x (.inl c)) (sys.conds.get q.1).cond = true := by
  set y : Base S sys.conds.length → Bool := fun c => x (.inl c) with hy
  have hne : ((Sum.inl (condBit q.1 q.2 0), !b) : Lit sys.Var) ≠ (Sum.inl (condBit q.1 q.2 1), b) ∧
      ((Sum.inl (condBit q.1 q.2 0), !b) : Lit sys.Var) ≠ (Sum.inl (condBit q.1 q.2 2), true) ∧
      ((Sum.inl (condBit q.1 q.2 1), b) : Lit sys.Var) ≠ (Sum.inl (condBit q.1 q.2 2), true) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [condBit] at h
  rw [gadgetClause, card_filter_three hne.1 hne.2.1 hne.2.2]
  obtain ⟨hpar, -, hcl⟩ := hloc
  have hp := hpar q.2
  have hc := hcl q.2
  simp only [par3] at hp
  simp only [ClauseOK] at hc
  have hg := gadget_counts (gv (gz y q.1) q.2 0) (gv (gz y q.1) q.2 1) (gv (gz y q.1) q.2 2)
    (lam y (sys.conds.get q.1).cond) hp hc
  show ((if gv (gz y q.1) q.2 0 = !b then 1 else 0) + (if gv (gz y q.1) q.2 1 = b then 1 else 0) +
    (if gv (gz y q.1) q.2 2 = true then 1 else 0) = 2) ↔ _
  cases b
  · simpa using hg.1
  · simpa using hg.2

variable [Fintype S]

theorem twoTrueCount_compile (hsys : SysOK sys) (x : sys.Var → Bool) (hx : sys.compile.Holds x) :
    sys.compile.twoTrueCount x = 6 * (univ.filter fun g : Fin sys.conds.length =>
      lam (fun c => x (.inl c)) (sys.conds.get g).cond = true).card := by
  rw [compile_holds] at hx
  obtain ⟨hr, hg⟩ := hx
  have hy : (fun c => x (.inl c)) ∈ BSol sys := by
    simp only [BSol, mem_filter, mem_univ, true_and]
    exact ⟨cycleEqs_par sys.cycles (cycles_ne sys hsys) x hr, hg⟩
  have hloc := ((mem_BSol sys _).1 hy).2
  have hdisj : Disjoint
      ((cycleCNF sys.cycles).filter fun c => (c.filter fun l => x l.1 = l.2).card = 2)
      (sys.condCNF.filter fun c => (c.filter fun l => x l.1 = l.2).card = 2) := by
    apply disjoint_filter_filter
    rw [disjoint_left]
    intro c hc hc'
    simp only [cycleCNF, mem_biUnion, mem_univ, true_and] at hc
    obtain ⟨p, hc⟩ := hc
    simp only [xorCNF, mem_image] at hc
    obtain ⟨t, -, rfl⟩ := hc
    rw [condCNF_eq] at hc'
    simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton] at hc'
    obtain ⟨q, hq⟩ := hc'
    have hm : ((Sum.inr p, !t.1) : Lit sys.Var) ∈
        ({(Sum.inr p, !t.1), (Sum.inl ((sys.cycles.get p.1).pos p.2), !t.2.1),
          (Sum.inr ⟨p.1, (sys.cycles.get p.1).next p.2⟩, !t.2.2)} : Clause sys.Var) := by simp
    rcases hq with hq | hq <;> rw [hq] at hm <;> simp [gadgetClause] at hm
  rw [CNF.twoTrueCount, System.compile, filter_union, card_union_of_disjoint hdisj]
  have h1 :
      (cycleCNF sys.cycles).filter (fun c => (c.filter fun l => x l.1 = l.2).card = 2) = ∅ := by
    rw [filter_eq_empty_iff]
    intro c hc
    simp only [cycleCNF, mem_biUnion, mem_univ, true_and] at hc
    obtain ⟨⟨r, j⟩, hc⟩ := hc
    exact xor_clause_not_two x (by simp)
      (fun h => cyclePos_ne_next sys hsys r j (Sum.inr_injective h))
      (by simp) _ (hr ⟨r, j⟩) c hc
  rw [h1, card_empty, zero_add, condCNF_eq, filter_biUnion, card_biUnion]
  · have hq : ∀ q : Fin sys.conds.length × Fin 3,
        (({gadgetClause sys q false, gadgetClause sys q true} : Finset (Clause sys.Var)).filter
          fun c => (c.filter fun l => x l.1 = l.2).card = 2).card =
        if lam (fun c => x (.inl c)) (sys.conds.get q.1).cond = true then 2 else 0 := by
      intro q
      have hne : gadgetClause sys q false ≠ gadgetClause sys q true := fun h => by
        have := (gadgetClause_inj sys h).2; simp at this
      rw [card_filter, sum_pair hne, if_congr (gadgetClause_count sys x q false (hloc q.1)) rfl rfl,
        if_congr (gadgetClause_count sys x q true (hloc q.1)) rfl rfl]
      split_ifs <;> rfl
    simp only [hq]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [card_filter, mul_sum]
    apply sum_congr rfl
    intro g _
    split_ifs <;> rfl
  · intro q _ q' _ hne
    simp only [Function.onFun]
    apply disjoint_filter_filter
    rw [disjoint_left]
    intro c hc hc'
    simp only [mem_insert, mem_singleton] at hc hc'
    apply hne
    rcases hc with rfl | rfl <;> rcases hc' with h | h <;> exact (gadgetClause_inj sys h).1

end TwoTrue

end B0004
