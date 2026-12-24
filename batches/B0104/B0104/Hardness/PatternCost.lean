module

public import B0104.Hardness.Pattern

@[expose] public section

namespace B0104

open B0016.Poly B0016.Poly.Cmd
open B0016.Statements (encNats)

theorem add_le_of {a b A B C : ℕ} (h1 : a ≤ A) (h2 : b ≤ B) (h : A + B ≤ C) : a + b ≤ C :=
  le_trans (Nat.add_le_add h1 h2) h

theorem cost_add_eq (r r' : Register) (s : St Register Store) :
    cost (.add r r' : Program) s = 4 * s.regs r' + 2 := rfl

theorem cost_matchCmd (p : PatternState) (M : ℕ) (he : p.element ≤ M) (hc : p.code ≤ M) :
    cost matchCmd p.toSt ≤ 32 * (M + 1) + 9 := by
  have h1 := cost_cmpEq (r := Register.equal) (a := Register.element) (b := Register.code)
    (t := Register.scratch) (Q := Store) (by decide) (by decide) (by decide) 1 0 p.toSt (M := M)
    (Nat.zero_le _) he hc (Nat.zero_le _)
  rw [matchCmd, cost_seq, cost_seq, eval_cmpEq (r := Register.equal) (a := Register.element)
    (b := Register.code) (t := Register.scratch) (by decide) (by decide) (by decide)]
  by_cases hd : p.element = p.code <;>
    simp [cost, eval, PatternState.toSt, PatternState.registers, hd] at h1 ⊢ <;> omega

theorem eachCost_match (M : ℕ) (l : List ℕ) (q : PatternState) (hb : q.buffer = l)
    (hc : q.code ≤ M) (he : q.element ≤ M) (hl : ∀ n ∈ l, n ≤ M) :
    eachCost (eval matchCmd) (cost matchCmd) .element .buffer l q.toSt ≤
      l.length * (48 * (M + 1) + 1) + 1 := by
  refine eachCost_le _ _ _ _ (fun l s => ∃ q : PatternState, s = q.toSt ∧ q.buffer = l ∧
    q.code ≤ M ∧ q.element ≤ M ∧ ∀ n ∈ l, n ≤ M) (48 * (M + 1)) ?_ l q.toSt
    ⟨q, rfl, hb, hc, he, hl⟩
  rintro n ns s ⟨q, rfl, -, hc, he, hl⟩
  rw [update_element_buffer, eval_matchCmd]
  have hn : n ≤ M := hl n (by simp)
  refine ⟨⟨_, rfl, rfl, hc, hn, fun m hm => hl m (by simp [hm])⟩, ?_⟩
  have h1 := cost_matchCmd { q with element := n, buffer := ns } M hn hc
  have h2 : q.toSt.regs .element = q.element := rfl
  omega

theorem cost_memberTail (q : PatternState) :
    cost (.seq (.clr .element) (.seq (.ifZ .found (.emit [false]) (.emit [true])) (.clr .found)) :
      Program) q.toSt = 2 * q.element + 2 * q.found + 4 := by
  by_cases h : q.found = 0 <;>
    simp [cost, eval, PatternState.toSt, PatternState.registers, h]
  omega

theorem cost_memberCmd (p : PatternState) (M : ℕ) (hb : p.buffer = []) (hf : p.found = 0)
    (hc : p.code ≤ M) (he : p.element ≤ M) (hcur : (encNats p.current).length ≤ M) :
    cost memberCmd p.toSt ≤ 60 * (M + 1) ^ 2 := by
  have hl : ∀ n ∈ p.current, n ≤ M := fun n hn => le_trans (le_encNats_length hn) hcur
  have hlen : p.current.length ≤ M := le_trans (length_le_encNats_length _) hcur
  have hE := eachCost_match M (({ p with buffer := p.current } : PatternState).toSt.lists .buffer)
    { p with buffer := p.current } rfl hc he hl
  have hm : p.current.getLastD p.element ≤ M := getLastD_le _ _ he hl
  have hk : p.current.count p.code ≤ p.current.length := List.count_le_length
  have hY : p.current.length * (48 * (M + 1) + 1) ≤ M * (48 * (M + 1) + 1) :=
    Nat.mul_le_mul_right _ hlen
  have hX : M * (48 * (M + 1) + 1) + 9 * M + 10 ≤ 60 * (M + 1) ^ 2 := by nlinarith
  rw [memberCmd, cost_seq, cost_setL (q := Store.current) (q' := Store.buffer) (by decide),
    eval_setL (q := Store.current) (q' := Store.buffer) (by decide), update_buffer_current,
    cost_seq, cost_each, eval_each, eachSem_match, cost_memberTail]
  · simp only [PatternState.toSt, PatternState.stores, hb, hf,
      encNats_nil, List.length_nil] at hE ⊢
    omega
  · rfl

theorem cost_columnCmd (p : PatternState) (M : ℕ) (hb : p.buffer = []) (hf : p.found = 0)
    (hc : p.code ≤ M) (he : p.element ≤ M) (hcur : (encNats p.current).length ≤ M) :
    cost columnCmd p.toSt ≤ 60 * (M + 1) ^ 2 + 1 := by
  rw [columnCmd, cost_seq]
  exact Nat.add_le_add (cost_memberCmd p M hb hf hc he hcur) le_rfl

theorem repCost_row (M : ℕ) (cur : List ℕ) (hcur : (encNats cur).length ≤ M) (C : ℕ)
    (hC : C + 1 ≤ M) (k : ℕ) (q : PatternState) (hi : q.inner = k) (hb : q.buffer = [])
    (hf : q.found = 0) (he : q.element = 0) (hq : q.current = cur) (hk : q.code + k ≤ C + 1) :
    repCost (eval columnCmd) (cost columnCmd) .inner k q.toSt ≤
      k * (60 * (M + 1) ^ 2 + 1 + 1) + 1 := by
  refine repCost_le _ _ _ (fun k s => ∃ q : PatternState, s = q.toSt ∧ q.inner = k ∧
    q.buffer = [] ∧ q.found = 0 ∧ q.element = 0 ∧ q.current = cur ∧ q.code + k ≤ C + 1)
    (60 * (M + 1) ^ 2 + 1) ?_ k q.toSt ⟨q, rfl, hi, hb, hf, he, hq, hk⟩
  rintro k s ⟨q, rfl, -, hb, hf, he, hq, hk⟩
  rw [update_inner, eval_columnCmd { q with inner := k } hb hf]
  refine ⟨⟨_, rfl, rfl, hb, hf, rfl, hq, by show q.code + 1 + k ≤ C + 1; omega⟩, ?_⟩
  exact cost_columnCmd { q with inner := k } M hb hf (by show q.code ≤ M; omega)
    (by show q.element ≤ M; omega) (by show (encNats q.current).length ≤ M; rw [hq]; exact hcur)

theorem cost_row_mov (p : PatternState) :
    cost (mov .inner .columns : Program) (eval (setC .code 1) p.toSt) =
      2 * p.inner + 4 * p.columns + 3 := by
  simp [cost, eval, mov, setC, PatternState.toSt, PatternState.registers]
  omega

theorem cost_row_end (q : PatternState) :
    cost (.seq (.clr .code) (.wipe .current) : Program) q.toSt =
      2 * q.code + 1 + (2 * (encNats q.current).length + 1) := by
  simp [cost, eval, PatternState.toSt, PatternState.registers,
    PatternState.stores]

theorem cost_rowCmd (p : PatternState) (M : ℕ) (hb : p.buffer = []) (hf : p.found = 0)
    (he : p.element = 0) (hc : p.code ≤ M) (hi : p.inner ≤ M) (hC : p.columns + 1 ≤ M)
    (hcur : (encNats p.current).length ≤ M) : cost rowCmd p.toSt ≤ 70 * (M + 1) ^ 3 := by
  have hR := repCost_row M p.current hcur p.columns hC
    (({ p with code := 1, inner := p.columns } : PatternState).toSt.regs .inner)
    { p with code := 1, inner := p.columns } rfl hb hf he rfl
    (by show 1 + p.columns ≤ p.columns + 1; omega)
  have hRM : p.columns * (60 * (M + 1) ^ 2 + 1 + 1) ≤ M * (60 * (M + 1) ^ 2 + 1 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hX : M * (60 * (M + 1) ^ 2 + 1 + 1) + 12 * M + 12 ≤ 70 * (M + 1) ^ 3 := by nlinarith
  rw [rowCmd, cost_seq, cost_seq, cost_setC, cost_row_mov, eval_row_start, cost_seq, cost_rep,
    eval_rep, repSem_row, cost_row_end]
  · simp only [PatternState.toSt, PatternState.registers] at hR ⊢
    omega
  all_goals first | rfl | assumption

theorem cost_entryCmd (s : St Register Store) :
    cost entryCmd s =
      (if s.regs .entry = 0 then cost rowCmd s else cost (.push .current .entry) s) + 1 := rfl

theorem eachCost_entry (M : ℕ) (l : List ℕ) (q : PatternState) (hl : q.flat = l)
    (hb : q.buffer = []) (hf : q.found = 0) (he : q.element = 0) (hc : q.code = 0)
    (hi : q.inner = 0) (hC : q.columns + 1 ≤ M) (hen : q.entry ≤ M)
    (hcur : (encNats q.current).length + (encNats l).length ≤ M) :
    eachCost (eval entryCmd) (cost entryCmd) .entry .flat l q.toSt ≤
      l.length * (80 * (M + 1) ^ 3 + 1) + 1 := by
  have hM3 : M + 1 ≤ (M + 1) ^ 3 := Nat.le_self_pow (by decide) _
  refine eachCost_le _ _ _ _ (fun l s => ∃ q : PatternState, s = q.toSt ∧ q.flat = l ∧
    q.buffer = [] ∧ q.found = 0 ∧ q.element = 0 ∧ q.code = 0 ∧ q.inner = 0 ∧
    q.columns + 1 ≤ M ∧ q.entry ≤ M ∧ (encNats q.current).length + (encNats l).length ≤ M)
    (80 * (M + 1) ^ 3) ?_ l q.toSt ⟨q, rfl, hl, hb, hf, he, hc, hi, hC, hen, hcur⟩
  rintro n ns s ⟨q, rfl, -, hb, hf, he, hc, hi, hC, hen, hcur⟩
  have hns := encNats_cons_length n ns
  have hn : n ≤ M :=
    le_trans (le_encNats_length (List.mem_cons_self .. : n ∈ n :: ns)) (by omega)
  have h2 : q.toSt.regs .entry = q.entry := rfl
  rw [update_entry_flat, eval_entryCmd, cost_entryCmd]
  by_cases h0 : n = 0
  · subst h0
    have hz : ({ q with entry := 0, flat := ns } : PatternState).toSt.regs .entry = 0 := rfl
    rw [ite_eq_left hz, ite_eq_left hz, eval_rowCmd { q with entry := 0, flat := ns } hb hf he]
    refine ⟨⟨_, rfl, rfl, hb, hf, he, rfl, rfl, hC, Nat.zero_le _, ?_⟩, ?_⟩
    · show (encNats []).length + (encNats ns).length ≤ M
      rw [encNats_nil, List.length_nil]
      omega
    · have h1 := cost_rowCmd { q with entry := 0, flat := ns } M hb hf he
        (by show q.code ≤ M; omega) (by show q.inner ≤ M; omega) hC
        (by show (encNats q.current).length ≤ M; omega)
      omega
  · have hz : ¬ ({ q with entry := n, flat := ns } : PatternState).toSt.regs .entry = 0 := h0
    rw [ite_eq_right hz, ite_eq_right hz, eval_push_current]
    refine ⟨⟨_, rfl, rfl, hb, hf, he, hc, hi, hC, hn, ?_⟩, ?_⟩
    · show (encNats (n :: q.current)).length + (encNats ns).length ≤ M
      rw [encNats_cons_length]
      omega
    · have h1 : cost (.push .current .entry : Program)
          ({ q with entry := n, flat := ns } : PatternState).toSt = 4 * n + 3 := by
        simp [cost, PatternState.toSt, PatternState.registers]
        omega
      omega

theorem cost_entriesPart (M : ℕ) (p : PatternState) (hb : p.buffer = []) (hf : p.found = 0)
    (he : p.element = 0) (hc : p.code = 0) (hi : p.inner = 0) (hC : p.columns + 1 ≤ M)
    (hen : p.entry ≤ M) (hcur : (encNats p.current).length + (encNats p.flat).length ≤ M) :
    cost (.seq (.each .entry .flat entryCmd) (.clr .entry) : Program) p.toSt ≤
      M * (80 * (M + 1) ^ 3 + 1) + 2 * M + 2 := by
  have hE := eachCost_entry M (p.toSt.lists .flat) p rfl hb hf he hc hi hC hen hcur
  have hl : ∀ n ∈ p.flat, n ≤ M := fun n hn => le_trans (le_encNats_length hn) (by omega)
  have hlen : p.flat.length ≤ M := le_trans (length_le_encNats_length _) (by omega)
  have hg : p.flat.getLastD p.entry ≤ M := getLastD_le _ _ hen hl
  have hY : p.flat.length * (80 * (M + 1) ^ 3 + 1) ≤ M * (80 * (M + 1) ^ 3 + 1) :=
    Nat.mul_le_mul_right _ hlen
  rw [cost_seq, cost_each, eval_each, eachSem_rows p.columns, cost_clr]
  · simp only [PatternState.toSt, PatternState.stores, PatternState.registers] at hE ⊢
    omega
  all_goals first | rfl | assumption

theorem cost_headerCmd (p : PatternState) :
    cost headerCmd p.toSt ≤ 2 * p.rows + 2 * p.columns + 32 * p.length + 8 * p.clauses + 20 := by
  rw [headerCmd]
  simp [cost, eval, mov, PatternState.toSt, PatternState.registers]
  omega

theorem cost_headerPart (M : ℕ) (p : PatternState) (hb : p.buffer = []) (hf : p.found = 0)
    (he : p.element = 0) (hc : p.code = 0) (hi : p.inner = 0) (hlen : 2 * p.length + 2 ≤ M)
    (hcl : p.clauses ≤ p.length) (hr : p.rows ≤ M) (hcol : p.columns ≤ M) (hen : p.entry ≤ M)
    (hcur : (encNats p.current).length + (encNats p.flat).length ≤ M) :
    cost (.seq headerCmd (.seq (.each .entry .flat entryCmd) (.clr .entry)) : Program) p.toSt ≤
      M * (80 * (M + 1) ^ 3 + 1) + 40 * M + 30 := by
  rw [cost_seq, eval_headerCmd]
  refine add_le_of (cost_headerCmd p) (cost_entriesPart M _ hb hf he hc hi
    (by show p.length + p.length + 1 ≤ M; omega) hen hcur) ?_
  omega

theorem encNats_varRows (k : ℕ) : (encNats (varRows k)).length = 2 * k * k + 4 * k := by
  induction k with
  | zero => simp [varRows, encNats_nil]
  | succ k ih =>
    rw [show varRows (k + 1) = varRows k ++ [k + k + 1, k + k + 2, 0] by
      simp [varRows, List.range_succ], encNats_append, List.length_append, ih]
    simp only [encNats_cons_length, encNats_nil, List.length_nil]
    ring

theorem cost_variableCmd (p : PatternState) : cost variableCmd p.toSt ≤ 8 * p.code + 12 := by
  rw [variableCmd]
  simp [cost, eval, PatternState.toSt, PatternState.registers]
  omega

theorem repCost_variable (N k : ℕ) (q : PatternState) (ho : q.outer = k) (hc : q.code = k + k)
    (hk : k ≤ N) : repCost (eval variableCmd) (cost variableCmd) .outer k q.toSt ≤
      k * (16 * N + 30 + 1) + 1 := by
  refine repCost_le _ _ _ (fun k s => ∃ q : PatternState, s = q.toSt ∧ q.outer = k ∧
    q.code = k + k ∧ k ≤ N) (16 * N + 30) ?_ k q.toSt ⟨q, rfl, ho, hc, hk⟩
  rintro k s ⟨q, rfl, -, hc, hk⟩
  rw [update_outer, eval_variableCmd { q with outer := k } k hc]
  refine ⟨⟨_, rfl, rfl, rfl, by omega⟩, ?_⟩
  have h1 := cost_variableCmd { q with outer := k }
  have h2 : ({ q with outer := k } : PatternState).code = k + 1 + (k + 1) := hc
  omega

theorem cost_variablePart (M : ℕ) (p : PatternState) (hb : p.buffer = []) (hf : p.found = 0)
    (he : p.element = 0) (hi : p.inner = 0) (hcur : p.current = []) (ho : p.outer = p.length)
    (hc : p.code = p.length + p.length) (hlen : 2 * p.length + 2 ≤ M)
    (hcl : p.clauses ≤ p.length) (hr : p.rows ≤ M) (hcol : p.columns ≤ M) (hen : p.entry ≤ M)
    (hfl : (encNats (varRows p.length)).length + (encNats p.flat).length ≤ M) :
    cost (.seq (.rep .outer variableCmd) (.seq headerCmd (.seq (.each .entry .flat entryCmd)
      (.clr .entry))) : Program) p.toSt ≤
      M * (80 * (M + 1) ^ 3 + 1) + M * (16 * M + 31) + 40 * M + 31 := by
  have hc' : p.code = p.toSt.regs .outer + p.toSt.regs .outer := by
    show p.code = p.outer + p.outer
    rw [hc, ho]
  have hV := repCost_variable p.length (p.toSt.regs .outer) p rfl hc'
    (by show p.outer ≤ p.length; omega)
  have hVM : p.toSt.regs .outer * (16 * p.length + 30 + 1) ≤ M * (16 * M + 31) :=
    Nat.mul_le_mul (by show p.outer ≤ M; omega) (by omega)
  rw [cost_seq, cost_rep, eval_rep, repSem_variable (p.toSt.regs .outer) p rfl hc']
  refine add_le_of hV (cost_headerPart M _ hb hf he rfl hi hlen hcl hr hcol hen ?_) ?_
  · show (encNats p.current).length + (encNats (varRows p.outer ++ p.flat)).length ≤ M
    rw [ho, hcur, encNats_nil, encNats_append, List.length_append]
    simp only [List.length_nil]
    omega
  · omega

theorem cost_patternCmd (N m : ℕ) (S : List ℕ) (M : ℕ) (hN : 2 * N + 2 ≤ M) (hm : m ≤ N)
    (hS : (encNats (varRows N)).length + (encNats S).length ≤ M) :
    cost patternCmd (startState N m S).toSt ≤
      M * (80 * (M + 1) ^ 3 + 1) + M * (16 * M + 31) + 8 * (M + 1) ^ 2 + 60 * M + 40 := by
  have h1 := cost_revL (q := Store.stack) (q' := Store.flat) (t := Store.buffer) (R := Register)
    (by decide) (by decide) Register.code (startState N m S).toSt (M := M) (Nat.zero_le _)
    (by show (encNats S).length ≤ M; omega)
    (by show (encNats []).length ≤ M; simp [encNats_nil])
    (by show (encNats []).length ≤ M; simp [encNats_nil])
  have hS' : (encNats (varRows N)).length + (encNats S.reverse).length ≤ M := by
    rw [encNats_length S.reverse, List.sum_reverse, List.length_reverse, ← encNats_length S]
    exact hS
  have e1 : eval (revL .stack .flat .buffer .code : Program) (startState N m S).toSt =
      (⟨N, m, 0, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState).toSt :=
    eval_revL_flat _
  have e2 : eval (mov .code .length : Program)
      (⟨N, m, 0, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState).toSt =
      (⟨N, m, N, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState).toSt :=
    eval_mov_code _
  have e3 : eval (.add .code .length : Program)
      (⟨N, m, N, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState).toSt =
      (⟨N, m, N + N, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState).toSt :=
    eval_add_code _
  have e4 : eval (mov .outer .length : Program)
      (⟨N, m, N + N, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState).toSt =
      (⟨N, m, N + N, 0, 0, N, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState).toSt :=
    eval_mov_outer _
  have h2 := cost_variablePart M
    (⟨N, m, N + N, 0, 0, N, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ : PatternState)
    rfl rfl rfl rfl rfl rfl rfl hN hm (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hS'
  rw [patternCmd, cost_seq, e1, cost_seq, e2, cost_seq, e3, cost_seq, e4,
    cost_mov_eq (r := Register.code) (a := Register.length) (by decide), cost_add_eq,
    cost_mov_eq (r := Register.outer) (a := Register.length) (by decide)]
  have r1 : (⟨N, m, 0, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ :
      PatternState).toSt.regs .code = 0 := rfl
  have r2 : (⟨N, m, 0, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ :
      PatternState).toSt.regs .length = N := rfl
  have r3 : (⟨N, m, N, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ :
      PatternState).toSt.regs .length = N := rfl
  have r4 : (⟨N, m, N + N, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ :
      PatternState).toSt.regs .outer = 0 := rfl
  have r5 : (⟨N, m, N + N, 0, 0, 0, 0, 0, 0, 0, S, S.reverse, [], [], []⟩ :
      PatternState).toSt.regs .length = N := rfl
  rw [r1, r2, r3, r4, r5]
  omega

end B0104
