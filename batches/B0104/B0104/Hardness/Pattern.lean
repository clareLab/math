module

public import B0104.Hardness.Machine

@[expose] public section

namespace B0104

open B0016.Poly B0016.Poly.Cmd

structure PatternState where
  length : ℕ
  clauses : ℕ
  code : ℕ
  rows : ℕ
  columns : ℕ
  outer : ℕ
  inner : ℕ
  found : ℕ
  entry : ℕ
  element : ℕ
  stack : List ℕ
  flat : List ℕ
  current : List ℕ
  buffer : List ℕ
  out : List Bool

namespace PatternState

def registers (p : PatternState) : Register → ℕ
  | .length => p.length
  | .clauses => p.clauses
  | .code => p.code
  | .rows => p.rows
  | .columns => p.columns
  | .outer => p.outer
  | .inner => p.inner
  | .found => p.found
  | .entry => p.entry
  | .element => p.element
  | _ => 0

def stores (p : PatternState) : Store → List ℕ
  | .stack => p.stack
  | .flat => p.flat
  | .current => p.current
  | .buffer => p.buffer

def toSt (p : PatternState) : St Register Store := ⟨p.registers, p.stores, [], p.out⟩

end PatternState

macro "pattern_ext" : tactic => `(tactic| (refine St_eq (fun r => ?_) (fun q => ?_) rfl ?_ <;>
  (try cases r) <;> (try cases q) <;>
  simp [eval, mov, setC, u, Function.update_apply, PatternState.toSt, PatternState.registers,
    PatternState.stores] <;> (try split_ifs) <;> omega))

theorem update_outer (p : PatternState) (k : ℕ) :
    ({ p.toSt with regs := Function.update p.toSt.regs .outer k } : St Register Store) =
      { p with outer := k }.toSt := by
  pattern_ext

theorem update_inner (p : PatternState) (k : ℕ) :
    ({ p.toSt with regs := Function.update p.toSt.regs .inner k } : St Register Store) =
      { p with inner := k }.toSt := by
  pattern_ext

theorem update_entry_flat (p : PatternState) (n : ℕ) (ns : List ℕ) :
    ({ p.toSt with
        regs := Function.update p.toSt.regs .entry n,
        lists := Function.update p.toSt.lists .flat ns } : St Register Store) =
      { p with entry := n, flat := ns }.toSt := by
  pattern_ext

theorem update_element_buffer (p : PatternState) (n : ℕ) (ns : List ℕ) :
    ({ p.toSt with
        regs := Function.update p.toSt.regs .element n,
        lists := Function.update p.toSt.lists .buffer ns } : St Register Store) =
      { p with element := n, buffer := ns }.toSt := by
  pattern_ext

theorem update_buffer_current (p : PatternState) :
    ({ p.toSt with lists := Function.update p.toSt.lists .buffer (p.toSt.lists .current) } :
      St Register Store) = { p with buffer := p.current }.toSt := by
  pattern_ext

theorem eval_addC_code (p : PatternState) :
    eval (.addC .code 1 : Program) p.toSt = { p with code := p.code + 1 }.toSt := by
  pattern_ext

theorem eval_push_current (p : PatternState) :
    eval (.push .current .entry : Program) p.toSt =
      { p with current := p.entry :: p.current }.toSt := by
  pattern_ext

theorem eval_clr_element (p : PatternState) :
    eval (.clr .element : Program) p.toSt = { p with element := 0 }.toSt := by
  pattern_ext

theorem eval_clr_entry (p : PatternState) :
    eval (.clr .entry : Program) p.toSt = { p with entry := 0 }.toSt := by
  pattern_ext

theorem eval_mov_code (p : PatternState) :
    eval (mov .code .length : Program) p.toSt = { p with code := p.length }.toSt := by
  pattern_ext

theorem eval_add_code (p : PatternState) :
    eval (.add .code .length : Program) p.toSt = { p with code := p.code + p.length }.toSt := by
  pattern_ext

theorem eval_mov_outer (p : PatternState) :
    eval (mov .outer .length : Program) p.toSt = { p with outer := p.length }.toSt := by
  pattern_ext

theorem eval_row_start (p : PatternState) :
    eval (mov .inner .columns : Program) (eval (setC .code 1) p.toSt) =
      { p with code := 1, inner := p.columns }.toSt := by
  pattern_ext

theorem eval_row_end (p : PatternState) :
    eval (.seq (.clr .code) (.wipe .current) : Program) p.toSt =
      { p with code := 0, current := [] }.toSt := by
  pattern_ext

theorem eval_revL_flat (p : PatternState) :
    eval (revL .stack .flat .buffer .code : Program) p.toSt =
      { p with code := 0, buffer := [], flat := p.stack.reverse }.toSt := by
  rw [eval_revL (q := Store.stack) (q' := Store.flat) (t := Store.buffer) (by decide)
    (by decide)]
  pattern_ext

theorem eval_matchCmd (p : PatternState) :
    eval matchCmd p.toSt =
      { p with found := p.found + if p.element = p.code then 1 else 0 }.toSt := by
  rw [matchCmd, eval_seq, eval_seq, eval_cmpEq (r := Register.equal) (a := Register.element)
    (b := Register.code) (t := Register.scratch) (by decide) (by decide) (by decide)]
  by_cases h : p.element = p.code <;>
    (refine St_eq (fun r => ?_) (fun q => ?_) ?_ ?_ <;> (try cases r) <;> (try cases q) <;>
      simp [eval, h, PatternState.toSt, PatternState.registers, PatternState.stores])

theorem eachSem_match : ∀ (l : List ℕ) (p : PatternState), p.buffer = l →
    eachSem (eval matchCmd) .element .buffer l p.toSt =
      { p with
        buffer := [], element := l.getLastD p.element,
        found := p.found + l.count p.code }.toSt
  | [], p, h => by
    rw [eachSem]
    refine congrArg PatternState.toSt ?_
    cases p
    simp_all
  | n :: ns, p, h => by
    rw [eachSem, update_element_buffer, eval_matchCmd, eachSem_match ns]
    · refine congrArg PatternState.toSt ?_
      cases p
      simp only at h
      subst h
      simp only [List.getLastD_cons]
      simp [List.count_cons]
      split_ifs <;> omega
    · rfl

theorem eval_memberCmd (p : PatternState) (hb : p.buffer = []) (hf : p.found = 0) :
    eval memberCmd p.toSt =
      { p with element := 0, out := decide (p.code ∈ p.current) :: p.out }.toSt := by
  obtain ⟨length, clauses, code, rows, columns, outer, inner, found, entry, element, stack, flat,
    current, buffer, out⟩ := p
  simp only at hb hf
  subst hb hf
  rw [memberCmd, eval_seq, eval_setL (q := Store.current) (q' := Store.buffer) (by decide),
    update_buffer_current, eval_seq, eval_each, eachSem_match, eval_seq, eval_clr_element,
    eval_seq, eval_ifZ]
  · split_ifs with hz
    · change 0 + List.count code current = 0 at hz
      rw [Nat.zero_add] at hz
      rw [decide_eq_false (List.count_eq_zero.1 hz)]
      pattern_ext
    · change ¬ 0 + List.count code current = 0 at hz
      rw [Nat.zero_add] at hz
      rw [decide_eq_true (List.count_pos_iff.1 (Nat.pos_of_ne_zero hz))]
      pattern_ext
  · rfl

theorem eval_columnCmd (p : PatternState) (hb : p.buffer = []) (hf : p.found = 0) :
    eval columnCmd p.toSt = { p with
      element := 0, code := p.code + 1,
      out := decide (p.code ∈ p.current) :: p.out }.toSt := by
  rw [columnCmd, eval_seq, eval_memberCmd p hb hf]
  exact eval_addC_code _

theorem eval_entryCmd (s : St Register Store) :
    eval entryCmd s =
      if s.regs .entry = 0 then eval rowCmd s else eval (.push .current .entry) s := rfl

def memberBits (cur : List ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | c, k + 1 => decide (c ∈ cur) :: memberBits cur (c + 1) k

theorem repSem_row : ∀ (k : ℕ) (p : PatternState), p.inner = k → p.buffer = [] →
    p.found = 0 → p.element = 0 →
    repSem (eval columnCmd) .inner k p.toSt =
      { p with
        inner := 0, code := p.code + k,
        out := (memberBits p.current p.code k).reverse ++ p.out }.toSt
  | 0, p, h, _, _, _ => by
    rw [repSem]
    refine congrArg PatternState.toSt ?_
    cases p
    simp_all [memberBits]
  | k + 1, p, h, hb, hf, he => by
    rw [repSem, update_inner, eval_columnCmd, repSem_row k]
    · refine congrArg PatternState.toSt ?_
      cases p
      simp_all [memberBits]
      omega
    all_goals first | rfl | assumption

theorem eval_rowCmd (p : PatternState) (hb : p.buffer = []) (hf : p.found = 0)
    (he : p.element = 0) :
    eval rowCmd p.toSt =
      { p with
        code := 0, inner := 0, current := [],
        out := (memberBits p.current 1 p.columns).reverse ++ p.out }.toSt := by
  rw [rowCmd, eval_seq, eval_seq, eval_row_start, eval_seq, eval_rep, repSem_row]
  · exact (eval_row_end _).trans rfl
  all_goals first | rfl | assumption

def emitRows (C : ℕ) : List ℕ → List ℕ → List Bool
  | _, [] => []
  | cur, 0 :: ns => memberBits cur 1 C ++ emitRows C [] ns
  | cur, (n + 1) :: ns => emitRows C ((n + 1) :: cur) ns

def restCurrent : List ℕ → List ℕ → List ℕ
  | cur, [] => cur
  | _, 0 :: ns => restCurrent [] ns
  | cur, (n + 1) :: ns => restCurrent ((n + 1) :: cur) ns

theorem eachSem_rows (C : ℕ) : ∀ (l : List ℕ) (p : PatternState), p.flat = l →
    p.buffer = [] → p.found = 0 → p.element = 0 → p.code = 0 → p.inner = 0 → p.columns = C →
    eachSem (eval entryCmd) .entry .flat l p.toSt =
      { p with
        flat := [], entry := l.getLastD p.entry, current := restCurrent p.current l,
        out := (emitRows C p.current l).reverse ++ p.out }.toSt
  | [], p, h, _, _, _, _, _, _ => by
    rw [eachSem]
    refine congrArg PatternState.toSt ?_
    cases p
    simp_all [emitRows, restCurrent]
  | 0 :: ns, p, h, hb, hf, he, hc, hi, hC => by
    rw [eachSem, update_entry_flat, eval_entryCmd]
    split_ifs with hz
    · rw [eval_rowCmd, eachSem_rows C ns]
      · refine congrArg PatternState.toSt ?_
        cases p
        rw [List.getLastD_cons]
        simp_all [emitRows, restCurrent]
      all_goals first | rfl | assumption
    · exact absurd rfl hz
  | (n + 1) :: ns, p, h, hb, hf, he, hc, hi, hC => by
    rw [eachSem, update_entry_flat, eval_entryCmd]
    split_ifs with hz
    · exact absurd hz (Nat.succ_ne_zero n)
    · rw [eval_push_current, eachSem_rows C ns]
      · refine congrArg PatternState.toSt ?_
        cases p
        rw [List.getLastD_cons]
        simp_all [emitRows, restCurrent]
      all_goals first | rfl | assumption

def varRows (k : ℕ) : List ℕ := (List.range k).flatMap fun v => [v + v + 1, v + v + 2, 0]

theorem eval_variableCmd (p : PatternState) (k : ℕ) (h : p.code = k + 1 + (k + 1)) :
    eval variableCmd p.toSt =
      { p with code := k + k, flat := (k + k + 1) :: (k + k + 2) :: 0 :: p.flat }.toSt := by
  cases p
  simp only at h
  subst h
  rw [variableCmd]
  pattern_ext

theorem repSem_variable : ∀ (k : ℕ) (p : PatternState), p.outer = k → p.code = k + k →
    repSem (eval variableCmd) .outer k p.toSt =
      { p with outer := 0, code := 0, flat := varRows k ++ p.flat }.toSt
  | 0, p, h1, h2 => by
    rw [repSem]
    refine congrArg PatternState.toSt ?_
    cases p
    simp_all [varRows]
  | k + 1, p, h1, h2 => by
    rw [repSem, update_outer, eval_variableCmd _ k, repSem_variable k]
    · refine congrArg PatternState.toSt ?_
      cases p
      simp_all [varRows, List.range_succ]
    all_goals first | rfl | assumption

theorem eval_headerCmd (p : PatternState) :
    eval headerCmd p.toSt =
      { p with
        rows := p.length + p.clauses, columns := p.length + p.length,
        out := false :: false :: (List.replicate p.length true ++ false ::
          (List.replicate (p.length + p.length) true ++ false ::
            (List.replicate (p.length + p.clauses) true ++ p.out))) }.toSt := by
  rw [headerCmd]
  pattern_ext

def startState (N m : ℕ) (S : List ℕ) : PatternState :=
  ⟨N, m, 0, 0, 0, 0, 0, 0, 0, 0, S, [], [], [], []⟩

def finalState (N m : ℕ) (S : List ℕ) : PatternState :=
  ⟨N, m, 0, N + m, N + N, 0, 0, 0, 0, 0, S, [], restCurrent [] (varRows N ++ S.reverse), [],
    (emitRows (N + N) [] (varRows N ++ S.reverse)).reverse ++ false :: false ::
      (List.replicate N true ++ false :: (List.replicate (N + N) true ++ false ::
        List.replicate (N + m) true))⟩

theorem eval_patternCmd (N m : ℕ) (S : List ℕ) :
    eval patternCmd (startState N m S).toSt = (finalState N m S).toSt := by
  rw [patternCmd, eval_seq, eval_revL_flat, eval_seq, eval_mov_code, eval_seq, eval_add_code,
    eval_seq, eval_mov_outer, eval_seq, eval_rep, repSem_variable, eval_seq,
    eval_headerCmd, eval_seq, eval_each, eachSem_rows (N + N), eval_clr_entry]
  · refine congrArg PatternState.toSt ?_
    simp [startState, finalState, PatternState.toSt, PatternState.registers,
      PatternState.stores]
  all_goals rfl

theorem finalState_out (N m : ℕ) (S : List ℕ) :
    (finalState N m S).toSt.outr.reverse =
      List.replicate (N + m) true ++ false :: (List.replicate (N + N) true ++ false ::
        (List.replicate N true ++ false :: false ::
          emitRows (N + N) [] (varRows N ++ S.reverse))) := by
  simp [finalState, PatternState.toSt]

end B0104
