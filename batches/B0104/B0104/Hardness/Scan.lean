module

public import B0104.Hardness.Machine
public import B0104.Hardness.Reduction

@[expose] public section

namespace B0104

open B0016.Poly B0016.Poly.Cmd B0001.Statements.Logic B0001.Statements.PNP

@[ext]
structure ScanState where
  length : ℕ
  parity : ℕ
  pending : ℕ
  index : ℕ
  failure : ℕ
  nonempty : ℕ
  clauses : ℕ
  stack : List ℕ

def ScanState.registers (p : ScanState) : Register → ℕ
  | .length => p.length
  | .parity => p.parity
  | .pending => p.pending
  | .index => p.index
  | .failure => p.failure
  | .nonempty => p.nonempty
  | .clauses => p.clauses
  | _ => 0

def ScanState.stores (p : ScanState) : Store → List ℕ
  | .stack => p.stack
  | _ => []

def ScanState.toSt (p : ScanState) (bs : List Bool) : St Register Store :=
  ⟨p.registers, p.stores, bs, []⟩

def pairStep (p : ScanState) : Bool → Bool → ScanState
  | true, true => { p with index := p.index + 1 }
  | true, false => { p with stack := (2 * p.index + 1) :: p.stack, index := 0, nonempty := 1 }
  | false, true => { p with stack := (2 * p.index + 2) :: p.stack, index := 0, nonempty := 1 }
  | false, false =>
    if p.index = 0 then { p with stack := 0 :: p.stack, clauses := p.clauses + 1, nonempty := 0 }
    else { p with failure := 1 }

def scanStep (p : ScanState) (b : Bool) : ScanState :=
  if p.parity = 0 then { p with length := p.length + 1, parity := 1, pending := bitValue b }
  else { pairStep { p with length := p.length + 1, parity := 0 } (decide (p.pending ≠ 0)) b with
    pending := 0 }

def ScanState.start : ScanState := ⟨0, 0, 0, 0, 0, 0, 0, []⟩

theorem init_eq (x : List Bool) : (init x : St Register Store) = ScanState.start.toSt x := by
  refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
  · cases r <;> rfl
  · cases q <;> rfl

theorem eval_literalCmd (p : ScanState) (bs : List Bool) (o : ℕ) :
    eval (literalCmd o) (p.toSt bs) =
      { p with stack := (2 * p.index + o) :: p.stack, index := 0, nonempty := 1 }.toSt bs := by
  refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
  · cases r <;> simp [literalCmd, eval, mov, setC, ScanState.toSt, ScanState.registers]
  · cases q <;> simp [literalCmd, eval, mov, setC, ScanState.toSt, ScanState.stores,
      ScanState.registers, two_mul]

theorem eval_pairCmd (p : ScanState) (bs : List Bool) (a b : Bool) :
    eval (pairCmd a b) (p.toSt bs) = (pairStep p a b).toSt bs := by
  cases a <;> cases b
  · simp only [pairCmd]
    rw [eval_ifZ, show (p.toSt bs).regs .index = p.index from rfl]
    by_cases h : p.index = 0
    · have e : pairStep p false false =
          { p with stack := 0 :: p.stack, clauses := p.clauses + 1, nonempty := 0 } := by
        simp [pairStep, h]
      rw [ite_eq_left h, e]
      refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
      · cases r <;> simp [eval, ScanState.toSt, ScanState.registers]
      · cases q <;> simp [eval, ScanState.toSt, ScanState.stores, ScanState.registers]
    · have e : pairStep p false false = { p with failure := 1 } := by
        simp [pairStep, h]
      rw [ite_eq_right h, e]
      refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
      · cases r <;> simp [eval, setC, ScanState.toSt, ScanState.registers]
      · cases q <;> rfl
  · exact eval_literalCmd p bs 2
  · exact eval_literalCmd p bs 1
  · refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
    · cases r <;> simp [pairCmd, pairStep, eval, ScanState.toSt, ScanState.registers]
    · cases q <;> simp [pairCmd, pairStep, eval, ScanState.toSt, ScanState.stores]

theorem eval_bitCmd (p : ScanState) (bs : List Bool) (b : Bool) :
    eval (bitCmd b) (p.toSt bs) = (scanStep p b).toSt bs := by
  have e1 : eval (.addC .length 1 : Program) (p.toSt bs) =
      { p with length := p.length + 1 }.toSt bs := by
    refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
    · cases r <;> simp [eval, ScanState.toSt, ScanState.registers]
    · cases q <;> rfl
  rw [bitCmd, eval_seq, e1, eval_ifZ]
  have hr : (({ p with length := p.length + 1 } : ScanState).toSt bs).regs .parity = p.parity :=
    rfl
  rw [hr]
  by_cases h : p.parity = 0
  · rw [ite_eq_left h]
    refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
    · cases r <;> simp [eval, setC, scanStep, h, ScanState.toSt, ScanState.registers]
    · cases q <;> simp [eval, setC, scanStep, h, ScanState.toSt, ScanState.stores]
  · rw [ite_eq_right h]
    have e2 : eval (.clr .parity : Program) ({ p with length := p.length + 1 }.toSt bs) =
        { p with length := p.length + 1, parity := 0 }.toSt bs := by
      refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
      · cases r <;> simp [eval, ScanState.toSt, ScanState.registers]
      · cases q <;> rfl
    rw [eval_seq, e2, eval_seq, eval_ifZ]
    have e3 : ∀ a : Bool, eval (.clr .pending : Program)
        ((pairStep { p with length := p.length + 1, parity := 0 } a b).toSt bs) =
        { pairStep { p with length := p.length + 1, parity := 0 } a b with pending := 0 }.toSt
          bs := by
      intro a
      refine St_eq (fun r => ?_) (fun q => ?_) rfl rfl
      · cases r <;> simp [eval, ScanState.toSt, ScanState.registers]
      · cases q <;> rfl
    have hr' : (({ p with length := p.length + 1, parity := 0 } : ScanState).toSt bs).regs
        .pending = p.pending := rfl
    rw [hr']
    by_cases hp : p.pending = 0
    · rw [ite_eq_left hp, eval_pairCmd, e3, scanStep, ite_eq_right h]
      simp [hp]
    · rw [ite_eq_right hp, eval_pairCmd, e3, scanStep, ite_eq_right h]
      simp [hp]

theorem bitSem_scan : ∀ (x : List Bool) (p : ScanState),
    bitSem (eval (bitCmd false)) (eval (bitCmd true)) x (p.toSt x) = (x.foldl scanStep p).toSt []
  | [], _ => rfl
  | b :: bs, p => by
    simp only [bitSem]
    have e : ({ p.toSt (b :: bs) with inp := bs } : St Register Store) = p.toSt bs := rfl
    rw [e]
    have e' : (if b then eval (bitCmd true) else eval (bitCmd false)) (p.toSt bs) =
        (scanStep p b).toSt bs := by
      cases b <;> exact eval_bitCmd p bs _
    rw [e', bitSem_scan bs]
    rfl

theorem eval_scanCmd (x : List Bool) :
    eval scanCmd (init x) = (x.foldl scanStep ScanState.start).toSt [] := by
  rw [init_eq, scanCmd]
  exact bitSem_scan x ScanState.start

def literalCode (l : Lit) : ℕ := 2 * l.1 + (if l.2 then 1 else 2)

def codeList (φ : CNF) : List ℕ := φ.flatMap fun cl => cl.map literalCode ++ [0]

theorem foldl_pairs (p : ScanState) (hpar : p.parity = 0) (hpen : p.pending = 0) :
    ∀ v : ℕ, ((List.replicate v [true, true]).flatten).foldl scanStep p =
      { p with length := p.length + 2 * v, index := p.index + v }
  | 0 => by cases p; simp
  | v + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append]
    have e : [true, true].foldl scanStep p =
        { p with length := p.length + 2, index := p.index + 1 } := by
      obtain ⟨a, b, c, d, e, f, g, h⟩ := p
      simp only at hpar hpen
      subst hpar hpen
      simp [scanStep, pairStep, bitValue]
    rw [e, foldl_pairs _ (by simpa using hpar) (by simpa using hpen) v]
    apply ScanState.ext <;> simp <;> omega

theorem foldl_literal (l : Lit) (p : ScanState) (hpar : p.parity = 0) (hpen : p.pending = 0)
    (hidx : p.index = 0) : (encLit l).foldl scanStep p =
      { p with
        length := p.length + (encLit l).length, stack := literalCode l :: p.stack,
        nonempty := 1 } := by
  obtain ⟨v, b⟩ := l
  rw [encLit, List.foldl_append, foldl_pairs p hpar hpen]
  obtain ⟨a, b', c, d, e, f, g, h⟩ := p
  simp only at hpar hpen hidx
  subst hpar hpen hidx
  cases b <;> apply ScanState.ext <;>
    simp [scanStep, pairStep, bitValue, literalCode] <;> omega

theorem foldl_literals (p : ScanState) (hpar : p.parity = 0) (hpen : p.pending = 0)
    (hidx : p.index = 0) : ∀ cl : Clause, (cl.flatMap encLit).foldl scanStep p =
      { p with
        length := p.length + (cl.flatMap encLit).length,
        stack := (cl.map literalCode).reverse ++ p.stack,
        nonempty := if cl = [] then p.nonempty else 1 }
  | [] => by cases p; simp
  | l :: cl => by
    rw [List.flatMap_cons, List.foldl_append, foldl_literal l p hpar hpen hidx,
      foldl_literals _ (by simpa using hpar) (by simpa using hpen) (by simpa using hidx) cl]
    apply ScanState.ext <;> simp
    omega

theorem foldl_clause (p : ScanState) (hpar : p.parity = 0) (hpen : p.pending = 0)
    (hidx : p.index = 0) (cl : Clause) : (encClause cl).foldl scanStep p =
      { p with
        length := p.length + (encClause cl).length,
        stack := 0 :: ((cl.map literalCode).reverse ++ p.stack), clauses := p.clauses + 1,
        nonempty := 0 } := by
  rw [encClause, List.foldl_append, foldl_literals p hpar hpen hidx cl]
  obtain ⟨a, b, c, d, e, f, g, h⟩ := p
  simp only at hpar hpen hidx
  subst hpar hpen hidx
  apply ScanState.ext <;> simp [scanStep, pairStep, bitValue]
  omega

theorem foldl_encCNF : ∀ (φ : CNF) (p : ScanState), p.parity = 0 → p.pending = 0 →
    p.index = 0 → p.nonempty = 0 → (encCNF φ).foldl scanStep p =
      { p with
        length := p.length + (encCNF φ).length,
        stack := (codeList φ).reverse ++ p.stack, clauses := p.clauses + φ.length }
  | [], p, _, _, _, _ => by cases p; simp [encCNF, codeList]
  | cl :: φ, p, hpar, hpen, hidx, hne => by
    have e : encCNF (cl :: φ) = encClause cl ++ encCNF φ := by simp [encCNF]
    rw [e, List.foldl_append, foldl_clause p hpar hpen hidx cl,
      foldl_encCNF φ _ (by simpa using hpar) (by simpa using hpen) (by simpa using hidx)
        (by rfl)]
    apply ScanState.ext <;> simp [codeList, hne] <;> omega

def Consistent (w : Word) (p : ScanState) : Prop :=
  p.parity ≤ 1 ∧ p.pending ≤ 1 ∧ (p.failure = 0 → ∃ (φ : CNF) (cl : Clause),
    (p.nonempty = 0 → cl = []) ∧
      w = encCNF φ ++ cl.flatMap encLit ++ (List.replicate p.index [true, true]).flatten ++
        (if p.parity = 0 then [] else [decide (p.pending = 1)]))

theorem flatten_replicate_succ (k : ℕ) :
    (List.replicate (k + 1) [true, true]).flatten =
      (List.replicate k [true, true]).flatten ++ [true, true] := by
  rw [List.replicate_succ', List.flatten_append]
  simp

theorem encCNF_append (φ ψ : CNF) : encCNF (φ ++ ψ) = encCNF φ ++ encCNF ψ := by
  simp [encCNF]

theorem consistent_step (w : Word) (p : ScanState) (b : Bool) (h : Consistent w p) :
    Consistent (w ++ [b]) (scanStep p b) := by
  obtain ⟨a, par, pen, idx, fail, ne, m, st⟩ := p
  obtain ⟨hpar, hpen, hw⟩ := h
  simp only at hpar hpen hw
  have hpar' : par = 0 ∨ par = 1 := by omega
  have hpen' : pen = 0 ∨ pen = 1 := by omega
  rcases hpar' with rfl | rfl
  · refine ⟨by simp [scanStep], by cases b <;> simp [scanStep, bitValue], fun hf => ?_⟩
    simp only [scanStep, ite_true] at hf
    obtain ⟨φ, cl, hcl, rfl⟩ := hw hf
    refine ⟨φ, cl, by simpa [scanStep] using hcl, ?_⟩
    cases b <;> simp [scanStep, bitValue]
  · rcases hpen' with rfl | rfl
    · cases b
      · by_cases hi : idx = 0
        · subst hi
          refine ⟨by simp [scanStep, pairStep], by simp [scanStep, pairStep], fun hf => ?_⟩
          simp [scanStep, pairStep] at hf
          obtain ⟨φ, cl, -, rfl⟩ := hw hf
          refine ⟨φ ++ [cl], [], fun _ => rfl, ?_⟩
          simp [scanStep, pairStep, encCNF, encClause]
        · refine ⟨by simp [scanStep, pairStep, hi], by simp [scanStep, pairStep, hi],
            fun hf => ?_⟩
          simp [scanStep, pairStep, hi] at hf
      · refine ⟨by simp [scanStep, pairStep], by simp [scanStep, pairStep], fun hf => ?_⟩
        simp [scanStep, pairStep] at hf
        obtain ⟨φ, cl, -, rfl⟩ := hw hf
        refine ⟨φ, cl ++ [(idx, false)], by simp [scanStep, pairStep], ?_⟩
        simp [scanStep, pairStep, encLit]
    · cases b
      · refine ⟨by simp [scanStep, pairStep], by simp [scanStep, pairStep], fun hf => ?_⟩
        simp [scanStep, pairStep] at hf
        obtain ⟨φ, cl, -, rfl⟩ := hw hf
        refine ⟨φ, cl ++ [(idx, true)], by simp [scanStep, pairStep], ?_⟩
        simp [scanStep, pairStep, encLit]
      · refine ⟨by simp [scanStep, pairStep], by simp [scanStep, pairStep], fun hf => ?_⟩
        simp [scanStep, pairStep] at hf
        obtain ⟨φ, cl, hcl, rfl⟩ := hw hf
        refine ⟨φ, cl, by simpa [scanStep, pairStep] using hcl, ?_⟩
        simp [scanStep, pairStep, flatten_replicate_succ]

theorem consistent_foldl : ∀ (x w : Word) (p : ScanState), Consistent w p →
    Consistent (w ++ x) (x.foldl scanStep p)
  | [], w, p, h => by simpa using h
  | b :: x, w, p, h => by
    have := consistent_foldl x (w ++ [b]) (scanStep p b) (consistent_step w p b h)
    simpa using this

theorem scan_sound (x : Word) (hf : (x.foldl scanStep ScanState.start).failure = 0)
    (hpar : (x.foldl scanStep ScanState.start).parity = 0)
    (hidx : (x.foldl scanStep ScanState.start).index = 0)
    (hne : (x.foldl scanStep ScanState.start).nonempty = 0) : ∃ φ, encCNF φ = x := by
  have h := consistent_foldl x [] ScanState.start
    ⟨by simp [ScanState.start], by simp [ScanState.start], fun _ => ⟨[], [], fun _ => rfl,
      by simp [ScanState.start, encCNF]⟩⟩
  obtain ⟨-, -, hw⟩ := h
  obtain ⟨φ, cl, hcl, hx⟩ := hw hf
  rw [hcl hne, hidx, hpar] at hx
  exact ⟨φ, by simpa using hx.symm⟩

theorem scan_encCNF (φ : CNF) : (encCNF φ).foldl scanStep ScanState.start =
    ⟨(encCNF φ).length, 0, 0, 0, 0, 0, φ.length, (codeList φ).reverse⟩ := by
  rw [foldl_encCNF φ ScanState.start rfl rfl rfl rfl]
  simp [ScanState.start]

end B0104
