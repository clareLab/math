import Mathlib

namespace B0001.Statements.Stack

inductive Instr
  | halt
  | jump (m : ℕ)
  | push (k s m : ℕ)
  | pop (k e : ℕ) (tbl : List ℕ)

abbrev Prog : Type := List Instr

structure Cfg where
  pc : Option ℕ
  stk : ℕ → List ℕ

def step (P : Prog) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
      match P.getD n .halt with
      | .halt => ⟨none, c.stk⟩
      | .jump m => ⟨some m, c.stk⟩
      | .push k s m => ⟨some m, Function.update c.stk k (s :: c.stk k)⟩
      | .pop k e tbl =>
          match c.stk k with
          | [] => ⟨some e, c.stk⟩
          | s :: r => ⟨some (tbl.getD s 0), Function.update c.stk k r⟩

def init (e : List ℕ) : Cfg := ⟨some 0, fun k => if k = 0 then e else []⟩

def runFor (P : Prog) (e : List ℕ) (f : ℕ) : Cfg := (step P)^[f] (init e)

def HaltsWithin (P : Prog) (e : List ℕ) (f : ℕ) (o : List ℕ) : Prop :=
  (runFor P e f).pc = none ∧ (runFor P e f).stk 1 = o

def rNum : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: r => (0, r)
  | true :: r => ((rNum r).1 + 1, (rNum r).2)

theorem rNum_len : ∀ r : List Bool, (rNum r).2.length ≤ r.length
  | [] => le_refl _
  | false :: _ => Nat.le_succ _
  | true :: r => Nat.le_succ_of_le (rNum_len r)

theorem rNum_lt : ∀ r : List Bool, r ≠ [] → (rNum r).2.length < r.length
  | [], h => absurd rfl h
  | false :: _, _ => Nat.lt_succ_self _
  | true :: r, _ => Nat.lt_succ_of_le (rNum_len r)

def rList : List Bool → List ℕ × List Bool
  | [] => ([], [])
  | false :: r => ([], r)
  | true :: r => ((rNum r).1 :: (rList (rNum r).2).1, (rList (rNum r).2).2)
termination_by l => l.length
decreasing_by all_goals simp_wf; have := rNum_len r; omega

theorem rList_len (r : List Bool) : (rList r).2.length ≤ r.length := by
  induction r using rList.induct with
  | case1 => simp [rList]
  | case2 r => simp [rList]
  | case3 r ih =>
      rw [rList]
      have := rNum_len r
      simp only [List.length_cons]
      omega

def rInstr (r : List Bool) : Instr × List Bool :=
  match (rNum r).1 with
  | 1 => (.jump (rNum (rNum r).2).1, (rNum (rNum r).2).2)
  | 2 => (.push (rNum (rNum r).2).1 (rNum (rNum (rNum r).2).2).1
            (rNum (rNum (rNum (rNum r).2).2).2).1,
          (rNum (rNum (rNum (rNum r).2).2).2).2)
  | 3 => (.pop (rNum (rNum r).2).1 (rNum (rNum (rNum r).2).2).1
            (rList (rNum (rNum (rNum r).2).2).2).1,
          (rList (rNum (rNum (rNum r).2).2).2).2)
  | _ => (.halt, (rNum r).2)

theorem rInstr_lt (r : List Bool) (h : r ≠ []) : (rInstr r).2.length < r.length := by
  have h0 := rNum_lt r h
  have h1 := rNum_len (rNum r).2
  have h2 := rNum_len (rNum (rNum r).2).2
  have h3 := rNum_len (rNum (rNum (rNum r).2).2).2
  have h4 := rList_len (rNum (rNum (rNum r).2).2).2
  unfold rInstr
  split <;> simp only <;> omega

def ofWord : List Bool → Prog
  | [] => []
  | b :: r => (rInstr (b :: r)).1 :: ofWord (rInstr (b :: r)).2
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  have h := rInstr_lt (b :: r) (List.cons_ne_nil b r)
  simp only [List.length_cons] at h
  omega

def bitCode (b : Bool) : ℕ := if b then 1 else 0

def decodeBits (o : List ℕ) : List Bool := o.map fun n => decide (n ≠ 0)

end B0001.Statements.Stack
