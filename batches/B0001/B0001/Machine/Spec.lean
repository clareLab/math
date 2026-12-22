import B0001.TM2.Block
import B0001.TM2.Unary

noncomputable section

namespace B0001.Univ

open Turing B0001.TM2Block

theorem iterate_trans {α : Type} {f : α → α} {a b c : α} {m n : ℕ} (h1 : f^[m] a = b)
    (h2 : f^[n] b = c) : f^[n + m] a = c := by
  rw [Function.iterate_add_apply, h1, h2]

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

theorem step_halted (P : Prog) (c : Cfg) (h : c.pc = none) : step P c = c := by
  unfold step; rw [h]

theorem runFor_succ (P : Prog) (e : List ℕ) (f : ℕ) :
    runFor P e (f + 1) = step P (runFor P e f) := by
  unfold runFor; rw [Function.iterate_succ_apply']

theorem runFor_halted (P : Prog) (e : List ℕ) {f : ℕ} (h : (runFor P e f).pc = none) :
    ∀ g, f ≤ g → runFor P e g = runFor P e f := by
  intro g hg
  induction g with
  | zero => rw [Nat.le_zero.1 hg]
  | succ g ih =>
      rcases Nat.lt_or_ge f (g + 1) with hlt | hge
      · have e1 := ih (by omega)
        rw [runFor_succ, e1, step_halted _ _ h]
      · rw [show g + 1 = f by omega]

theorem HaltsWithin.mono {P : Prog} {e : List ℕ} {f g : ℕ} {o : List ℕ}
    (h : HaltsWithin P e f o) (hfg : f ≤ g) : HaltsWithin P e g o := by
  obtain ⟨h1, h2⟩ := h
  rw [HaltsWithin, runFor_halted P e h1 g hfg]
  exact ⟨h1, h2⟩

def wNum (n : ℕ) : List Bool := List.replicate n true ++ [false]

def wList (ns : List ℕ) : List Bool := (ns.flatMap fun n => true :: wNum n) ++ [false]

def wInstr : Instr → List Bool
  | .halt => wNum 0
  | .jump m => wNum 1 ++ wNum m
  | .push k s m => wNum 2 ++ wNum k ++ wNum s ++ wNum m
  | .pop k e tbl => wNum 3 ++ wNum k ++ wNum e ++ wList tbl

def toWord (P : Prog) : List Bool := P.flatMap wInstr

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
      grind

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

theorem ofWord_ne (w : List Bool) (h : w ≠ []) :
    ofWord w = (rInstr w).1 :: ofWord (rInstr w).2 := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [ofWord]

theorem rNum_wNum (n : ℕ) (r : List Bool) : rNum (wNum n ++ r) = (n, r) := by
  induction n with
  | zero => simp [wNum, rNum]
  | succ n ih =>
      simp only [wNum, List.replicate_succ, List.cons_append] at ih ⊢
      rw [rNum, ih]

theorem rList_wList (ns : List ℕ) (r : List Bool) : rList (wList ns ++ r) = (ns, r) := by
  induction ns with
  | nil => simp [wList, rList]
  | cons n ns ih =>
      simp only [wList, List.flatMap_cons, List.append_assoc, List.cons_append] at ih ⊢
      rw [rList, rNum_wNum]
      simp only [ih]

theorem rInstr_wInstr (i : Instr) (r : List Bool) : rInstr (wInstr i ++ r) = (i, r) := by
  cases i with
  | halt => simp [wInstr, rInstr, rNum_wNum]
  | jump m => simp [wInstr, rInstr, rNum_wNum]
  | push k s m => simp [wInstr, rInstr, rNum_wNum]
  | pop k e tbl => simp [wInstr, rInstr, rNum_wNum, rList_wList]

theorem wInstr_ne (i : Instr) : wInstr i ≠ [] := by
  cases i <;> simp [wInstr, wNum]

theorem ofWord_toWord (P : Prog) : ofWord (toWord P) = P := by
  induction P with
  | nil => simp [toWord, ofWord]
  | cons i P ih =>
      have hne : wInstr i ++ toWord P ≠ [] := by simp [wInstr_ne]
      have e : toWord (i :: P) = wInstr i ++ toWord P := by simp [toWord]
      rw [e, ofWord_ne _ hne, rInstr_wInstr, ih]

def ulist (ns : List ℕ) : List Bool := ns.flatMap wNum

def resBits (c : Cfg) : List Bool :=
  match c.pc with
  | none => true :: ulist (c.stk 1)
  | some _ => [false]

def bitCode (b : Bool) : ℕ := if b then 1 else 0

def pairCode (x y : List Bool) : List ℕ := x.map bitCode ++ y.map fun b => 2 + bitCode b

def decodeBits (o : List ℕ) : List Bool := o.map fun n => decide (n ≠ 0)

theorem decodeBits_bitCode (x : List Bool) : decodeBits (x.map bitCode) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
      simp only [decodeBits, List.map_cons, List.map_map] at ih ⊢
      cases b <;> simp_all [bitCode]

theorem bitCode_injective : Function.Injective bitCode := by decide

def CompileSpec : Prop :=
  ∀ (tm : FinTM2) (E F : Type) (ei : E → ℕ) (fi : F → ℕ), Function.Injective ei →
    Function.Injective fi → ∀ (eIn : tm.Γ tm.k₀ ≃ E) (eOut : tm.Γ tm.k₁ ≃ F),
      ∃ (P : Prog) (c : ℕ), c ≤ (toWord P).length ∧ ∀ (x : List E) (y : List F) (t : ℕ),
        Nonempty (TM2OutputsInTime tm (x.map eIn.symm) (some (y.map eOut.symm)) t) →
          HaltsWithin P (x.map ei) (c * (t + x.length + 1)) (y.map fi)

def VCode (V : List Bool × List Bool → Bool) (vcode : List Bool) : Prop :=
  ∃ c q : ℕ, ∀ x y : List Bool,
    HaltsWithin (ofWord vcode) (pairCode x y) (c * (x.length + y.length + 1) ^ q)
      [bitCode (V (x, y))]

abbrev UK : Type := Fin 64

namespace UK
def inp : UK := 0
def out : UK := 1
def desc : UK := 2
def ext : UK := 3
def clock : UK := 4
def res : UK := 5
def st : UK := 6
def aux : UK := 7
def sk : UK := 8
def sv : UK := 9
def sflag : UK := 10
def lbl : UK := 11
def ftag : UK := 12
def fa : UK := 13
def fb : UK := 14
def fc : UK := 15
def rs (j : Fin 8) : UK := ⟨24 + j.val, by omega⟩
def ms (j : Fin 12) : UK := ⟨32 + j.val, by omega⟩
def ws (j : Fin 20) : UK := ⟨44 + j.val, by omega⟩
end UK

def IFree (j : UK) : Prop := 6 ≤ j.val ∧ j.val < 44

instance (j : UK) : Decidable (IFree j) := by unfold IFree; infer_instance

def SFree (j : UK) : Prop := 16 ≤ j.val ∧ j.val < 24

instance (j : UK) : Decidable (SFree j) := by unfold SFree; infer_instance

def RFree (j : UK) : Prop := 24 ≤ j.val ∧ j.val < 32

instance (j : UK) : Decidable (RFree j) := by unfold RFree; infer_instance

def encSym (s : ℕ) : List Bool := List.replicate (s + 1) true ++ [false]

def encSeg (l : List ℕ) : List Bool := l.flatMap encSym ++ [false]

def encStacks (s : ℕ → List ℕ) (m : ℕ) : List Bool := (List.range m).flatMap fun j => encSeg (s j)

def StacksRep (s : ℕ → List ℕ) (w : List Bool) : Prop :=
  ∃ m, (∀ j, m ≤ j → s j = []) ∧ w = encStacks s m

structure Stacks where
  push : Block UK (Option Bool)
  pop : Block UK (Option Bool)
  a : ℕ
  d : ℕ
  push_spec : ∀ (S : UK → List Bool) (s : ℕ → List ℕ) (k c : ℕ),
    StacksRep s (S UK.st) → S UK.aux = [] → S UK.sk = u k → S UK.sv = u c →
    (∀ j, SFree j → S j = []) →
    ∃ w, StacksRep (Function.update s k (c :: s k)) w ∧ w.length ≤ (S UK.st).length + k + c + 3 ∧
      RunsLe push none S none
        (fun j => if j = UK.st then w else if j = UK.sk ∨ j = UK.sv then [] else S j)
        (a * ((S UK.st).length + k + c + 1) ^ d)
  pop_spec : ∀ (S : UK → List Bool) (s : ℕ → List ℕ) (k : ℕ),
    StacksRep s (S UK.st) → S UK.aux = [] → S UK.sk = u k → S UK.sv = [] → S UK.sflag = [] →
    (∀ j, SFree j → S j = []) →
    ∃ w, StacksRep (Function.update s k (s k).tail) w ∧ w.length ≤ (S UK.st).length + k + 1 ∧
      RunsLe pop none S none
        (fun j => if j = UK.st then w else if j = UK.sk then []
          else if j = UK.sv then u ((s k).headD 0)
          else if j = UK.sflag then [!(s k).isEmpty] else S j)
        (a * ((S UK.st).length + k + 1) ^ d)

def fieldsOf : Instr → ℕ × ℕ × ℕ × ℕ
  | .halt => (0, 0, 0, 0)
  | .jump m => (1, m, 0, 0)
  | .push k s m => (2, k, s, m)
  | .pop k e _ => (3, k, e, 0)

def tblOf : Instr → List ℕ
  | .pop _ _ tbl => tbl
  | _ => []

def instrAt (p : List Bool) (n : ℕ) : Instr := (ofWord p).getD n .halt

structure Decoder where
  decodeInstr : Block UK (Option Bool)
  lookup : Block UK (Option Bool)
  a : ℕ
  d : ℕ
  decodeInstr_spec : ∀ (S : UK → List Bool) (p : List Bool) (n : ℕ),
    S UK.desc = p → S UK.lbl = u n → S UK.ftag = [] → S UK.fa = [] → S UK.fb = [] →
    S UK.fc = [] → (∀ j, RFree j → S j = []) →
    RunsLe decodeInstr none S none
      (fun j => if j = UK.ftag then u (fieldsOf (instrAt p n)).1
        else if j = UK.fa then u (fieldsOf (instrAt p n)).2.1
        else if j = UK.fb then u (fieldsOf (instrAt p n)).2.2.1
        else if j = UK.fc then u (fieldsOf (instrAt p n)).2.2.2 else S j)
      (a * (p.length + n + 1) ^ d)
  lookup_spec : ∀ (S : UK → List Bool) (p : List Bool) (n c : ℕ),
    S UK.desc = p → S UK.lbl = u n → S UK.sv = u c → S UK.fc = [] →
    (∀ j, RFree j → S j = []) →
    RunsLe lookup none S none
      (fun j => if j = UK.fc then u ((tblOf (instrAt p n)).getD c 0) else S j)
      (a * (p.length + n + c + 1) ^ d)

def simOut (S : UK → List Bool) (c : Cfg) : UK → List Bool :=
  fun j => if j = UK.ext ∨ j = UK.clock then [] else if j = UK.res then resBits c else S j

structure Simulator where
  F : Block UK (Option Bool)
  H : Block UK (Option Bool)
  a : ℕ
  d : ℕ
  F_spec : ∀ (S : UK → List Bool) (p : List Bool) (e : List ℕ) (f : ℕ),
    S UK.desc = p → S UK.ext = ulist e → S UK.clock = u f → S UK.res = [] →
    (∀ j, IFree j → S j = []) →
    RunsLe F none S none (simOut S (runFor (ofWord p) e f))
      (a * (p.length + (ulist e).length + f + 1) ^ d)
  H_spec : ∀ (S : UK → List Bool) (p : List Bool) (e : List ℕ) (f : ℕ),
    S UK.desc = p → S UK.ext = ulist e → S UK.clock = [] → S UK.res = [] →
    (∀ j, IFree j → S j = []) → (runFor (ofWord p) e f).pc = none →
    RunsLe H none S none (simOut S (runFor (ofWord p) e f))
      (a * (p.length + (ulist e).length + f + 1) ^ d)

end B0001.Univ
