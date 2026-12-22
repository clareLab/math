import B0001.Machine.Spec
import B0001.Statements.StackProg

noncomputable section

namespace B0001.Univ

open Turing B0001.TM2Block

def ub_tr : Instr → B0001.Statements.Stack.Instr
  | .halt => .halt
  | .jump m => .jump m
  | .push k s m => .push k s m
  | .pop k e tbl => .pop k e tbl

def ub_cfg (c : Cfg) : B0001.Statements.Stack.Cfg := ⟨c.pc, c.stk⟩

theorem ub_rNum (r : List Bool) : B0001.Statements.Stack.rNum r = rNum r := by
  induction r with
  | nil => rfl
  | cons b r ih => cases b <;> simp only [B0001.Statements.Stack.rNum, rNum, ih]

theorem ub_rNum_eq : B0001.Statements.Stack.rNum = rNum := funext ub_rNum

theorem ub_rList (r : List Bool) : B0001.Statements.Stack.rList r = rList r := by
  induction r using rList.induct with
  | case1 => simp only [B0001.Statements.Stack.rList, rList]
  | case2 r => simp only [B0001.Statements.Stack.rList, rList]
  | case3 r ih => rw [B0001.Statements.Stack.rList, rList, ub_rNum_eq, ih]

theorem ub_rList_eq : B0001.Statements.Stack.rList = rList := funext ub_rList

theorem ub_rInstr (r : List Bool) :
    B0001.Statements.Stack.rInstr r = (ub_tr (rInstr r).1, (rInstr r).2) := by
  unfold B0001.Statements.Stack.rInstr rInstr
  rw [ub_rNum_eq, ub_rList_eq]
  aesop

theorem ub_rInstr_fst (r : List Bool) :
    (B0001.Statements.Stack.rInstr r).1 = ub_tr (rInstr r).1 := by
  simp only [ub_rInstr]

theorem ub_rInstr_snd (r : List Bool) :
    (B0001.Statements.Stack.rInstr r).2 = (rInstr r).2 := by
  simp only [ub_rInstr]

theorem ub_ofWord_le (n : ℕ) : ∀ w : List Bool, w.length ≤ n →
    B0001.Statements.Stack.ofWord w = (ofWord w).map ub_tr := by
  induction n with
  | zero =>
      intro w hw
      rcases w with _ | ⟨b, r⟩
      · simp only [B0001.Statements.Stack.ofWord, ofWord, List.map_nil]
      · simp at hw
  | succ n ih =>
      intro w hw
      rcases w with _ | ⟨b, r⟩
      · simp only [B0001.Statements.Stack.ofWord, ofWord, List.map_nil]
      · have hlt := rInstr_lt (b :: r) (List.cons_ne_nil b r)
        have hl : (rInstr (b :: r)).2.length ≤ n := by omega
        rw [B0001.Statements.Stack.ofWord, ofWord, ub_rInstr_fst, ub_rInstr_snd, List.map_cons,
          ih _ hl]

theorem ub_ofWord (w : List Bool) : B0001.Statements.Stack.ofWord w = (ofWord w).map ub_tr :=
  ub_ofWord_le w.length w le_rfl

theorem ub_getD : ∀ (P : Prog) (n : ℕ), (P.map ub_tr).getD n .halt = ub_tr (P.getD n .halt)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: P, n + 1 => ub_getD P n

theorem ub_step (P : Prog) (c : Cfg) :
    B0001.Statements.Stack.step (P.map ub_tr) (ub_cfg c) = ub_cfg (step P c) := by
  obtain ⟨pc, stk⟩ := c
  cases pc with
  | none => rfl
  | some n =>
      simp only [B0001.Statements.Stack.step, step, ub_cfg, ub_getD]
      cases P.getD n .halt with
      | halt => rfl
      | jump m => rfl
      | push k s m => rfl
      | pop k e tbl =>
          simp only [ub_tr]
          cases stk k <;> rfl

theorem ub_runFor_succ (P : B0001.Statements.Stack.Prog) (e : List ℕ) (f : ℕ) :
    B0001.Statements.Stack.runFor P e (f + 1) =
      B0001.Statements.Stack.step P (B0001.Statements.Stack.runFor P e f) := by
  unfold B0001.Statements.Stack.runFor
  rw [Function.iterate_succ_apply']

theorem ub_runFor (P : Prog) (e : List ℕ) (f : ℕ) :
    B0001.Statements.Stack.runFor (P.map ub_tr) e f = ub_cfg (runFor P e f) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [ub_runFor_succ, ih, runFor_succ, ub_step]

theorem ub_halts (P : Prog) (e : List ℕ) (f : ℕ) (o : List ℕ) :
    B0001.Statements.Stack.HaltsWithin (P.map ub_tr) e f o ↔ HaltsWithin P e f o := by
  unfold B0001.Statements.Stack.HaltsWithin HaltsWithin
  rw [ub_runFor]
  all_goals exact Iff.rfl

theorem haltsWithin_iff : ∀ (p : List Bool) (e : List ℕ) (f : ℕ) (o : List ℕ),
    B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord p) e f o ↔
      HaltsWithin (ofWord p) e f o := by
  intro p e f o
  rw [ub_ofWord]
  exact ub_halts (ofWord p) e f o

end B0001.Univ
