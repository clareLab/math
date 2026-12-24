module

public import B0001.CookLevin.Prog

@[expose] public section

noncomputable section

namespace B0001.TM2Block.Cmd

variable {R : Type} [DecidableEq R]

theorem cost_setReg (r : R) : ∀ (c : Cmd R), ¬ touches r c →
    ∀ (rg : R → ℕ) (i o : List Bool) (k : ℕ),
    cost c ⟨Function.update rg r k, i, o⟩ = cost c ⟨rg, i, o⟩
  | .emit _, _, rg, i, o, k => rfl
  | .tick r', h, rg, i, o, k => by
      simp only [touches] at h
      simp [cost, Function.update_of_ne h]
  | .clr r', h, rg, i, o, k => by
      simp only [touches] at h
      simp [cost, Function.update_of_ne h]
  | .addC _ _, _, rg, i, o, k => rfl
  | .subC _ _, _, rg, i, o, k => rfl
  | .add r₁ r₂, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      simp [cost, Function.update_of_ne h.2]
  | .seq c₁ c₂, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      simp only [cost]
      rw [cost_setReg r c₁ h.1, eval_setReg r c₁ h.1, cost_setReg r c₂ h.2]
  | .rep r' b, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      have key : ∀ (n : ℕ) (rg : R → ℕ) (i o : List Bool),
          repCost (eval b) (cost b) r' n ⟨Function.update rg r k, i, o⟩ =
            repCost (eval b) (cost b) r' n ⟨rg, i, o⟩ := by
        intro n
        induction n with
        | zero => intro rg i o; rfl
        | succ n ih =>
            intro rg i o
            simp only [repCost]
            rw [Function.update_comm (Ne.symm h.1), eval_setReg r b h.2, ih, cost_setReg r b h.2]
      simp only [cost]
      simp_all
  | .eachBit c₀ c₁, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      have key : ∀ (l : List Bool) (rg : R → ℕ) (i o : List Bool),
          bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) l ⟨Function.update rg r k, i, o⟩ =
            bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) l ⟨rg, i, o⟩ := by
        intro l
        induction l with
        | nil => intro rg i o; rfl
        | cons b bs ih =>
            intro rg i o
            simp only [bitCost]
            cases b
            · simp only [Bool.false_eq_true, if_false]
              rw [eval_setReg r c₀ h.1, ih, cost_setReg r c₀ h.1]
            · simp only [if_true]
              rw [eval_setReg r c₁ h.2, ih, cost_setReg r c₁ h.2]
      exact key i rg i o

theorem cost_rep (r : R) (b : Cmd R) (hb : ¬ touches r b) (s : St R) :
    cost (.rep r b) s =
      (∑ j ∈ Finset.range (s.regs r), cost b ((eval b)^[j] s)) + s.regs r + 1 := by
  have key : ∀ (n : ℕ) (rg : R → ℕ) (i o : List Bool),
      repCost (eval b) (cost b) r n ⟨rg, i, o⟩ =
        (∑ j ∈ Finset.range n, cost b ((eval b)^[j] ⟨rg, i, o⟩)) + n + 1 := by
    intro n
    induction n with
    | zero => intro rg i o; simp [repCost]
    | succ n ih =>
        intro rg i o
        simp only [repCost]
        rw [eval_setReg r b hb, ih, cost_setReg r b hb]
        have e : ∀ j, cost b ((eval b)^[j] ⟨Function.update (eval b ⟨rg, i, o⟩).regs r n,
            (eval b ⟨rg, i, o⟩).inp, (eval b ⟨rg, i, o⟩).outr⟩) =
            cost b ((eval b)^[j + 1] ⟨rg, i, o⟩) := by
          intro j
          rw [iter_setReg r b hb, cost_setReg r b hb, Function.iterate_succ_apply]
        simp only [e]
        rw [Finset.sum_range_succ' (fun j => cost b ((eval b)^[j] ⟨rg, i, o⟩))]
        simp only [Function.iterate_zero, id_eq]
        ring
  aesop

theorem iter_idx (b : Cmd R) (Inv : ℕ → St R → Prop) (F : ℕ → List Bool)
    (hb : ∀ t s, Inv t s → Inv (t + 1) (eval b s) ∧ (eval b s).outr = (F t).reverse ++ s.outr) :
    ∀ (j t : ℕ) (s : St R), Inv t s → Inv (t + j) ((eval b)^[j] s) ∧
      ((eval b)^[j] s).outr = ((List.range j).flatMap fun i => F (t + i)).reverse ++ s.outr
  | 0, t, s, h => by simpa using h
  | j + 1, t, s, h => by
      obtain ⟨h1, h2⟩ := hb t s h
      obtain ⟨h3, h4⟩ := iter_idx b Inv F hb j (t + 1) (eval b s) h1
      rw [Function.iterate_succ_apply]
      refine ⟨?_, ?_⟩
      · rw [show t + (j + 1) = t + 1 + j by ring]; exact h3
      · rw [h4, h2, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.reverse_append, List.append_assoc]
        grind

theorem cost_lit (rs : List R) (c : ℕ) (b : Bool) (s : St R) :
    cost (lit rs c b) s = (rs.map fun r => 4 * s.regs r + 2).sum + 2 := by
  unfold lit
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons, List.cons_append, cseq, cost]
      aesop

theorem cost_clause (ls : List (List R × ℕ × Bool)) (s : St R) :
    cost (clause ls) s = (ls.map fun l => (l.1.map fun r => 4 * s.regs r + 2).sum + 2).sum + 2 := by
  unfold clause
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, List.cons_append, cseq, cost]
      rw [ih, cost_lit]
      simp only [eval_lit, List.sum_cons]
      ring

end B0001.TM2Block.Cmd

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section Out

variable (tm : FinTM2)

def encG (H : ℕ) (φ : GCNF (D tm)) : List Bool :=
  φ.flatMap fun c => clauseBits (c.map fun l => (ν tm H l.1, l.2))

theorem encG_nil (H : ℕ) : encG tm H [] = [] := rfl

theorem encG_cons (H : ℕ) (c : List (D tm × Bool)) (φ : GCNF (D tm)) :
    encG tm H (c :: φ) = clauseBits (c.map fun l => (ν tm H l.1, l.2)) ++ encG tm H φ := rfl

theorem encG_append (H : ℕ) (φ ψ : GCNF (D tm)) :
    encG tm H (φ ++ ψ) = encG tm H φ ++ encG tm H ψ := by
  simp [encG, List.flatMap_append]

theorem encG_flatMap {α : Type} (H : ℕ) (l : List α) (f : α → GCNF (D tm)) :
    encG tm H (l.flatMap f) = l.flatMap fun a => encG tm H (f a) := by
  simp [encG, List.flatMap_assoc]

theorem encCNF_rename_ν (H : ℕ) (φ : GCNF (D tm)) :
    encCNF (rename (ν tm H) φ) = encG tm H φ :=
  encCNF_rename _ _

def initCell (inA : Bool ⊕ Bool → tm.Γ tm.k₀) (x : List Bool) (Q i : ℕ) : GCNF (D tm) :=
  if i < x.length then [[(D.cell 0 tm.k₀ i (some (inA (.inl (x.getD i false)))), true)]]
  else if i < x.length + Q then
    [[(D.cell 0 tm.k₀ i none, true), (D.cell 0 tm.k₀ i (some (inA (.inr false))), true),
        (D.cell 0 tm.k₀ i (some (inA (.inr true))), true)],
      [(D.cell 0 tm.k₀ i none, false), (D.cell 0 tm.k₀ (i + 1) none, true)]]
  else [[(D.cell 0 tm.k₀ i none, true)]]

def otherCl (H : ℕ) : GCNF (D tm) :=
  (kList tm).flatMap (fun k =>
    if k = tm.k₀ then [] else (List.range H).map fun i => [(D.cell 0 k i none, true)])

theorem initCl_eq (inA : Bool ⊕ Bool → tm.Γ tm.k₀) (x : List Bool) (Q H : ℕ) :
    initCl tm inA x Q H = [[(D.ctrl 0 (some tm.main, tm.initialState), true)]] ++
      (List.range H).flatMap (initCell tm inA x Q) ++ otherCl tm H := rfl

end Out

section Spec

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V)

def OutInitX : Prop := ∀ (x o : List Bool) (H Q : ℕ),
  let s' := eval (initX M) ⟨fun _ => 0, x, o⟩
  s'.outr = (encG M.tm H ((List.range x.length).flatMap (initCell M.tm (inA M) x Q))).reverse ++ o ∧
    s'.inp = [] ∧ s'.regs .cg = x.length * cK M.tm ∧ s'.regs .n = x.length ∧
    ∀ r, r ≠ .cg → r ≠ .n → s'.regs r = 0

def OutInitW : Prop := ∀ (x : List Bool) (H Q : ℕ) (s : St GR),
  s.regs .cg = x.length * cK M.tm → s.regs .q = Q →
  let s' := eval (initW M) s
  s'.outr = (encG M.tm H ((List.range' x.length Q).flatMap (initCell M.tm (inA M) x Q))).reverse ++
      s.outr ∧
    s'.inp = s.inp ∧ s'.regs .cg = (x.length + Q) * cK M.tm ∧
    ∀ r, r ≠ .cg → r ≠ .c1 → s'.regs r = s.regs r

def OutInitR : Prop := ∀ (x : List Bool) (H Q : ℕ) (s : St GR),
  s.regs .cg = (x.length + Q) * cK M.tm → s.regs .n = x.length → s.regs .q = Q → s.regs .h = H →
  let s' := eval (initR M) s
  s'.outr = (encG M.tm H ((List.range' (x.length + Q) (H - x.length - Q)).flatMap
      (initCell M.tm (inA M) x Q))).reverse ++ s.outr ∧
    s'.inp = s.inp ∧ ∀ r, r ≠ .cg → r ≠ .c1 → r ≠ .c2 → s'.regs r = s.regs r

def OutInitO : Prop := ∀ (H : ℕ) (s : St GR), s.regs .h = H →
  let s' := eval (initO M) s
  s'.outr = (encG M.tm H (otherCl M.tm H)).reverse ++ s.outr ∧
    s'.inp = s.inp ∧ ∀ r, r ≠ .cg → r ≠ .c1 → s'.regs r = s.regs r

def OutBoundaryP : Prop := ∀ (T H : ℕ) (s : St GR),
  s.regs .t = T → s.regs .w = Wd M.tm H → s.regs .bd = (H - slack M.tm) * cK M.tm →
    slack M.tm ≤ H →
  let s' := eval (boundaryP M) s
  s'.outr = (encG M.tm H (boundaryCl M.tm T H)).reverse ++ s.outr ∧
    s'.inp = s.inp ∧ ∀ r, r ≠ .cg → r ≠ .c1 → r ≠ .base → s'.regs r = s.regs r

def OutTransP : Prop := ∀ (T H : ℕ) (s : St GR),
  s.regs .t = T → s.regs .w = Wd M.tm H → s.regs .h = H → slack M.tm ≤ H →
  let s' := eval (transP M) s
  s'.outr = (encG M.tm H ((List.range T).flatMap fun r =>
      (wins M.tm).flatMap (transCl M.tm H r))).reverse ++ s.outr ∧
    s'.inp = s.inp ∧ s'.regs .base = T * Wd M.tm H ∧
    ∀ r, r ≠ .cg → r ≠ .sg → r ≠ .c1 → r ≠ .c2 → r ≠ .base → s'.regs r = s.regs r

def OutFinalP : Prop := ∀ (T H : ℕ) (s : St GR),
  s.regs .base = T * Wd M.tm H → s.regs .h = H → 1 ≤ H →
  let s' := eval (finalP M) s
  s'.outr = (encG M.tm H (finalCl M.tm T H (hcfg M))).reverse ++ s.outr ∧ s'.inp = s.inp

end Spec

def PhaseBound (c : Cmd GR) : Prop :=
  ∃ K : ℕ, ∀ (s : St GR) (B : ℕ), (∀ r, s.regs r ≤ B) →
    cost c s ≤ K * (B + 1) ^ 4 ∧ ∀ r, (eval c s).regs r ≤ K * (B + 1) ^ 4

end B0001.CL
