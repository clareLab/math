module

public import B0001.TM2.Unary

@[expose] public section

noncomputable section

namespace B0001.TM2Block

open Turing

variable {R : Type} [DecidableEq R]

inductive RK (R : Type)
  | inp
  | outr
  | out
  | tmp
  | reg (r : R)
  deriving DecidableEq

structure St (R : Type) where
  regs : R → ℕ
  inp : List Bool
  outr : List Bool

def toS (s : St R) : ∀ k : RK R, List (BΓ (RK R) k)
  | .inp => s.inp
  | .outr => s.outr
  | .out => []
  | .tmp => []
  | .reg r => u (s.regs r)

theorem toS_upd_reg (s : St R) (r : R) (m : ℕ) :
    Function.update (toS s) (.reg r) (u m) = toS { s with regs := Function.update s.regs r m } := by
  funext k
  cases k with
  | reg r' =>
      by_cases h : r' = r
      · subst h; simp [toS]
      · rw [Function.update_of_ne (by simpa using h)]; simp [toS, Function.update_of_ne h]
  | _ => rw [Function.update_of_ne (by simp)]; rfl

theorem toS_upd_outr (s : St R) (l : List Bool) :
    Function.update (toS s) .outr l = toS { s with outr := l } := by
  funext k
  cases k with
  | outr => simp [toS]
  | _ => rw [Function.update_of_ne (by simp)]; rfl

theorem toS_upd_inp (s : St R) (l : List Bool) :
    Function.update (toS s) .inp l = toS { s with inp := l } := by
  funext k
  cases k with
  | inp => simp [toS]
  | _ => rw [Function.update_of_ne (by simp)]; rfl

inductive Cmd (R : Type)
  | emit (bs : List Bool)
  | tick (r : R)
  | clr (r : R)
  | addC (r : R) (c : ℕ)
  | subC (r : R) (c : ℕ)
  | add (r r' : R)
  | seq (c₁ c₂ : Cmd R)
  | rep (r : R) (body : Cmd R)
  | eachBit (c₀ c₁ : Cmd R)

namespace Cmd

def touches (r : R) : Cmd R → Prop
  | .emit _ => False
  | .tick r' => r' = r
  | .clr r' => r' = r
  | .addC r' _ => r' = r
  | .subC r' _ => r' = r
  | .add r₁ r₂ => r₁ = r ∨ r₂ = r
  | .seq c₁ c₂ => touches r c₁ ∨ touches r c₂
  | .rep r' b => r' = r ∨ touches r b
  | .eachBit c₀ c₁ => touches r c₀ ∨ touches r c₁

def rdInp : Cmd R → Prop
  | .seq c₁ c₂ => rdInp c₁ ∨ rdInp c₂
  | .rep _ b => rdInp b
  | .eachBit _ _ => True
  | _ => False

def WF : Cmd R → Prop
  | .add r r' => r ≠ r'
  | .seq c₁ c₂ => WF c₁ ∧ WF c₂
  | .rep r b => WF b ∧ ¬ touches r b
  | .eachBit c₀ c₁ => WF c₀ ∧ WF c₁ ∧ ¬ rdInp c₀ ∧ ¬ rdInp c₁
  | _ => True

def repSem (f : St R → St R) (r : R) : ℕ → St R → St R
  | 0, s => s
  | n + 1, s => repSem f r n (f { s with regs := Function.update s.regs r n })

def bitSem (f₀ f₁ : St R → St R) : List Bool → St R → St R
  | [], s => s
  | b :: bs, s => bitSem f₀ f₁ bs ((if b then f₁ else f₀) { s with inp := bs })

def eval : Cmd R → St R → St R
  | .emit bs, s => { s with outr := bs.reverse ++ s.outr }
  | .tick r, s => { s with outr := u (2 * s.regs r) ++ s.outr }
  | .clr r, s => { s with regs := Function.update s.regs r 0 }
  | .addC r c, s => { s with regs := Function.update s.regs r (s.regs r + c) }
  | .subC r c, s => { s with regs := Function.update s.regs r (s.regs r - c) }
  | .add r r', s => { s with regs := Function.update s.regs r (s.regs r + s.regs r') }
  | .seq c₁ c₂, s => eval c₂ (eval c₁ s)
  | .rep r b, s => repSem (eval b) r (s.regs r) s
  | .eachBit c₀ c₁, s => bitSem (eval c₀) (eval c₁) s.inp s

def repCost (f : St R → St R) (g : St R → ℕ) (r : R) : ℕ → St R → ℕ
  | 0, _ => 1
  | n + 1, s =>
      repCost f g r n (f { s with regs := Function.update s.regs r n }) +
        g { s with regs := Function.update s.regs r n } + 1

def bitCost (f₀ f₁ : St R → St R) (g₀ g₁ : St R → ℕ) : List Bool → St R → ℕ
  | [], _ => 1
  | b :: bs, s =>
      bitCost f₀ f₁ g₀ g₁ bs ((if b then f₁ else f₀) { s with inp := bs }) +
        ((if b then g₁ else g₀) { s with inp := bs } + 1) + 1

def cost : Cmd R → St R → ℕ
  | .emit _, _ => 1
  | .tick r, s => 4 * s.regs r + 2
  | .clr r, s => 2 * s.regs r + 1
  | .addC _ _, _ => 1
  | .subC _ _, _ => 1
  | .add _ r', s => 4 * s.regs r' + 2
  | .seq c₁ c₂, s => cost c₁ s + cost c₂ (eval c₁ s)
  | .rep r b, s => repCost (eval b) (cost b) r (s.regs r) s
  | .eachBit c₀ c₁, s => bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) s.inp s

theorem eval_regs (r : R) : ∀ (c : Cmd R), ¬ touches r c → ∀ s, (eval c s).regs r = s.regs r
  | .emit _, _, _ => rfl
  | .tick _, _, _ => rfl
  | .clr r', h, s => by simp [eval, touches] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .addC r' _, h, s => by simp [eval, touches] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .subC r' _, h, s => by simp [eval, touches] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .add r₁ r₂, h, s => by
      simp only [touches, not_or] at h
      simp [eval, Function.update_of_ne (Ne.symm h.1)]
  | .seq c₁ c₂, h, s => by
      simp only [touches, not_or] at h
      simp only [eval]
      rw [eval_regs r c₂ h.2, eval_regs r c₁ h.1]
  | .rep r' b, h, s => by
      simp only [touches, not_or] at h
      simp only [eval]
      generalize s.regs r' = n
      induction n generalizing s with
      | zero => rfl
      | succ n ih =>
          simp only [repSem]
          rw [ih, eval_regs r b h.2]
          simp [Function.update_of_ne (Ne.symm h.1)]
  | .eachBit c₀ c₁, h, s => by
      simp only [touches, not_or] at h
      simp only [eval]
      generalize s.inp = l
      induction l generalizing s with
      | nil => rfl
      | cons b bs ih =>
          simp only [bitSem]
          rw [ih]
          cases b
          · simp only [Bool.false_eq_true, if_false]; rw [eval_regs r c₀ h.1]
          · simp only [if_true]; rw [eval_regs r c₁ h.2]

theorem eval_inp : ∀ (c : Cmd R), ¬ rdInp c → ∀ s, (eval c s).inp = s.inp
  | .emit _, _, _ => rfl
  | .tick _, _, _ => rfl
  | .clr _, _, _ => rfl
  | .addC _ _, _, _ => rfl
  | .subC _ _, _, _ => rfl
  | .add _ _, _, _ => rfl
  | .seq c₁ c₂, h, s => by
      simp only [rdInp, not_or] at h
      simp only [eval]
      rw [eval_inp c₂ h.2, eval_inp c₁ h.1]
  | .rep r b, h, s => by
      simp only [rdInp] at h
      simp only [eval]
      generalize s.regs r = n
      induction n generalizing s with
      | zero => rfl
      | succ n ih => simp only [repSem]; rw [ih, eval_inp b h]
  | .eachBit _ _, h, _ => absurd trivial h

end Cmd

section Branch

variable {K : Type} [DecidableEq K] {σ : Type}

def embCfg {L L' : Type} (f : L → L') (c : TM2.Cfg (BΓ K) L σ) : TM2.Cfg (BΓ K) L' σ :=
  ⟨c.l.map f, c.var, c.stk⟩

theorem step_emb {F : Block K σ} {L' : Type} (f : F.L → L') (code' : L' → TM2.Stmt (BΓ K) L' σ)
    (hc : ∀ l, code' (f l) = relab f .halt (F.code l)) (c : TM2.Cfg (BΓ K) F.L σ) :
    TM2.step code' (embCfg f c) = (TM2.step F.code c).map (embCfg f) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
      show some (TM2.stepAux (code' (f l)) v S) = (some (TM2.stepAux (F.code l) v S)).map (embCfg f)
      rw [hc, stepAux_relab]
      generalize TM2.stepAux (F.code l) v S = c'
      obtain ⟨l', v', S'⟩ := c'
      cases l' <;> rfl

theorem iter_emb {F : Block K σ} {L' : Type} (f : F.L → L') (code' : L' → TM2.Stmt (BΓ K) L' σ)
    (hc : ∀ l, code' (f l) = relab f .halt (F.code l)) : ∀ (t : ℕ) (c : TM2.Cfg (BΓ K) F.L σ),
    (flip bind (TM2.step code'))^[t] (some (embCfg f c)) =
      ((flip bind (TM2.step F.code))^[t] (some c)).map (embCfg f)
  | 0, c => rfl
  | t + 1, c => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_emb f code' hc t c]
      cases (flip bind (TM2.step F.code))^[t] (some c) with
      | none => rfl
      | some c'' => exact step_emb f code' hc c''

abbrev br (F₀ F₁ : Block K (Option Bool)) : Block K (Option Bool) where
  L := Unit ⊕ F₀.L ⊕ F₁.L
  start := .inl ()
  code
    | .inl _ => .branch (fun s => s == some true) (.goto fun _ => .inr (.inr F₁.start))
        (.goto fun _ => .inr (.inl F₀.start))
    | .inr (.inl l) => relab (fun l => .inr (.inl l)) .halt (F₀.code l)
    | .inr (.inr l) => relab (fun l => .inr (.inr l)) .halt (F₁.code l)

theorem RunsLe.brT {F₀ F₁ : Block K (Option Bool)} {S S' : ∀ k, List (BΓ K k)} {v' : Option Bool}
    {B : ℕ} (h : RunsLe F₁ (some true) S v' S' B) :
    RunsLe (br F₀ F₁) (some true) S v' S' (B + 1) := by
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨t + 1, by omega, ?_⟩
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  have e1 : flip bind (TM2.step (br F₀ F₁).code) (some ⟨some (br F₀ F₁).start, some true, S⟩) =
      some (embCfg (fun l => (Sum.inr (Sum.inr l) : (br F₀ F₁).L))
        ⟨some F₁.start, some true, S⟩) := rfl
  rw [e1, iter_emb (F := F₁) (fun l => (Sum.inr (Sum.inr l) : (br F₀ F₁).L)) (br F₀ F₁).code
    (fun _ => rfl) t, hr]
  rfl

theorem RunsLe.brF {F₀ F₁ : Block K (Option Bool)} {S S' : ∀ k, List (BΓ K k)} {v' : Option Bool}
    {B : ℕ} (h : RunsLe F₀ (some false) S v' S' B) :
    RunsLe (br F₀ F₁) (some false) S v' S' (B + 1) := by
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨t + 1, by omega, ?_⟩
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  have e1 : flip bind (TM2.step (br F₀ F₁).code) (some ⟨some (br F₀ F₁).start, some false, S⟩) =
      some (embCfg (fun l => (Sum.inr (Sum.inl l) : (br F₀ F₁).L))
        ⟨some F₀.start, some false, S⟩) := rfl
  rw [e1, iter_emb (F := F₀) (fun l => (Sum.inr (Sum.inl l) : (br F₀ F₁).L)) (br F₀ F₁).code
    (fun _ => rfl) t, hr]
  rfl

def popU (a : K) : ℕ → TM2.Stmt (BΓ K) Unit (Option Bool)
  | 0 => .load (fun _ => none) .halt
  | c + 1 => .pop a (fun _ _ => none) (popU a c)

theorem stepAux_popU (a : K) : ∀ (c : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ K k)),
    TM2.stepAux (popU a c) v S = ⟨none, none, Function.update S a ((S a).drop c)⟩
  | 0, v, S => by simp [popU, TM2.stepAux]
  | c + 1, v, S => by
      simp only [popU, TM2.stepAux]
      rw [stepAux_popU a c]
      simp only [Function.update_self, Function.update_idem, List.drop_tail]

end Branch

namespace Cmd

def compile : Cmd R → Block (RK R) (Option Bool)
  | .emit bs => blk (pushBits .outr bs)
  | .tick r => ticks (.reg r) .outr .tmp
  | .clr r => TM2Block.clr (.reg r)
  | .addC r c => blk (pushU (.reg r) c)
  | .subC r c => blk (popU (.reg r) c)
  | .add r r' => cp (.reg r') (.reg r) .tmp
  | .seq c₁ c₂ => TM2Block.seq (compile c₁) (compile c₂)
  | .rep r b => loop (popTest (.reg r)) (compile b)
  | .eachBit c₀ c₁ => loop (popTest .inp) (br (compile c₀) (compile c₁))

theorem compile_ok : ∀ (c : Cmd R), WF c → ∀ (v : Option Bool) (s : St R),
    RunsLe (compile c) v (toS s) none (toS (eval c s)) (cost c s)
  | .emit bs, _, v, s => by
      refine (RunsLe.blk (stepAux_pushBits .outr bs v (toS s))).stk ?_
      rw [toS_upd_outr]; rfl
  | .tick r, _, v, s => by
      refine (runs_ticks (K := RK R) (a := .reg r) (o := .outr) (t := .tmp) (by simp) (by simp)
        (by simp) (s.regs r) v (toS s) rfl rfl).stk ?_
      rw [toS_upd_outr]; rfl
  | .clr r, _, v, s => by
      have h := runs_clr (.reg r) (u (s.regs r)) v (toS s) rfl
      rw [List.length_replicate] at h
      refine h.stk ?_
      rw [show ([] : List Bool) = u 0 from rfl, toS_upd_reg]; rfl
  | .addC r c, _, v, s => by
      refine (RunsLe.blk (stepAux_pushU (.reg r) c v (toS s))).stk ?_
      have e : u c ++ toS s (.reg r) = u (s.regs r + c) := by
        show List.replicate c true ++ List.replicate (s.regs r) true =
          List.replicate (s.regs r + c) true
        rw [List.replicate_append_replicate, Nat.add_comm]
      rw [e, toS_upd_reg]; rfl
  | .subC r c, _, v, s => by
      refine (RunsLe.blk (stepAux_popU (.reg r) c v (toS s))).stk ?_
      rw [show (toS s (.reg r)).drop c = u (s.regs r - c) by simp [toS, List.drop_replicate],
        toS_upd_reg]; rfl
  | .add r r', h, v, s => by
      have hrr : (RK.reg r' : RK R) ≠ .reg r := by simpa [WF, eq_comm] using h
      refine (runs_cp hrr (by simp) (by simp) (s.regs r') v (toS s) rfl rfl).stk ?_
      have e : u (s.regs r') ++ toS s (.reg r) = u (s.regs r + s.regs r') := by
        show List.replicate (s.regs r') true ++ List.replicate (s.regs r) true =
          List.replicate (s.regs r + s.regs r') true
        rw [List.replicate_append_replicate, Nat.add_comm]
      rw [e, toS_upd_reg]; rfl
  | .seq c₁ c₂, h, v, s =>
      (compile_ok c₁ h.1 v s).seq (compile_ok c₂ h.2 none (eval c₁ s))
  | .rep r b, h, v, s => by
      have hb := compile_ok b h.1
      have key : ∀ (n : ℕ) (v : Option Bool) (s : St R), s.regs r = n →
          RunsLe (loop (popTest (.reg r)) (compile b)) v (toS s) none
            (toS (repSem (eval b) r n s)) (repCost (eval b) (cost b) r n s) := by
        intro n
        induction n with
        | zero =>
            intro v s hs
            exact RunsLe.exit (popTest_none (.reg r) v (toS s) (by simp [toS, hs]))
        | succ n ih =>
            intro v s hs
            have h1 := popTest_some (.reg r) v (toS s) true (u n)
              (by simp [toS, hs, List.replicate_succ])
            rw [show Function.update (toS s) (.reg r) (u n) =
              toS { s with regs := Function.update s.regs r n } from toS_upd_reg s r n] at h1
            have hr := ih none (eval b { s with regs := Function.update s.regs r n })
              (by rw [eval_regs r b h.2]; simp)
            exact RunsLe.iter h1 (hb (some true) _) hr
      exact key (s.regs r) v s rfl
  | .eachBit c₀ c₁, h, v, s => by
      obtain ⟨h₀, h₁, n₀, n₁⟩ := h
      have hb₀ := compile_ok c₀ h₀
      have hb₁ := compile_ok c₁ h₁
      have key : ∀ (l : List Bool) (v : Option Bool) (s : St R), s.inp = l →
          RunsLe (loop (popTest .inp) (br (compile c₀) (compile c₁))) v (toS s) none
            (toS (bitSem (eval c₀) (eval c₁) l s))
            (bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) l s) := by
        intro l
        induction l with
        | nil =>
            intro v s hs
            exact RunsLe.exit (popTest_none .inp v (toS s) (by simp [toS, hs]))
        | cons b bs ih =>
            intro v s hs
            have h1 := popTest_some .inp v (toS s) b bs (by simp [toS, hs])
            rw [show Function.update (toS s) .inp bs = toS { s with inp := bs } from
              toS_upd_inp s bs] at h1
            cases b
            · have hr := ih none (eval c₀ { s with inp := bs }) (by rw [eval_inp c₀ n₀])
              exact RunsLe.iter h1 (RunsLe.brF (hb₀ (some false) _)) hr
            · have hr := ih none (eval c₁ { s with inp := bs }) (by rw [eval_inp c₁ n₁])
              exact RunsLe.iter h1 (RunsLe.brT (hb₁ (some true) _)) hr
      exact key s.inp v s rfl

end Cmd

section Package

variable {K : Type} [DecidableEq K]

abbrev mvBits (a b : K) : Block K (Option Bool) :=
  loop (popTest a) (blk (.push b (fun v => v.getD false) (.load (fun _ => none) .halt)))

theorem runs_mvBits {a b : K} (hab : a ≠ b) : ∀ (l : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)), S a = l →
    RunsLe (mvBits a b) v S none (Function.update (Function.update S a []) b (l.reverse ++ S b))
      (2 * l.length + 1)
  | [], v, S, h => by
      refine (RunsLe.exit (popTest_none a v S h)).stk ?_
      stk_eq
  | x :: l, v, S, h => by
      have h1 := popTest_some a v S x l h
      have hb : TM2.stepAux (TM2.Stmt.push b (fun v => v.getD false) (.load (fun _ => none) .halt) :
          TM2.Stmt (BΓ K) Unit (Option Bool)) (some x) (Function.update S a l) =
          ⟨none, none, Function.update (Function.update S a l) b (x :: S b)⟩ := by
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hab)]
      have ih := runs_mvBits hab l none (Function.update (Function.update S a l) b (x :: S b))
        (by simp [hab])
      refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono (by simp; omega)
      stk_eq

end Package

namespace Cmd

variable [Fintype R]

instance : Fintype (RK R) where
  elems := {.inp, .outr, .out, .tmp} ∪ (Finset.univ.map ⟨RK.reg, fun _ _ h => by cases h; rfl⟩)
  complete k := by
    cases k with
    | reg r => exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨r, Finset.mem_univ _, rfl⟩)
    | _ => simp

def clrAll : List R → Block (RK R) (Option Bool)
  | [] => blk .halt
  | r :: rs => TM2Block.seq (TM2Block.clr (.reg r)) (clrAll rs)

def finish (c : Cmd R) : Block (RK R) (Option Bool) :=
  TM2Block.seq (compile c) (TM2Block.seq (TM2Block.clr .inp)
    (TM2Block.seq (mvBits .outr .out) (clrAll (Finset.univ : Finset R).toList)))

abbrev progTM (c : Cmd R) : FinTM2 := toTM (finish c) .inp .out none

def endS (y : List Bool) : ∀ k : RK R, List (BΓ (RK R) k) := fun k => if k = .out then y else []

def midS (regs : R → ℕ) (y : List Bool) : ∀ k : RK R, List (BΓ (RK R) k)
  | .reg r => u (regs r)
  | .out => y
  | _ => []

omit [Fintype R] in
theorem runs_clrAll : ∀ (rs : List R) (regs : R → ℕ) (y : List Bool),
    (∀ r, r ∉ rs → regs r = 0) →
    RunsLe (clrAll rs) none (midS regs y) none (endS y) ((rs.map (fun r => 2 * regs r + 1)).sum + 1)
  | [], regs, y, h => by
      refine ((RunsLe.blk (s := TM2.Stmt.halt) rfl).stk ?_).mono (by simp)
      funext k
      cases k with
      | reg r => simp [midS, endS, h r (by simp)]
      | out => simp [midS, endS]
      | _ => simp [midS, endS]
  | r :: rs, regs, y, h => by
      have h1 := runs_clr (RK.reg r) (u (regs r)) none (midS regs y) rfl
      have e : Function.update (midS regs y) (RK.reg r) [] = midS (Function.update regs r 0) y := by
        funext k
        cases k with
        | reg r' =>
            by_cases hr : r' = r
            · subst hr; simp [midS]
            · rw [Function.update_of_ne (by simpa using hr)]; simp [midS, Function.update_of_ne hr]
        | _ => rw [Function.update_of_ne (by simp)]; rfl
      rw [e] at h1
      have h2 := runs_clrAll rs (Function.update regs r 0) y (by
        grind)
      refine (h1.seq h2).mono ?_
      simp only [List.length_replicate, List.map_cons, List.sum_cons]
      have : (rs.map fun r' => 2 * Function.update regs r 0 r' + 1).sum ≤
          (rs.map fun r' => 2 * regs r' + 1).sum := by
        apply List.sum_le_sum
        grind
      omega

theorem prog_outputs (c : Cmd R) (hc : WF c) (x : List Bool) :
    ∃ t ≤ cost c ⟨fun _ => 0, x, []⟩ +
        ((2 * (eval c ⟨fun _ => 0, x, []⟩).inp.length + 1) +
          ((2 * (eval c ⟨fun _ => 0, x, []⟩).outr.length + 1) +
            (((Finset.univ : Finset R).toList.map
              (fun r => 2 * (eval c ⟨fun _ => 0, x, []⟩).regs r + 1)).sum + 1))),
      (flip bind (TM2.step (finish c).code))^[t] (some (initList (progTM c) x)) =
        some (haltList (progTM c) (eval c ⟨fun _ => 0, x, []⟩).outr.reverse) := by
  set s := eval c ⟨fun _ => 0, x, []⟩ with hs
  have h1 := compile_ok c hc none ⟨fun _ => 0, x, []⟩
  have h2 := runs_clr (K := RK R) RK.inp s.inp none (toS s) rfl
  have h3 := runs_mvBits (K := RK R) (a := .outr) (b := .out) (by simp) s.outr none
    (Function.update (toS s) .inp []) (by simp [toS])
  have e3 : Function.update (Function.update (Function.update (toS s) .inp []) .outr [])
      .out (s.outr.reverse ++ Function.update (toS s) .inp [] .out) =
      midS s.regs s.outr.reverse := by
    funext k
    cases k with
    | out => simp [toS, midS]
    | outr => simp [midS]
    | inp => simp [midS]
    | reg r => simp [toS, midS]
    | tmp => simp [toS, midS]
  rw [e3] at h3
  have h4 := runs_clrAll (Finset.univ : Finset R).toList s.regs s.outr.reverse (by simp)
  have hall := h1.seq (h2.seq (h3.seq h4))
  have e0 : toS (⟨fun _ => 0, x, []⟩ : St R) = fun k => if k = .inp then x else [] := by
    funext k
    cases k <;> simp [toS]
  aesop

def tail (c : Cmd R) (x : List Bool) : ℕ :=
  (2 * (eval c ⟨fun _ => 0, x, []⟩).inp.length + 1) +
    ((2 * (eval c ⟨fun _ => 0, x, []⟩).outr.length + 1) +
      (((Finset.univ : Finset R).toList.map
        (fun r => 2 * (eval c ⟨fun _ => 0, x, []⟩).regs r + 1)).sum + 1))

def progPoly (c : Cmd R) (hc : WF c) (f : List Bool → List Bool)
    (hf : ∀ x, (eval c ⟨fun _ => 0, x, []⟩).outr.reverse = f x) (P : Polynomial ℕ)
    (hP : ∀ x, cost c ⟨fun _ => 0, x, []⟩ + tail c x ≤ P.eval x.length) :
    TM2ComputableInPolyTime (Computability.encodingList Bool).encode
      (Computability.encodingList Bool).encode f where
  tm := progTM c
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := P
  outputsFun := fun x => by
    have h := prog_outputs c hc x
    have hx : ((Computability.encodingList Bool).encode x).map (Equiv.refl Bool).invFun = x := by
      aesop
    have hy : List.map (Equiv.refl Bool).invFun ((Computability.encodingList Bool).encode (f x)) =
        (eval c ⟨fun _ => 0, x, []⟩).outr.reverse := by aesop
    refine ⟨⟨h.choose, ?_⟩, ?_⟩
    · show (flip bind (TM2.step (finish c).code))^[h.choose]
        (some (initList (progTM c) (List.map (Equiv.refl Bool).invFun
          ((Computability.encodingList Bool).encode x)))) =
        some (haltList (progTM c) (List.map (Equiv.refl Bool).invFun
          ((Computability.encodingList Bool).encode (f x))))
      grind
    · have h1 := h.choose_spec.1
      have h2 := hP x
      simp only [Computability.encodingList, id_eq]
      simp only [tail] at h2
      omega

end Cmd

namespace Cmd

def cseq : List (Cmd R) → Cmd R
  | [] => .emit []
  | c :: cs => .seq c (cseq cs)

theorem eval_emit_nil (s : St R) : eval (.emit []) s = s := by simp [eval]

theorem eval_cseq : ∀ (cs : List (Cmd R)) (s : St R),
    eval (cseq cs) s = cs.foldl (fun s c => eval c s) s
  | [], s => eval_emit_nil s
  | c :: cs, s => by simp only [cseq, eval, List.foldl_cons]; exact eval_cseq cs _

def tm2 (b : Bool) : List Bool := if b then [true, false] else [false, true]

def lit (rs : List R) (c : ℕ) (b : Bool) : Cmd R :=
  cseq (rs.map Cmd.tick ++ [.emit (u (2 * c) ++ tm2 b)])

theorem eval_ticks : ∀ (rs : List R) (s : St R),
    (rs.map Cmd.tick).foldl (fun s c => eval c s) s =
      { s with outr := u (2 * (rs.map s.regs).sum) ++ s.outr }
  | [], s => by simp
  | r :: rs, s => by
      simp only [List.map_cons, List.foldl_cons]
      rw [eval_ticks rs]
      simp only [eval, List.sum_cons, St.mk.injEq, true_and]
      rw [← List.append_assoc, List.replicate_append_replicate]
      congr 2; ring

theorem eval_lit (rs : List R) (c : ℕ) (b : Bool) (s : St R) :
    eval (lit rs c b) s =
      { s with outr := (u (2 * ((rs.map s.regs).sum + c)) ++ tm2 b).reverse ++ s.outr } := by
  rw [lit, eval_cseq, List.foldl_append, eval_ticks]
  simp only [List.foldl_cons, List.foldl_nil, eval, List.reverse_append, List.reverse_replicate,
    List.append_assoc, St.mk.injEq, true_and]
  congr 1
  rw [← List.append_assoc, List.replicate_append_replicate]
  congr 2; ring

def clause (ls : List (List R × ℕ × Bool)) : Cmd R :=
  cseq (ls.map (fun l => lit l.1 l.2.1 l.2.2) ++ [.emit [false, false]])

def litBits (v : ℕ) (b : Bool) : List Bool := u (2 * v) ++ tm2 b

def clauseBits (ls : List (ℕ × Bool)) : List Bool :=
  ls.flatMap (fun l => litBits l.1 l.2) ++ [false, false]

theorem eval_lits : ∀ (ls : List (List R × ℕ × Bool)) (s : St R),
    (ls.map (fun l => lit l.1 l.2.1 l.2.2)).foldl (fun s c => eval c s) s =
      { s with outr := (ls.flatMap fun l => litBits ((l.1.map s.regs).sum + l.2.1) l.2.2).reverse ++
        s.outr }
  | [], s => by simp
  | l :: ls, s => by
      simp only [List.map_cons, List.foldl_cons]
      rw [eval_lit, eval_lits ls]
      simp [litBits, List.reverse_append, List.append_assoc]

theorem eval_clause (ls : List (List R × ℕ × Bool)) (s : St R) :
    eval (clause ls) s =
      { s with
        outr := (clauseBits (ls.map fun l => ((l.1.map s.regs).sum + l.2.1, l.2.2))).reverse ++
          s.outr } := by
  rw [clause, eval_cseq, List.foldl_append, eval_lits]
  simp [clauseBits, eval, List.reverse_append, List.flatMap_map]

theorem eval_setReg (r : R) : ∀ (c : Cmd R), ¬ touches r c →
    ∀ (rg : R → ℕ) (i o : List Bool) (k : ℕ),
    eval c ⟨Function.update rg r k, i, o⟩ =
      ⟨Function.update (eval c ⟨rg, i, o⟩).regs r k, (eval c ⟨rg, i, o⟩).inp,
        (eval c ⟨rg, i, o⟩).outr⟩
  | .emit _, _, rg, i, o, k => rfl
  | .tick r', h, rg, i, o, k => by
      simp only [touches] at h
      simp [eval, Function.update_of_ne h]
  | .clr r', h, rg, i, o, k => by
      simp only [touches] at h
      simp only [eval, St.mk.injEq, and_true]
      exact Function.update_comm (Ne.symm h) _ _ _
  | .addC r' c, h, rg, i, o, k => by
      simp only [touches] at h
      simp only [eval, St.mk.injEq, and_true, Function.update_of_ne h]
      exact Function.update_comm (Ne.symm h) _ _ _
  | .subC r' c, h, rg, i, o, k => by
      simp only [touches] at h
      simp only [eval, St.mk.injEq, and_true, Function.update_of_ne h]
      exact Function.update_comm (Ne.symm h) _ _ _
  | .add r₁ r₂, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      simp only [eval, St.mk.injEq, and_true, Function.update_of_ne h.1,
        Function.update_of_ne h.2]
      exact Function.update_comm (Ne.symm h.1) _ _ _
  | .seq c₁ c₂, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      simp only [eval]
      rw [eval_setReg r c₁ h.1, eval_setReg r c₂ h.2]
  | .rep r' b, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      have key : ∀ (n : ℕ) (rg : R → ℕ) (i o : List Bool),
          repSem (eval b) r' n ⟨Function.update rg r k, i, o⟩ =
            ⟨Function.update (repSem (eval b) r' n ⟨rg, i, o⟩).regs r k,
              (repSem (eval b) r' n ⟨rg, i, o⟩).inp, (repSem (eval b) r' n ⟨rg, i, o⟩).outr⟩ := by
        intro n
        induction n with
        | zero => intro rg i o; rfl
        | succ n ih =>
            intro rg i o
            simp only [repSem]
            rw [Function.update_comm (Ne.symm h.1), eval_setReg r b h.2, ih]
      simp only [eval]
      simp_all
  | .eachBit c₀ c₁, h, rg, i, o, k => by
      simp only [touches, not_or] at h
      have key : ∀ (l : List Bool) (rg : R → ℕ) (i o : List Bool),
          bitSem (eval c₀) (eval c₁) l ⟨Function.update rg r k, i, o⟩ =
            ⟨Function.update (bitSem (eval c₀) (eval c₁) l ⟨rg, i, o⟩).regs r k,
              (bitSem (eval c₀) (eval c₁) l ⟨rg, i, o⟩).inp,
              (bitSem (eval c₀) (eval c₁) l ⟨rg, i, o⟩).outr⟩ := by
        intro l
        induction l with
        | nil => intro rg i o; rfl
        | cons b bs ih =>
            intro rg i o
            simp only [bitSem]
            cases b
            · simp only [Bool.false_eq_true, if_false]
              rw [eval_setReg r c₀ h.1, ih]
            · simp only [if_true]
              rw [eval_setReg r c₁ h.2, ih]
      exact key i rg i o

theorem iter_setReg (r : R) (b : Cmd R) (hb : ¬ touches r b) : ∀ (n : ℕ) (rg : R → ℕ)
    (i o : List Bool) (k : ℕ),
    (eval b)^[n] ⟨Function.update rg r k, i, o⟩ =
      ⟨Function.update ((eval b)^[n] ⟨rg, i, o⟩).regs r k, ((eval b)^[n] ⟨rg, i, o⟩).inp,
        ((eval b)^[n] ⟨rg, i, o⟩).outr⟩
  | 0, rg, i, o, k => rfl
  | n + 1, rg, i, o, k => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eval_setReg r b hb,
        iter_setReg r b hb n]

theorem eval_rep (r : R) (b : Cmd R) (hb : ¬ touches r b) (s : St R) :
    eval (.rep r b) s =
      ⟨Function.update ((eval b)^[s.regs r] s).regs r 0, ((eval b)^[s.regs r] s).inp,
        ((eval b)^[s.regs r] s).outr⟩ := by
  simp only [eval]
  have key : ∀ (n : ℕ) (rg : R → ℕ) (i o : List Bool), rg r = n →
      repSem (eval b) r n ⟨rg, i, o⟩ =
        ⟨Function.update ((eval b)^[n] ⟨rg, i, o⟩).regs r 0, ((eval b)^[n] ⟨rg, i, o⟩).inp,
          ((eval b)^[n] ⟨rg, i, o⟩).outr⟩ := by
    intro n
    induction n with
    | zero =>
        intro rg i o hr
        simp only [repSem, Function.iterate_zero, id_eq]
        rw [← hr, Function.update_eq_self]
    | succ n ih =>
        intro rg i o hr
        simp only [repSem]
        have e1 := eval_setReg r b hb rg i o n
        rw [e1]
        rw [ih _ _ _ (by simp)]
        rw [iter_setReg r b hb, Function.iterate_succ_apply]
        simp only [Function.update_idem]
  simp_all

end Cmd

namespace Cmd

omit [DecidableEq R]

theorem WF_cseq : ∀ (cs : List (Cmd R)), (∀ c ∈ cs, WF c) → WF (cseq cs)
  | [], _ => trivial
  | c :: cs, h =>
    ⟨h c List.mem_cons_self, WF_cseq cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

theorem rdInp_cseq : ∀ (cs : List (Cmd R)), (∀ c ∈ cs, ¬ rdInp c) → ¬ rdInp (cseq cs)
  | [], _ => id
  | c :: cs, h => by
      simp only [cseq, rdInp, not_or]
      exact ⟨h c List.mem_cons_self, rdInp_cseq cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

theorem WF_lit (rs : List R) (c : ℕ) (b : Bool) : WF (lit rs c b) :=
  WF_cseq _ (by intro c' hc'; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc'
                rcases hc' with ⟨r, -, rfl⟩ | rfl <;> trivial)

theorem WF_clause (ls : List (List R × ℕ × Bool)) : WF (clause ls) :=
  WF_cseq _ (by intro c' hc'; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc'
                rcases hc' with ⟨l, -, rfl⟩ | rfl
                · exact WF_lit _ _ _
                · trivial)

theorem rdInp_lit (rs : List R) (c : ℕ) (b : Bool) : ¬ rdInp (lit rs c b) :=
  rdInp_cseq _ (by
    aesop)

theorem rdInp_clause (ls : List (List R × ℕ × Bool)) : ¬ rdInp (clause ls) :=
  rdInp_cseq _ (by
    intro c' hc'; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc'
    rcases hc' with ⟨l, -, rfl⟩ | rfl
    · exact rdInp_lit _ _ _
    · exact id)

theorem touches_cseq' {r : R} : ∀ {cs : List (Cmd R)}, touches r (cseq cs) → ∃ c ∈ cs, touches r c
  | [], h => absurd h id
  | c :: cs, h => by
      simp only [cseq, touches] at h
      rcases h with h | h
      · exact ⟨c, List.mem_cons_self, h⟩
      · obtain ⟨c', hc', h'⟩ := touches_cseq' h
        exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

theorem touches_lit {r : R} {rs : List R} {c : ℕ} {b : Bool} (h : touches r (lit rs c b)) :
    r ∈ rs := by
  obtain ⟨c', hc', h'⟩ := touches_cseq' h
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc'
  rcases hc' with ⟨r', hr', rfl⟩ | rfl
  · simp only [touches] at h'; subst h'; exact hr'
  · exact absurd h' id

theorem touches_clause {r : R} {ls : List (List R × ℕ × Bool)} (h : touches r (clause ls)) :
    ∃ l ∈ ls, r ∈ l.1 := by
  obtain ⟨c', hc', h'⟩ := touches_cseq' h
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc'
  rcases hc' with ⟨l, hl, rfl⟩ | rfl
  · exact ⟨l, hl, touches_lit h'⟩
  · exact absurd h' id

end Cmd

end B0001.TM2Block
