module

public import B0015.Machines.Unary
public import B0015.Statements.Main

@[expose] public section

namespace B0015.Poly

open Turing B0015.Statements

section Prim

variable {K : Type} [DecidableEq K] {σ : Type}

def embCfg {L L' : Type} (f : L → L') (c : TM2.Cfg (BΓ K) L σ) : TM2.Cfg (BΓ K) L' σ :=
  ⟨c.l.map f, c.var, c.stk⟩

theorem step_emb {F : Frag K σ} {L' : Type} (f : F.L → L') (code' : L' → TM2.Stmt (BΓ K) L' σ)
    (hc : ∀ l, code' (f l) = relab f .halt (F.code l)) (c : TM2.Cfg (BΓ K) F.L σ) :
    TM2.step code' (embCfg f c) = (TM2.step F.code c).map (embCfg f) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
      show some (TM2.stepAux (code' (f l)) v S) =
        (some (TM2.stepAux (F.code l) v S)).map (embCfg f)
      rw [hc, stepAux_relab]
      generalize TM2.stepAux (F.code l) v S = c'
      obtain ⟨l', v', S'⟩ := c'
      cases l' <;> rfl

theorem iter_emb {F : Frag K σ} {L' : Type} (f : F.L → L') (code' : L' → TM2.Stmt (BΓ K) L' σ)
    (hc : ∀ l, code' (f l) = relab f .halt (F.code l)) : ∀ (t : ℕ) (c : TM2.Cfg (BΓ K) F.L σ),
    (flip bind (TM2.step code'))^[t] (some (embCfg f c)) =
      ((flip bind (TM2.step F.code))^[t] (some c)).map (embCfg f)
  | 0, c => rfl
  | t + 1, c => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_emb f code' hc t c]
      cases (flip bind (TM2.step F.code))^[t] (some c) with
      | none => rfl
      | some c'' => exact step_emb f code' hc c''

abbrev fork (test : TM2.Stmt (BΓ K) Bool σ) (F₁ F₂ : Frag K σ) : Frag K σ where
  L := Unit ⊕ F₁.L ⊕ F₂.L
  start := .inl ()
  code
    | .inl _ =>
        relab (fun b => bif b then .inr (.inl F₁.start) else .inr (.inr F₂.start)) .halt test
    | .inr (.inl l) => relab (fun l => .inr (.inl l)) .halt (F₁.code l)
    | .inr (.inr l) => relab (fun l => .inr (.inr l)) .halt (F₂.code l)

theorem RunsLe.forkT {test : TM2.Stmt (BΓ K) Bool σ} {F₁ F₂ : Frag K σ} {v v₁ v' : σ}
    {S S₁ S' : ∀ k, List (BΓ K k)} {B : ℕ} (h : TM2.stepAux test v S = ⟨some true, v₁, S₁⟩)
    (hF : RunsLe F₁ v₁ S₁ v' S' B) : RunsLe (fork test F₁ F₂) v S v' S' (B + 1) := by
  obtain ⟨t, ht, hr⟩ := hF
  refine ⟨t + 1, by omega, ?_⟩
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  have e1 : flip bind (TM2.step (fork test F₁ F₂).code)
      (some ⟨some (fork test F₁ F₂).start, v, S⟩) =
      some (embCfg (fun l => (Sum.inr (Sum.inl l) : (fork test F₁ F₂).L))
        ⟨some F₁.start, v₁, S₁⟩) := by
    show some (TM2.stepAux (relab _ _ test) v S) = _
    rw [stepAux_relab, h]; rfl
  rw [e1, iter_emb (F := F₁) (fun l => (Sum.inr (Sum.inl l) : (fork test F₁ F₂).L))
    (fork test F₁ F₂).code (fun _ => rfl) t, hr]
  rfl

theorem RunsLe.forkF {test : TM2.Stmt (BΓ K) Bool σ} {F₁ F₂ : Frag K σ} {v v₁ v' : σ}
    {S S₁ S' : ∀ k, List (BΓ K k)} {B : ℕ} (h : TM2.stepAux test v S = ⟨some false, v₁, S₁⟩)
    (hF : RunsLe F₂ v₁ S₁ v' S' B) : RunsLe (fork test F₁ F₂) v S v' S' (B + 1) := by
  obtain ⟨t, ht, hr⟩ := hF
  refine ⟨t + 1, by omega, ?_⟩
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  have e1 : flip bind (TM2.step (fork test F₁ F₂).code)
      (some ⟨some (fork test F₁ F₂).start, v, S⟩) =
      some (embCfg (fun l => (Sum.inr (Sum.inr l) : (fork test F₁ F₂).L))
        ⟨some F₂.start, v₁, S₁⟩) := by
    show some (TM2.stepAux (relab _ _ test) v S) = _
    rw [stepAux_relab, h]; rfl
  rw [e1, iter_emb (F := F₂) (fun l => (Sum.inr (Sum.inr l) : (fork test F₁ F₂).L))
    (fork test F₁ F₂).code (fun _ => rfl) t, hr]
  rfl

abbrev popTrue (a : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .pop a (fun _ o => o)
    (.branch (fun s => s == some true) (.goto fun _ => ()) (.load (fun _ => none) .halt))

theorem popTrue_true (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (l : List Bool)
    (h : S a = true :: l) :
    TM2.stepAux (popTrue a) v S = ⟨some (), some true, Function.update S a l⟩ := by
  simp [TM2.stepAux, h]

theorem popTrue_stop (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k))
    (h : (S a).head? ≠ some true) :
    TM2.stepAux (popTrue a) v S = ⟨none, none, Function.update S a (S a).tail⟩ := by
  cases hS : S a with
  | nil => simp [TM2.stepAux, hS]
  | cons b l =>
      cases b
      · simp [TM2.stepAux, hS]
      · simp [hS] at h

abbrev isNil (a : K) : TM2.Stmt (BΓ K) Bool (Option Bool) :=
  .peek a (fun _ o => o) (.branch (fun s => s.isSome) (.goto fun _ => false) (.goto fun _ => true))

theorem isNil_nil (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (h : S a = []) :
    TM2.stepAux (isNil a) v S = ⟨some true, none, S⟩ := by
  simp [TM2.stepAux, h]

theorem isNil_cons (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (h : S a ≠ []) :
    TM2.stepAux (isNil a) v S = ⟨some false, (S a).head?, S⟩ := by
  cases hS : S a with
  | nil => exact absurd hS h
  | cons b l => simp [TM2.stepAux, hS]

abbrev nonEmpty (a : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .peek a (fun _ o => o)
    (.branch (fun s => s.isSome) (.goto fun _ => ()) (.load (fun _ => none) .halt))

theorem nonEmpty_nil (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (h : S a = []) :
    TM2.stepAux (nonEmpty a) v S = ⟨none, none, S⟩ := by
  simp [TM2.stepAux, h]

theorem nonEmpty_cons (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (h : S a ≠ []) :
    TM2.stepAux (nonEmpty a) v S = ⟨some (), (S a).head?, S⟩ := by
  cases hS : S a with
  | nil => exact absurd hS h
  | cons b l => simp [TM2.stepAux, hS]

abbrev bitTest : TM2.Stmt (BΓ K) Bool (Option Bool) :=
  .branch (fun s => s == some true) (.goto fun _ => true) (.goto fun _ => false)

theorem bitTest_some (b : Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (bitTest (K := K)) (some b) S = ⟨some b, some b, S⟩ := by
  cases b <;> rfl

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

abbrev pushF (a : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .push a (fun _ => false) (.load (fun _ => none) .halt)

theorem stepAux_pushF (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (pushF a) v S = ⟨none, none, Function.update S a (false :: S a)⟩ := rfl

abbrev mvBits (a b : K) : Frag K (Option Bool) :=
  loop (popTest a) (blk (.push b (fun v => v.getD false) (.load (fun _ => none) .halt)))

theorem runs_mvBits {a b : K} (hab : a ≠ b) : ∀ (l : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)), S a = l →
    RunsLe (mvBits a b) v S none (Function.update (Function.update S a []) b (l.reverse ++ S b))
      (2 * l.length + 1)
  | [], v, S, h => by
      refine ((RunsLe.exit (popTest_none a v S h)).stk ?_).mono (by simp)
      stack_eq
  | x :: l, v, S, h => by
      have h1 := popTest_some a v S x l h
      have hb : TM2.stepAux (TM2.Stmt.push b (fun v => v.getD false)
          (.load (fun _ => none) .halt) : TM2.Stmt (BΓ K) Unit (Option Bool)) (some x)
          (Function.update S a l) =
          ⟨none, none, Function.update (Function.update S a l) b (x :: S b)⟩ := by
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hab)]
      have ih := runs_mvBits hab l none (Function.update (Function.update S a l) b (x :: S b))
        (by simp [hab])
      refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono (by simp; omega)
      stack_eq

abbrev dupBits (a b c : K) : Frag K (Option Bool) :=
  loop (popTest a) (blk (.push b (fun v => v.getD false)
    (.push c (fun v => v.getD false) (.load (fun _ => none) .halt))))

theorem runs_dupBits {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (l : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)), S a = l →
    RunsLe (dupBits a b c) v S none
      (Function.update (Function.update (Function.update S a []) b (l.reverse ++ S b)) c
        (l.reverse ++ S c)) (2 * l.length + 1)
  | [], v, S, h => by
      refine ((RunsLe.exit (popTest_none a v S h)).stk ?_).mono (by simp)
      stack_eq
  | x :: l, v, S, h => by
      have h1 := popTest_some a v S x l h
      have hb : TM2.stepAux (TM2.Stmt.push b (fun v => v.getD false)
          (.push c (fun v => v.getD false) (.load (fun _ => none) .halt)) :
          TM2.Stmt (BΓ K) Unit (Option Bool)) (some x) (Function.update S a l) =
          ⟨none, none, Function.update (Function.update (Function.update S a l) b (x :: S b)) c
            (x :: S c)⟩ := by
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hab), Function.update_of_ne (Ne.symm hac),
          Function.update_of_ne (Ne.symm hbc)]
      have ih := runs_dupBits hab hac hbc l none
        (Function.update (Function.update (Function.update S a l) b (x :: S b)) c (x :: S c))
        (by simp [hab, hac])
      refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono (by simp; omega)
      stack_eq

abbrev popE (a b : K) : Frag K (Option Bool) := loop (popTrue a) (blk (push1 b))

theorem runs_popE {a b : K} (hab : a ≠ b) (rest : List Bool) (hr : rest.head? ≠ some true) :
    ∀ (n : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ K k)), S a = u n ++ rest →
    RunsLe (popE a b) v S none (Function.update (Function.update S a rest.tail) b (u n ++ S b))
      (2 * n + 1)
  | 0, v, S, h => by
      have h0 := popTrue_stop a v S (by simpa [h] using hr)
      refine ((RunsLe.exit h0).stk ?_).mono (by omega)
      stack_eq
  | n + 1, v, S, h => by
      have h1 := popTrue_true a v S (u n ++ rest) (by simpa [List.replicate_succ] using h)
      have hb := stepAux_push1 b (some true) (Function.update S a (u n ++ rest))
      have ih := runs_popE hab rest hr n none
        (Function.update (Function.update S a (u n ++ rest)) b
          (true :: Function.update S a (u n ++ rest) b)) (by simp [upd_apply', hab])
      have r := RunsLe.iter h1 (RunsLe.blk hb) ih
      refine (r.stk ?_).mono (by omega)
      stack_eq
      simp [List.replicate_succ']

abbrev subStep (t b : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .push t (fun _ => true) (.pop b (fun _ _ => none) .halt)

theorem stepAux_subStep (t b : K) (htb : t ≠ b) (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (subStep t b) v S =
      ⟨none, none, Function.update (Function.update S t (true :: S t)) b (S b).tail⟩ := by
  simp [TM2.stepAux, Function.update_of_ne (Ne.symm htb)]

abbrev subF (a b t : K) : Frag K (Option Bool) :=
  seq (loop (popTest a) (blk (subStep t b))) (mv t a)

theorem runs_sub1 {a b t : K} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ∀ (m : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ K k)), S a = u m →
    RunsLe (loop (popTest a) (blk (subStep t b))) v S none
      (Function.update (Function.update (Function.update S a []) t (u m ++ S t)) b
        ((S b).drop m)) (2 * m + 1)
  | 0, v, S, h => by
      refine ((RunsLe.exit (popTest_none a v S h)).stk ?_).mono (by omega)
      stack_eq
  | m + 1, v, S, h => by
      have h1 := popTest_some a v S true (u m) (by simpa [List.replicate_succ] using h)
      have hb := stepAux_subStep t b (Ne.symm hbt) (some true) (Function.update S a (u m))
      have ih := runs_sub1 hab hat hbt m none
        (Function.update (Function.update (Function.update S a (u m)) t
          (true :: Function.update S a (u m) t)) b (Function.update S a (u m) b).tail)
        (by simp [upd_apply', hab, hat])
      have r := RunsLe.iter h1 (RunsLe.blk hb) ih
      refine (r.stk ?_).mono (by omega)
      stack_eq
      simp [List.replicate_succ']

theorem runs_sub {a b t : K} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (m : ℕ) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (h : S a = u m) (ht : S t = []) :
    RunsLe (subF a b t) v S none (Function.update S b ((S b).drop m)) (4 * m + 2) := by
  have r1 := runs_sub1 hab hat hbt m v S h
  have r2 := runs_mv (Ne.symm hat) m none
    (Function.update (Function.update (Function.update S a []) t (u m ++ S t)) b ((S b).drop m))
    (by simp [ht, Ne.symm hbt])
  have r := r1.seq r2
  refine (r.stk ?_).mono (by omega)
  stack_eq

def clrAll : List K → Frag K (Option Bool)
  | [] => blk .halt
  | k :: ks => seq (clr k) (clrAll ks)

theorem runs_clrAll : ∀ (ks : List K) (S T : ∀ k, List (BΓ K k)),
    (∀ k, k ∉ ks → S k = T k) → (∀ k ∈ ks, T k = []) →
    RunsLe (clrAll ks) none S none T ((ks.map fun k => 2 * (S k).length + 1).sum + 1)
  | [], S, T, hS, _ => by
      refine ((RunsLe.blk (s := TM2.Stmt.halt) rfl).stk ?_).mono (by simp)
      funext k
      exact hS k (by simp)
  | k :: ks, S, T, hS, hT => by
      have h1 := runs_clr k (S k) none S rfl
      have h2 := runs_clrAll ks (Function.update S k []) T
        (by
          intro k' hk'
          by_cases e : k' = k
          · rw [e, Function.update_self]; exact (hT k (by simp)).symm
          · rw [Function.update_of_ne e]; exact hS k' (by simp [e, hk']))
        (fun k' hk' => hT k' (by simp [hk']))
      refine (h1.seq h2).mono ?_
      simp only [List.map_cons, List.sum_cons]
      have : (ks.map fun k' => 2 * (Function.update S k [] k').length + 1).sum ≤
          (ks.map fun k' => 2 * (S k').length + 1).sum := by
        apply List.sum_le_sum
        intro k' _
        by_cases e : k' = k
        · subst e; simp
        · simp [Function.update_of_ne e]
      omega

end Prim

theorem encNats_nil : encNats [] = [] := rfl

theorem encNats_cons (n : ℕ) (l : List ℕ) : encNats (n :: l) = u n ++ false :: encNats l := by
  simp [encNats]

theorem encNats_append (l l' : List ℕ) : encNats (l ++ l') = encNats l ++ encNats l' := by
  simp [encNats]

theorem encNats_eq_nil (l : List ℕ) : encNats l = [] ↔ l = [] := by
  cases l with
  | nil => simp [encNats]
  | cons n l => simp [encNats_cons]

def parseStep (p : List ℕ × ℕ) (b : Bool) : List ℕ × ℕ :=
  if b then (p.1, p.2 + 1) else (p.2 :: p.1, 0)

def parse (w : Word) : List ℕ := (w.foldl parseStep ([], 0)).1.reverse

theorem foldl_parseStep_u (L : List ℕ) : ∀ (n a : ℕ),
    (u n).foldl parseStep (L, a) = (L, a + n)
  | 0, a => rfl
  | n + 1, a => by
      show (true :: List.replicate n true).foldl parseStep (L, a) = (L, a + (n + 1))
      rw [List.foldl_cons]
      show (u n).foldl parseStep (L, a + 1) = _
      rw [foldl_parseStep_u L n]
      congr 1
      omega

theorem foldl_parseStep_encNats : ∀ (l L : List ℕ),
    (encNats l).foldl parseStep (L, 0) = (l.reverse ++ L, 0)
  | [], L => rfl
  | n :: l, L => by
      rw [encNats_cons, List.foldl_append, foldl_parseStep_u, List.foldl_cons]
      simp only [parseStep, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [foldl_parseStep_encNats l]
      simp

theorem parse_encNats (l : List ℕ) : parse (encNats l) = l := by
  simp [parse, foldl_parseStep_encNats]

inductive RK (R Q : Type)
  | inp
  | outr
  | out
  | tmp
  | buf
  | reg (r : R)
  | lst (q : Q)
  deriving DecidableEq

@[ext]
structure St (R Q : Type) where
  regs : R → ℕ
  lists : Q → List ℕ
  inp : List Bool
  outr : List Bool

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

def toS (s : St R Q) : ∀ k : RK R Q, List (BΓ (RK R Q) k)
  | .inp => s.inp
  | .outr => s.outr
  | .out => []
  | .tmp => []
  | .buf => []
  | .reg r => u (s.regs r)
  | .lst q => encNats (s.lists q)

theorem toS_upd_reg (s : St R Q) (r : R) (m : ℕ) :
    Function.update (toS s) (.reg r) (u m) = toS { s with regs := Function.update s.regs r m } := by
  funext k
  cases k with
  | reg r' =>
      by_cases h : r' = r
      · subst h; simp [toS]
      · rw [Function.update_of_ne (by simpa using h)]; simp [toS, Function.update_of_ne h]
  | _ => rw [Function.update_of_ne (by simp)]; rfl

theorem toS_upd_lst (s : St R Q) (q : Q) (l : List ℕ) :
    Function.update (toS s) (.lst q) (encNats l) =
      toS { s with lists := Function.update s.lists q l } := by
  funext k
  cases k with
  | lst q' =>
      by_cases h : q' = q
      · subst h; simp [toS]
      · rw [Function.update_of_ne (by simpa using h)]; simp [toS, Function.update_of_ne h]
  | _ => rw [Function.update_of_ne (by simp)]; rfl

theorem toS_upd_outr (s : St R Q) (l : List Bool) :
    Function.update (toS s) .outr l = toS { s with outr := l } := by
  funext k
  cases k with
  | outr => simp [toS]
  | _ => rw [Function.update_of_ne (by simp)]; rfl

theorem toS_upd_inp (s : St R Q) (l : List Bool) :
    Function.update (toS s) .inp l = toS { s with inp := l } := by
  funext k
  cases k with
  | inp => simp [toS]
  | _ => rw [Function.update_of_ne (by simp)]; rfl

inductive Cmd (R Q : Type)
  | emit (bs : List Bool)
  | put (r : R)
  | clr (r : R)
  | addC (r : R) (c : ℕ)
  | subC (r : R) (c : ℕ)
  | add (r r' : R)
  | sub (r r' : R)
  | push (q : Q) (r : R)
  | pop (r : R) (q : Q)
  | wipe (q : Q)
  | copy (q q' : Q)
  | app (q q' : Q)
  | outL (q : Q)
  | seq (c₁ c₂ : Cmd R Q)
  | rep (r : R) (body : Cmd R Q)
  | each (r : R) (q : Q) (body : Cmd R Q)
  | ifZ (r : R) (c₁ c₂ : Cmd R Q)
  | ifNil (q : Q) (c₁ c₂ : Cmd R Q)
  | eachBit (c₀ c₁ : Cmd R Q)

namespace Cmd

def touches (r : R) : Cmd R Q → Prop
  | .put r' => r' = r
  | .clr r' => r' = r
  | .addC r' _ => r' = r
  | .subC r' _ => r' = r
  | .add r₁ r₂ => r₁ = r ∨ r₂ = r
  | .sub r₁ r₂ => r₁ = r ∨ r₂ = r
  | .push _ r' => r' = r
  | .pop r' _ => r' = r
  | .seq c₁ c₂ => touches r c₁ ∨ touches r c₂
  | .rep r' b => r' = r ∨ touches r b
  | .each r' _ b => r' = r ∨ touches r b
  | .ifZ r' c₁ c₂ => r' = r ∨ touches r c₁ ∨ touches r c₂
  | .ifNil _ c₁ c₂ => touches r c₁ ∨ touches r c₂
  | .eachBit c₀ c₁ => touches r c₀ ∨ touches r c₁
  | _ => False

def touchesL (q : Q) : Cmd R Q → Prop
  | .push q' _ => q' = q
  | .pop _ q' => q' = q
  | .wipe q' => q' = q
  | .copy q₁ q₂ => q₁ = q ∨ q₂ = q
  | .app q₁ q₂ => q₁ = q ∨ q₂ = q
  | .outL q' => q' = q
  | .seq c₁ c₂ => touchesL q c₁ ∨ touchesL q c₂
  | .rep _ b => touchesL q b
  | .each _ q' b => q' = q ∨ touchesL q b
  | .ifZ _ c₁ c₂ => touchesL q c₁ ∨ touchesL q c₂
  | .ifNil q' c₁ c₂ => q' = q ∨ touchesL q c₁ ∨ touchesL q c₂
  | .eachBit c₀ c₁ => touchesL q c₀ ∨ touchesL q c₁
  | _ => False

def rdInp : Cmd R Q → Prop
  | .seq c₁ c₂ => rdInp c₁ ∨ rdInp c₂
  | .rep _ b => rdInp b
  | .each _ _ b => rdInp b
  | .ifZ _ c₁ c₂ => rdInp c₁ ∨ rdInp c₂
  | .ifNil _ c₁ c₂ => rdInp c₁ ∨ rdInp c₂
  | .eachBit _ _ => True
  | _ => False

def WF : Cmd R Q → Prop
  | .add r r' => r ≠ r'
  | .sub r r' => r ≠ r'
  | .copy q q' => q ≠ q'
  | .app q q' => q ≠ q'
  | .seq c₁ c₂ => WF c₁ ∧ WF c₂
  | .rep r b => WF b ∧ ¬ touches r b
  | .each _ q b => WF b ∧ ¬ touchesL q b
  | .ifZ _ c₁ c₂ => WF c₁ ∧ WF c₂
  | .ifNil _ c₁ c₂ => WF c₁ ∧ WF c₂
  | .eachBit c₀ c₁ => WF c₀ ∧ WF c₁ ∧ ¬ rdInp c₀ ∧ ¬ rdInp c₁
  | _ => True

def repSem (f : St R Q → St R Q) (r : R) : ℕ → St R Q → St R Q
  | 0, s => s
  | n + 1, s => repSem f r n (f { s with regs := Function.update s.regs r n })

def eachSem (f : St R Q → St R Q) (r : R) (q : Q) : List ℕ → St R Q → St R Q
  | [], s => s
  | n :: ns, s => eachSem f r q ns
      (f { s with regs := Function.update s.regs r n, lists := Function.update s.lists q ns })

def bitSem (f₀ f₁ : St R Q → St R Q) : List Bool → St R Q → St R Q
  | [], s => s
  | b :: bs, s => bitSem f₀ f₁ bs ((if b then f₁ else f₀) { s with inp := bs })

def eval : Cmd R Q → St R Q → St R Q
  | .emit bs, s => { s with outr := bs.reverse ++ s.outr }
  | .put r, s => { s with outr := u (s.regs r) ++ s.outr }
  | .clr r, s => { s with regs := Function.update s.regs r 0 }
  | .addC r c, s => { s with regs := Function.update s.regs r (s.regs r + c) }
  | .subC r c, s => { s with regs := Function.update s.regs r (s.regs r - c) }
  | .add r r', s => { s with regs := Function.update s.regs r (s.regs r + s.regs r') }
  | .sub r r', s => { s with regs := Function.update s.regs r (s.regs r - s.regs r') }
  | .push q r, s => { s with lists := Function.update s.lists q (s.regs r :: s.lists q) }
  | .pop r q, s =>
      { s with
        regs := Function.update s.regs r ((s.lists q).headD 0)
        lists := Function.update s.lists q (s.lists q).tail }
  | .wipe q, s => { s with lists := Function.update s.lists q [] }
  | .copy q q', s => { s with lists := Function.update s.lists q' (s.lists q ++ s.lists q') }
  | .app q q', s =>
      { s with
        lists := Function.update (Function.update s.lists q []) q' (s.lists q ++ s.lists q') }
  | .outL q, s =>
      { s with
        outr := (encNats (s.lists q)).reverse ++ s.outr
        lists := Function.update s.lists q [] }
  | .seq c₁ c₂, s => eval c₂ (eval c₁ s)
  | .rep r b, s => repSem (eval b) r (s.regs r) s
  | .each r q b, s => eachSem (eval b) r q (s.lists q) s
  | .ifZ r c₁ c₂, s => if s.regs r = 0 then eval c₁ s else eval c₂ s
  | .ifNil q c₁ c₂, s => if s.lists q = [] then eval c₁ s else eval c₂ s
  | .eachBit c₀ c₁, s => bitSem (eval c₀) (eval c₁) s.inp s

def repCost (f : St R Q → St R Q) (g : St R Q → ℕ) (r : R) : ℕ → St R Q → ℕ
  | 0, _ => 1
  | n + 1, s =>
      repCost f g r n (f { s with regs := Function.update s.regs r n }) +
        g { s with regs := Function.update s.regs r n } + 1

def eachCost (f : St R Q → St R Q) (g : St R Q → ℕ) (r : R) (q : Q) :
    List ℕ → St R Q → ℕ
  | [], _ => 1
  | n :: ns, s =>
      eachCost f g r q ns
          (f { s with regs := Function.update s.regs r n, lists := Function.update s.lists q ns }) +
        (2 * s.regs r + 1 + (2 * n + 1) +
          g { s with
                regs := Function.update s.regs r n
                lists := Function.update s.lists q ns }) + 1

def bitCost (f₀ f₁ : St R Q → St R Q) (g₀ g₁ : St R Q → ℕ) : List Bool → St R Q → ℕ
  | [], _ => 1
  | b :: bs, s =>
      bitCost f₀ f₁ g₀ g₁ bs ((if b then f₁ else f₀) { s with inp := bs }) +
        ((if b then g₁ else g₀) { s with inp := bs } + 1) + 1

def cost : Cmd R Q → St R Q → ℕ
  | .emit _, _ => 1
  | .put r, s => 4 * s.regs r + 2
  | .clr r, s => 2 * s.regs r + 1
  | .addC _ _, _ => 1
  | .subC _ _, _ => 1
  | .add _ r', s => 4 * s.regs r' + 2
  | .sub _ r', s => 4 * s.regs r' + 2
  | .push _ r, s => 1 + (4 * s.regs r + 2)
  | .pop r q, s => 2 * s.regs r + 1 + (2 * (s.lists q).headD 0 + 1)
  | .wipe q, s => 2 * (encNats (s.lists q)).length + 1
  | .copy q _, s => 2 * (encNats (s.lists q)).length + 1 + (2 * (encNats (s.lists q)).length + 1)
  | .app q _, s => 2 * (encNats (s.lists q)).length + 1 + (2 * (encNats (s.lists q)).length + 1)
  | .outL q, s => 2 * (encNats (s.lists q)).length + 1
  | .seq c₁ c₂, s => cost c₁ s + cost c₂ (eval c₁ s)
  | .rep r b, s => repCost (eval b) (cost b) r (s.regs r) s
  | .each r q b, s => eachCost (eval b) (cost b) r q (s.lists q) s
  | .ifZ r c₁ c₂, s => (if s.regs r = 0 then cost c₁ s else cost c₂ s) + 1
  | .ifNil q c₁ c₂, s => (if s.lists q = [] then cost c₁ s else cost c₂ s) + 1
  | .eachBit c₀ c₁, s => bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) s.inp s

theorem eval_regs (r : R) : ∀ (c : Cmd R Q), ¬ touches r c → ∀ s, (eval c s).regs r = s.regs r
  | .emit _, _, _ => rfl
  | .put _, _, _ => rfl
  | .clr r', h, s => by simp [eval, touches] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .addC r' _, h, s => by simp [eval, touches] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .subC r' _, h, s => by simp [eval, touches] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .add r₁ r₂, h, s => by
      simp only [touches, not_or] at h
      simp [eval, Function.update_of_ne (Ne.symm h.1)]
  | .sub r₁ r₂, h, s => by
      simp only [touches, not_or] at h
      simp [eval, Function.update_of_ne (Ne.symm h.1)]
  | .push _ _, _, _ => rfl
  | .pop r' _, h, s => by simp [eval, touches] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .wipe _, _, _ => rfl
  | .copy _ _, _, _ => rfl
  | .app _ _, _, _ => rfl
  | .outL _, _, _ => rfl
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
  | .each r' q b, h, s => by
      simp only [touches, not_or] at h
      simp only [eval]
      generalize s.lists q = l
      induction l generalizing s with
      | nil => rfl
      | cons n ns ih =>
          simp only [eachSem]
          rw [ih, eval_regs r b h.2]
          simp [Function.update_of_ne (Ne.symm h.1)]
  | .ifZ r' c₁ c₂, h, s => by
      simp only [touches, not_or] at h
      simp only [eval]
      split_ifs
      · exact eval_regs r c₁ h.2.1 s
      · exact eval_regs r c₂ h.2.2 s
  | .ifNil _ c₁ c₂, h, s => by
      simp only [touches, not_or] at h
      simp only [eval]
      split_ifs
      · exact eval_regs r c₁ h.1 s
      · exact eval_regs r c₂ h.2 s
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
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [eval_regs r c₀ h.1]
          · simp only [↓reduceIte]; rw [eval_regs r c₁ h.2]

theorem eval_lists (q : Q) : ∀ (c : Cmd R Q), ¬ touchesL q c →
    ∀ s, (eval c s).lists q = s.lists q
  | .emit _, _, _ => rfl
  | .put _, _, _ => rfl
  | .clr _, _, _ => rfl
  | .addC _ _, _, _ => rfl
  | .subC _ _, _, _ => rfl
  | .add _ _, _, _ => rfl
  | .sub _ _, _, _ => rfl
  | .push q' _, h, s => by simp [eval, touchesL] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .pop _ q', h, s => by simp [eval, touchesL] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .wipe q', h, s => by simp [eval, touchesL] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .copy q₁ q₂, h, s => by
      simp only [touchesL, not_or] at h
      simp [eval, Function.update_of_ne (Ne.symm h.2)]
  | .app q₁ q₂, h, s => by
      simp only [touchesL, not_or] at h
      simp [eval, Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]
  | .outL q', h, s => by simp [eval, touchesL] at h ⊢; rw [Function.update_of_ne (Ne.symm h)]
  | .seq c₁ c₂, h, s => by
      simp only [touchesL, not_or] at h
      simp only [eval]
      rw [eval_lists q c₂ h.2, eval_lists q c₁ h.1]
  | .rep r' b, h, s => by
      simp only [touchesL] at h
      simp only [eval]
      generalize s.regs r' = n
      induction n generalizing s with
      | zero => rfl
      | succ n ih =>
          simp only [repSem]
          rw [ih, eval_lists q b h]
  | .each r' q' b, h, s => by
      simp only [touchesL, not_or] at h
      simp only [eval]
      generalize s.lists q' = l
      induction l generalizing s with
      | nil => rfl
      | cons n ns ih =>
          simp only [eachSem]
          rw [ih, eval_lists q b h.2]
          simp [Function.update_of_ne (Ne.symm h.1)]
  | .ifZ _ c₁ c₂, h, s => by
      simp only [touchesL, not_or] at h
      simp only [eval]
      split_ifs
      · exact eval_lists q c₁ h.1 s
      · exact eval_lists q c₂ h.2 s
  | .ifNil _ c₁ c₂, h, s => by
      simp only [touchesL, not_or] at h
      simp only [eval]
      split_ifs
      · exact eval_lists q c₁ h.2.1 s
      · exact eval_lists q c₂ h.2.2 s
  | .eachBit c₀ c₁, h, s => by
      simp only [touchesL, not_or] at h
      simp only [eval]
      generalize s.inp = l
      induction l generalizing s with
      | nil => rfl
      | cons b bs ih =>
          simp only [bitSem]
          rw [ih]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [eval_lists q c₀ h.1]
          · simp only [↓reduceIte]; rw [eval_lists q c₁ h.2]

theorem eval_inp : ∀ (c : Cmd R Q), ¬ rdInp c → ∀ s, (eval c s).inp = s.inp
  | .emit _, _, _ => rfl
  | .put _, _, _ => rfl
  | .clr _, _, _ => rfl
  | .addC _ _, _, _ => rfl
  | .subC _ _, _, _ => rfl
  | .add _ _, _, _ => rfl
  | .sub _ _, _, _ => rfl
  | .push _ _, _, _ => rfl
  | .pop _ _, _, _ => rfl
  | .wipe _, _, _ => rfl
  | .copy _ _, _, _ => rfl
  | .app _ _, _, _ => rfl
  | .outL _, _, _ => rfl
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
  | .each _ q b, h, s => by
      simp only [rdInp] at h
      simp only [eval]
      generalize s.lists q = l
      induction l generalizing s with
      | nil => rfl
      | cons n ns ih => simp only [eachSem]; rw [ih, eval_inp b h]
  | .ifZ _ c₁ c₂, h, s => by
      simp only [rdInp, not_or] at h
      simp only [eval]
      split_ifs
      · exact eval_inp c₁ h.1 s
      · exact eval_inp c₂ h.2 s
  | .ifNil _ c₁ c₂, h, s => by
      simp only [rdInp, not_or] at h
      simp only [eval]
      split_ifs
      · exact eval_inp c₁ h.1 s
      · exact eval_inp c₂ h.2 s
  | .eachBit _ _, h, _ => absurd trivial h

abbrev popF (r : R) (q : Q) : Frag (RK R Q) (Option Bool) :=
  Poly.seq (Poly.clr (.reg r)) (popE (.lst q) (.reg r))

theorem runs_popF (r : R) (q : Q) (v : Option Bool) (s : St R Q) :
    RunsLe (popF r q) v (toS s) none
      (toS { s with
        regs := Function.update s.regs r ((s.lists q).headD 0)
        lists := Function.update s.lists q (s.lists q).tail })
      (2 * s.regs r + 1 + (2 * (s.lists q).headD 0 + 1)) := by
  have h1 := runs_clr (RK.reg r : RK R Q) (u (s.regs r)) v (toS s) rfl
  rw [List.length_replicate, show ([] : List Bool) = u 0 from rfl, toS_upd_reg] at h1
  refine h1.seq ?_
  set s0 : St R Q := { s with regs := Function.update s.regs r 0 } with hs0
  cases hl : s.lists q with
  | nil =>
      have h2 := runs_popE (K := RK R Q) (a := .lst q) (b := .reg r) (by simp) []
        (by simp) 0 none (toS s0) (by simp [toS, hs0, hl, encNats])
      refine h2.stk ?_
      rw [show (List.tail [] : List Bool) = encNats [] from rfl, toS_upd_lst]
      rw [show u 0 ++ toS s0 (.reg r) = u 0 by simp [toS, hs0]]
      rw [toS_upd_reg]
      congr 1
      simp [hs0]
  | cons n ns =>
      have h2 := runs_popE (K := RK R Q) (a := .lst q) (b := .reg r) (by simp)
        (false :: encNats ns) (by simp) n none (toS s0) (by simp [toS, hs0, hl, encNats_cons])
      refine h2.stk ?_
      rw [show (List.tail (false :: encNats ns)) = encNats ns from rfl, toS_upd_lst]
      rw [show u n ++ toS s0 (.reg r) = u n by simp [toS, hs0]]
      rw [toS_upd_reg]
      congr 1
      simp [hs0]

def compile : Cmd R Q → Frag (RK R Q) (Option Bool)
  | .emit bs => blk (pushBits .outr bs)
  | .put r => cp (.reg r) .outr .tmp
  | .clr r => Poly.clr (.reg r)
  | .addC r c => blk (pushU (.reg r) c)
  | .subC r c => blk (popU (.reg r) c)
  | .add r r' => cp (.reg r') (.reg r) .tmp
  | .sub r r' => subF (.reg r') (.reg r) .tmp
  | .push q r => Poly.seq (blk (pushF (.lst q))) (cp (.reg r) (.lst q) .tmp)
  | .pop r q => popF r q
  | .wipe q => Poly.clr (.lst q)
  | .copy q q' => Poly.seq (mvBits (.lst q) .buf) (dupBits .buf (.lst q) (.lst q'))
  | .app q q' => Poly.seq (mvBits (.lst q) .buf) (mvBits .buf (.lst q'))
  | .outL q => mvBits (.lst q) .outr
  | .seq c₁ c₂ => Poly.seq (compile c₁) (compile c₂)
  | .rep r b => loop (popTest (.reg r)) (compile b)
  | .each r q b => loop (nonEmpty (.lst q)) (Poly.seq (popF r q) (compile b))
  | .ifZ r c₁ c₂ => fork (isNil (.reg r)) (compile c₁) (compile c₂)
  | .ifNil q c₁ c₂ => fork (isNil (.lst q)) (compile c₁) (compile c₂)
  | .eachBit c₀ c₁ => loop (popTest .inp) (fork bitTest (compile c₁) (compile c₀))

theorem compile_ok : ∀ (c : Cmd R Q), WF c → ∀ (v : Option Bool) (s : St R Q),
    RunsLe (compile c) v (toS s) none (toS (eval c s)) (cost c s)
  | .emit bs, _, v, s => by
      refine (RunsLe.blk (stepAux_pushBits .outr bs v (toS s))).stk ?_
      rw [toS_upd_outr]; rfl
  | .put r, _, v, s => by
      refine (runs_cp (K := RK R Q) (a := .reg r) (b := .outr) (t := .tmp) (by simp) (by simp)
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
      have hrr : (RK.reg r' : RK R Q) ≠ .reg r := by simpa [WF, eq_comm] using h
      refine (runs_cp hrr (by simp) (by simp) (s.regs r') v (toS s) rfl rfl).stk ?_
      have e : u (s.regs r') ++ toS s (.reg r) = u (s.regs r + s.regs r') := by
        show List.replicate (s.regs r') true ++ List.replicate (s.regs r) true =
          List.replicate (s.regs r + s.regs r') true
        rw [List.replicate_append_replicate, Nat.add_comm]
      rw [e, toS_upd_reg]; rfl
  | .sub r r', h, v, s => by
      have hrr : (RK.reg r' : RK R Q) ≠ .reg r := by simpa [WF, eq_comm] using h
      refine (runs_sub hrr (by simp) (by simp) (s.regs r') v (toS s) rfl rfl).stk ?_
      rw [show (toS s (.reg r)).drop (s.regs r') = u (s.regs r - s.regs r') by
        simp [toS, List.drop_replicate], toS_upd_reg]; rfl
  | .push q r, _, v, s => by
      have h1 := RunsLe.blk (stepAux_pushF (RK.lst q : RK R Q) v (toS s))
      have h2 := runs_cp (K := RK R Q) (a := .reg r) (b := .lst q) (t := .tmp) (by simp)
        (by simp) (by simp) (s.regs r) none
        (Function.update (toS s) (.lst q) (false :: toS s (.lst q))) (by simp [toS]) (by simp [toS])
      refine (h1.seq h2).stk ?_
      rw [Function.update_idem, Function.update_self]
      rw [show u (s.regs r) ++ false :: toS s (.lst q) = encNats (s.regs r :: s.lists q) by
        simp [toS, encNats_cons], toS_upd_lst]; rfl
  | .pop r q, _, v, s => runs_popF r q v s
  | .wipe q, _, v, s => by
      have h := runs_clr (RK.lst q : RK R Q) (encNats (s.lists q)) v (toS s) rfl
      refine h.stk ?_
      rw [← encNats_nil, toS_upd_lst]; rfl
  | .copy q q', h, v, s => by
      have hq : (RK.lst q : RK R Q) ≠ .lst q' := by simpa [WF] using h
      have h1 := runs_mvBits (K := RK R Q) (a := .lst q) (b := .buf) (by simp)
        (encNats (s.lists q)) v (toS s) rfl
      have h2 := runs_dupBits (K := RK R Q) (a := .buf) (b := .lst q) (c := .lst q') (by simp)
        (by simp) hq (encNats (s.lists q)).reverse none
        (Function.update (Function.update (toS s) (.lst q) []) .buf
          ((encNats (s.lists q)).reverse ++ toS s .buf)) (by simp [toS])
      rw [List.length_reverse] at h2
      refine (h1.seq h2).stk ?_
      have e : toS (eval (.copy q q') s) = Function.update (toS s) (.lst q')
          (encNats (s.lists q ++ s.lists q')) := by
        rw [toS_upd_lst]; rfl
      rw [e]
      funext k
      simp only [upd_apply']
      split_ifs <;> subst_vars <;> simp_all [toS, encNats_append]
  | .app q q', h, v, s => by
      have hq : (RK.lst q : RK R Q) ≠ .lst q' := by simpa [WF] using h
      have h1 := runs_mvBits (K := RK R Q) (a := .lst q) (b := .buf) (by simp)
        (encNats (s.lists q)) v (toS s) rfl
      have h2 := runs_mvBits (K := RK R Q) (a := .buf) (b := .lst q') (by simp)
        (encNats (s.lists q)).reverse none
        (Function.update (Function.update (toS s) (.lst q) []) .buf
          ((encNats (s.lists q)).reverse ++ toS s .buf)) (by simp [toS])
      rw [List.length_reverse] at h2
      refine (h1.seq h2).stk ?_
      have e : toS (eval (.app q q') s) = Function.update (Function.update (toS s) (.lst q)
          (encNats [])) (.lst q') (encNats (s.lists q ++ s.lists q')) := by
        rw [toS_upd_lst, toS_upd_lst]; rfl
      rw [e]
      funext k
      simp only [upd_apply']
      split_ifs <;> subst_vars <;> simp_all [toS, encNats_append, encNats_nil]
  | .outL q, _, v, s => by
      have h := runs_mvBits (K := RK R Q) (a := .lst q) (b := .outr) (by simp)
        (encNats (s.lists q)) v (toS s) rfl
      refine h.stk ?_
      rw [← encNats_nil, toS_upd_lst, toS_upd_outr]; rfl
  | .seq c₁ c₂, h, v, s =>
      (compile_ok c₁ h.1 v s).seq (compile_ok c₂ h.2 none (eval c₁ s))
  | .rep r b, h, v, s => by
      have hb := compile_ok b h.1
      have key : ∀ (n : ℕ) (v : Option Bool) (s : St R Q), s.regs r = n →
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
            rw [toS_upd_reg] at h1
            have hr := ih none (eval b { s with regs := Function.update s.regs r n })
              (by rw [eval_regs r b h.2]; simp)
            exact RunsLe.iter h1 (hb (some true) _) hr
      exact key (s.regs r) v s rfl
  | .each r q b, h, v, s => by
      have hb := compile_ok b h.1
      have key : ∀ (l : List ℕ) (v : Option Bool) (s : St R Q), s.lists q = l →
          RunsLe (loop (nonEmpty (.lst q)) (Poly.seq (popF r q) (compile b))) v (toS s) none
            (toS (eachSem (eval b) r q l s)) (eachCost (eval b) (cost b) r q l s) := by
        intro l
        induction l with
        | nil =>
            intro v s hs
            exact RunsLe.exit (nonEmpty_nil (.lst q) v (toS s) (by simp [toS, hs, encNats]))
        | cons n ns ih =>
            intro v s hs
            have h1 := nonEmpty_cons (.lst q) v (toS s) (by simp [toS, hs, encNats_cons])
            have hp := runs_popF r q ((toS s (.lst q)).head?) s
            rw [hs] at hp
            simp only [List.headD_cons, List.tail_cons] at hp
            have hr := ih none (eval b { s with
                regs := Function.update s.regs r n
                lists := Function.update s.lists q ns }) (by rw [eval_lists q b h.2]; simp)
            exact RunsLe.iter h1 (hp.seq (hb none _)) hr
      exact key (s.lists q) v s rfl
  | .ifZ r c₁ c₂, h, v, s => by
      by_cases hz : s.regs r = 0
      · have h0 := isNil_nil (RK.reg r : RK R Q) v (toS s) (by simp [toS, hz])
        have r1 := RunsLe.forkT (F₂ := compile c₂) h0 (compile_ok c₁ h.1 none s)
        have e1 : eval (.ifZ r c₁ c₂) s = eval c₁ s := by simp [eval, hz]
        have e2 : cost (.ifZ r c₁ c₂) s = cost c₁ s + 1 := by simp [cost, hz]
        rw [e1, e2]; exact r1
      · have h0 := isNil_cons (RK.reg r : RK R Q) v (toS s) (by simp [toS, hz])
        have r1 := RunsLe.forkF (F₁ := compile c₁) h0 (compile_ok c₂ h.2 _ s)
        have e1 : eval (.ifZ r c₁ c₂) s = eval c₂ s := by simp [eval, hz]
        have e2 : cost (.ifZ r c₁ c₂) s = cost c₂ s + 1 := by simp [cost, hz]
        rw [e1, e2]; exact r1
  | .ifNil q c₁ c₂, h, v, s => by
      by_cases hz : s.lists q = []
      · have h0 := isNil_nil (RK.lst q : RK R Q) v (toS s) (by simp [toS, hz, encNats])
        have r1 := RunsLe.forkT (F₂ := compile c₂) h0 (compile_ok c₁ h.1 none s)
        have e1 : eval (.ifNil q c₁ c₂) s = eval c₁ s := by simp [eval, hz]
        have e2 : cost (.ifNil q c₁ c₂) s = cost c₁ s + 1 := by simp [cost, hz]
        rw [e1, e2]; exact r1
      · have h0 := isNil_cons (RK.lst q : RK R Q) v (toS s)
          (by simpa [toS, encNats_eq_nil] using hz)
        have r1 := RunsLe.forkF (F₁ := compile c₁) h0 (compile_ok c₂ h.2 _ s)
        have e1 : eval (.ifNil q c₁ c₂) s = eval c₂ s := by simp [eval, hz]
        have e2 : cost (.ifNil q c₁ c₂) s = cost c₂ s + 1 := by simp [cost, hz]
        rw [e1, e2]; exact r1
  | .eachBit c₀ c₁, h, v, s => by
      obtain ⟨h₀, h₁, n₀, n₁⟩ := h
      have hb₀ := compile_ok c₀ h₀
      have hb₁ := compile_ok c₁ h₁
      have key : ∀ (l : List Bool) (v : Option Bool) (s : St R Q), s.inp = l →
          RunsLe (loop (popTest .inp) (fork bitTest (compile c₁) (compile c₀))) v (toS s) none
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
            rw [toS_upd_inp] at h1
            cases b
            · have hr := ih none (eval c₀ { s with inp := bs }) (by rw [eval_inp c₀ n₀])
              exact RunsLe.iter h1 (RunsLe.forkF (bitTest_some false _) (hb₀ (some false) _)) hr
            · have hr := ih none (eval c₁ { s with inp := bs }) (by rw [eval_inp c₁ n₁])
              exact RunsLe.iter h1 (RunsLe.forkT (bitTest_some true _) (hb₁ (some true) _)) hr
      exact key s.inp v s rfl

def rev (q q' : Q) (a : R) : Cmd R Q := .each a q (.push q' a)

def first (r : R) (q : Q) : Cmd R Q := .ifNil q (.clr r) (.seq (.pop r q) (.push q r))

def loader (q t : Q) (a : R) : Cmd R Q :=
  .seq (.eachBit (.seq (.push t a) (.clr a)) (.addC a 1)) (.seq (rev t q a) (.clr a))

omit [DecidableEq R] [DecidableEq Q] in
theorem WF_rev {q q' : Q} (h : q ≠ q') (a : R) : WF (rev q q' a) := by
  simp [rev, WF, touchesL, Ne.symm h]

omit [DecidableEq R] [DecidableEq Q] in
theorem WF_first (r : R) (q : Q) : WF (first r q) := by
  simp [first, WF]

omit [DecidableEq R] [DecidableEq Q] in
theorem WF_loader {q t : Q} (h : q ≠ t) (a : R) : WF (loader q t a) := by
  simp [loader, rev, WF, touchesL, rdInp, h]

theorem eval_first (r : R) (q : Q) (s : St R Q) :
    eval (first r q) s = { s with regs := Function.update s.regs r ((s.lists q).headD 0) } := by
  show (if s.lists q = [] then eval (.clr r) s else eval (.seq (.pop r q) (.push q r)) s) = _
  cases hl : s.lists q with
  | nil => simp only [↓reduceIte]; rfl
  | cons n ns =>
      simp only [reduceCtorEq, ↓reduceIte]
      apply St.ext
      · simp [eval, hl]
      · funext k
        by_cases e : k = q
        · rw [e]; simp [eval, hl]
        · simp [eval, Function.update_of_ne e]
      · rfl
      · rfl

theorem eval_rev {q q' : Q} (h : q ≠ q') (a : R) : ∀ (l : List ℕ) (s : St R Q), s.lists q = l →
    eval (rev q q' a) s =
      { s with
        regs := Function.update s.regs a (l.getLastD (s.regs a))
        lists := Function.update (Function.update s.lists q []) q' (l.reverse ++ s.lists q') }
  | [], s, hs => by
      have e : eval (rev q q' a) s = s := by
        show eachSem (eval (.push q' a)) a q (s.lists q) s = s
        rw [hs]; rfl
      rw [e]
      apply St.ext
      · simp
      · funext k
        by_cases e1 : k = q'
        · rw [e1]; simp
        · by_cases e2 : k = q
          · rw [e2]; simp [h, hs]
          · simp [Function.update_of_ne e1, Function.update_of_ne e2]
      · rfl
      · rfl
  | n :: ns, s, hs => by
      have hs2 : (eval (.push q' a) { s with
          regs := Function.update s.regs a n
          lists := Function.update s.lists q ns }).lists q = ns := by
        simp [eval, Function.update_of_ne h]
      have e : eval (rev q q' a) s = eval (rev q q' a) (eval (.push q' a)
          { s with
            regs := Function.update s.regs a n
            lists := Function.update s.lists q ns }) := by
        show eachSem (eval (.push q' a)) a q (s.lists q) s =
          eachSem (eval (.push q' a)) a q ((eval (.push q' a)
            { s with
              regs := Function.update s.regs a n
              lists := Function.update s.lists q ns }).lists q) _
        rw [hs, hs2]; rfl
      rw [e, eval_rev h a ns _ hs2]
      apply St.ext
      · rw [List.getLastD_cons]; simp [eval]
      · funext k
        by_cases e1 : k = q'
        · rw [e1]; simp [eval, Function.update_of_ne (Ne.symm h)]
        · by_cases e2 : k = q
          · rw [e2]; simp [eval, h]
          · simp [eval, Function.update_of_ne e1, Function.update_of_ne e2]
      · rfl
      · rfl

theorem bitSem_loader {t : Q} (a : R) : ∀ (bs : List Bool) (s : St R Q), s.inp = bs →
    bitSem (eval (.seq (.push t a) (.clr a))) (eval (.addC a 1)) bs s =
      { s with
        inp := []
        regs := Function.update s.regs a (bs.foldl parseStep (s.lists t, s.regs a)).2
        lists := Function.update s.lists t (bs.foldl parseStep (s.lists t, s.regs a)).1 }
  | [], s, hs => by
      apply St.ext
      · simp [bitSem]
      · simp [bitSem]
      · simp [bitSem, hs]
      · rfl
  | b :: bs, s, hs => by
      simp only [bitSem]
      rw [bitSem_loader a bs _ (by cases b <;> simp [eval])]
      cases b
      · apply St.ext
        · simp [eval, parseStep]
        · simp [eval, parseStep]
        · rfl
        · rfl
      · apply St.ext
        · simp [eval, parseStep]
        · simp [eval, parseStep]
        · rfl
        · rfl

theorem eval_loader {q t : Q} (h : q ≠ t) (a : R) (s : St R Q) (hq : s.lists q = [])
    (ht : s.lists t = []) (ha : s.regs a = 0) :
    eval (loader q t a) s =
      { s with inp := [], lists := Function.update s.lists q (parse s.inp) } := by
  show eval (.clr a) (eval (rev t q a)
    (bitSem (eval (.seq (.push t a) (.clr a))) (eval (.addC a 1)) s.inp s)) = _
  rw [bitSem_loader a s.inp s rfl, eval_rev (Ne.symm h) a _ _ rfl]
  apply St.ext
  · funext k
    by_cases e : k = a
    · rw [e]; simp [eval, ha]
    · simp [eval, Function.update_of_ne e]
  · funext k
    by_cases e1 : k = q
    · rw [e1]; simp [eval, h, hq, ht, ha, parse]
    · by_cases e2 : k = t
      · rw [e2]; simp [eval, Ne.symm h, ht]
      · simp [eval, Function.update_of_ne e1, Function.update_of_ne e2]
  · rfl
  · rfl

end Cmd

section Package

variable [Fintype R] [Fintype Q]

instance : Fintype (RK R Q) where
  elems := {.inp, .outr, .out, .tmp, .buf} ∪
    (Finset.univ.map ⟨RK.reg, fun _ _ h => by cases h; rfl⟩) ∪
    (Finset.univ.map ⟨RK.lst, fun _ _ h => by cases h; rfl⟩)
  complete k := by
    cases k with
    | reg r =>
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_map.2 ⟨r, Finset.mem_univ _, rfl⟩))
    | lst q => exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨q, Finset.mem_univ _, rfl⟩)
    | _ => simp

noncomputable def keys : List (RK R Q) :=
  (Finset.univ : Finset R).toList.map RK.reg ++ (Finset.univ : Finset Q).toList.map RK.lst

namespace Cmd

noncomputable def finish (c : Cmd R Q) : Frag (RK R Q) (Option Bool) :=
  Poly.seq (compile c) (Poly.seq (Poly.clr .inp) (Poly.seq (mvBits .outr .out) (clrAll keys)))

noncomputable abbrev progTM (c : Cmd R Q) : FinTM2 := toTM (finish c) .inp .out none

def init (x : List Bool) : St R Q := ⟨fun _ => 0, fun _ => [], x, []⟩

noncomputable def wrapCost (s : St R Q) : ℕ :=
  (2 * s.inp.length + 1) + ((2 * s.outr.length + 1) +
    (((Finset.univ : Finset R).toList.map fun r => 2 * s.regs r + 1).sum +
      ((Finset.univ : Finset Q).toList.map fun q => 2 * (encNats (s.lists q)).length + 1).sum
      + 1))

theorem prog_outputs (c : Cmd R Q) (hc : WF c) (x : List Bool) :
    ∃ t ≤ cost c (init x) + wrapCost (eval c (init x)),
      (flip bind (TM2.step (finish c).code))^[t] (some (initList (progTM c) x)) =
        some (haltList (progTM c) (eval c (init x)).outr.reverse) := by
  set s := eval c (init x) with hs
  have h1 := compile_ok c hc none (init x)
  have h2 := runs_clr (K := RK R Q) RK.inp s.inp none (toS s) rfl
  have h3 := runs_mvBits (K := RK R Q) (a := .outr) (b := .out) (by simp) s.outr none
    (Function.update (toS s) .inp []) (by simp [toS])
  set S₃ := Function.update (Function.update (Function.update (toS s) .inp []) .outr [])
      .out (s.outr.reverse ++ Function.update (toS s) .inp [] .out) with hS₃
  have h4 := runs_clrAll (keys : List (RK R Q)) S₃
    (fun k => if k = .out then s.outr.reverse else [])
    (by
      intro k hk
      cases k with
      | reg r => simp [keys] at hk
      | lst q => simp [keys] at hk
      | _ => simp [hS₃, toS])
    (by
      intro k hk
      simp only [keys, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨r, -, rfl⟩ | ⟨q, -, rfl⟩ <;> simp)
  have hall := h1.seq (h2.seq (h3.seq h4))
  have e0 : toS (init x : St R Q) = fun k => if k = .inp then x else [] := by
    funext k
    cases k <;> simp [toS, init, encNats]
  have eB : (keys.map fun k => 2 * (S₃ k).length + 1).sum =
      ((Finset.univ : Finset R).toList.map fun r => 2 * s.regs r + 1).sum +
        ((Finset.univ : Finset Q).toList.map fun q =>
          2 * (encNats (s.lists q)).length + 1).sum := by
    simp [keys, hS₃, toS, Function.comp_def]
  rw [e0, eB] at hall
  have hall' := toTM_outputs (finish c) .inp .out none x s.outr.reverse _ hall
  obtain ⟨t, ht, hr⟩ := hall'
  exact ⟨t, le_trans ht (by unfold wrapCost; omega), hr⟩

theorem prog_poly (c : Cmd R Q) (hc : WF c) (f : List Bool → List Bool)
    (hf : ∀ x, (eval c (init x)).outr.reverse = f x) (P : Polynomial ℕ)
    (hP : ∀ x, cost c (init x) + wrapCost (eval c (init x)) ≤ P.eval x.length) :
    PolyTimeFun f := by
  refine ⟨{
    tm := progTM c
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := P
    outputsFun := fun x => ?_ }⟩
  have h := prog_outputs c hc x
  have hx : ((Computability.encodingList Bool).encode x).map (Equiv.refl Bool).invFun = x := by
    simp [Computability.encodingList]
  have hy : ((Computability.encodingList Bool).encode (f x)).map (Equiv.refl Bool).invFun =
      (eval c (init x)).outr.reverse := by
    simp [Computability.encodingList, hf x]
  refine ⟨⟨h.choose, ?_⟩, ?_⟩
  · show (flip bind (TM2.step (finish c).code))^[h.choose] (some (initList (progTM c)
      (((Computability.encodingList Bool).encode x).map (Equiv.refl Bool).invFun))) =
      some (haltList (progTM c)
        (((Computability.encodingList Bool).encode (f x)).map (Equiv.refl Bool).invFun))
    rw [hx, hy]; exact h.choose_spec.2
  · have h1 := h.choose_spec.1
    have h2 := hP x
    simp only [Computability.encodingList, id_eq]
    omega

end Cmd

end Package

end B0015.Poly
