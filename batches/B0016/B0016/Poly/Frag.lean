module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0016.Poly

open Turing

variable {K : Type} [DecidableEq K] {σ : Type}

abbrev BΓ (K : Type) : K → Type := fun _ => Bool

structure Frag (K σ : Type) where
  L : Type
  [fin : Fintype L]
  start : L
  code : L → TM2.Stmt (BΓ K) L σ

attribute [instance] Frag.fin

def relab {L L' : Type} (f : L → L') (h : TM2.Stmt (BΓ K) L' σ) :
    TM2.Stmt (BΓ K) L σ → TM2.Stmt (BΓ K) L' σ
  | .push k g q => .push k g (relab f h q)
  | .peek k g q => .peek k g (relab f h q)
  | .pop k g q => .pop k g (relab f h q)
  | .load g q => .load g (relab f h q)
  | .branch g q₁ q₂ => .branch g (relab f h q₁) (relab f h q₂)
  | .goto g => .goto (f ∘ g)
  | .halt => h

def relabCfg {L L' : Type} (f : L → L') (h : TM2.Stmt (BΓ K) L' σ)
    (c : TM2.Cfg (BΓ K) L σ) : TM2.Cfg (BΓ K) L' σ :=
  match c.l with
  | some l => ⟨some (f l), c.var, c.stk⟩
  | none => TM2.stepAux h c.var c.stk

theorem stepAux_relab {L L' : Type} (f : L → L') (h : TM2.Stmt (BΓ K) L' σ) :
    ∀ (q : TM2.Stmt (BΓ K) L σ) (v : σ) (S : ∀ k, List (BΓ K k)),
      TM2.stepAux (relab f h q) v S = relabCfg f h (TM2.stepAux q v S)
  | .push k g q, v, S => stepAux_relab f h q _ _
  | .peek k g q, v, S => stepAux_relab f h q _ _
  | .pop k g q, v, S => stepAux_relab f h q _ _
  | .load g q, v, S => stepAux_relab f h q _ _
  | .branch g q₁ q₂, v, S => by
      simp only [relab, TM2.stepAux]
      cases g v
      · exact stepAux_relab f h q₂ v S
      · exact stepAux_relab f h q₁ v S
  | .goto g, v, S => rfl
  | .halt, v, S => rfl

def Runs (F : Frag K σ) (v : σ) (S : ∀ k, List (BΓ K k)) (v' : σ) (S' : ∀ k, List (BΓ K k))
    (t : ℕ) : Prop :=
  (flip bind (TM2.step F.code))^[t] (some ⟨some F.start, v, S⟩) = some ⟨none, v', S'⟩

abbrev seq (F G : Frag K σ) : Frag K σ where
  L := F.L ⊕ G.L
  start := .inl F.start
  code
    | .inl l => relab Sum.inl (.goto fun _ => .inr G.start) (F.code l)
    | .inr l => relab Sum.inr .halt (G.code l)

def liftL (F G : Frag K σ) (c : TM2.Cfg (BΓ K) F.L σ) : TM2.Cfg (BΓ K) (seq F G).L σ :=
  ⟨some (match c.l with | some l => .inl l | none => .inr G.start), c.var, c.stk⟩

def liftR (F G : Frag K σ) (c : TM2.Cfg (BΓ K) G.L σ) : TM2.Cfg (BΓ K) (seq F G).L σ :=
  ⟨c.l.map Sum.inr, c.var, c.stk⟩

theorem step_liftL (F G : Frag K σ) (c c' : TM2.Cfg (BΓ K) F.L σ)
    (h : TM2.step F.code c = some c') :
    TM2.step (seq F G).code (liftL F G c) = some (liftL F G c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact absurd h (by simp [TM2.step])
  | some l =>
      have h' : TM2.stepAux (F.code l) v S = c' := by simpa [TM2.step] using h
      subst h'
      show some (TM2.stepAux (relab Sum.inl _ (F.code l)) v S) = _
      rw [stepAux_relab]
      simp only [relabCfg, liftL]
      cases (TM2.stepAux (F.code l) v S).l <;> rfl

theorem iter_liftL (F G : Frag K σ) : ∀ (t : ℕ) (c c' : TM2.Cfg (BΓ K) F.L σ),
    (flip bind (TM2.step F.code))^[t] (some c) = some c' →
    (flip bind (TM2.step (seq F G).code))^[t] (some (liftL F G c)) = some (liftL F G c')
  | 0, c, c', h => by simp_all
  | t + 1, c, c', h => by
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hr : (flip bind (TM2.step F.code))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          rw [iter_liftL F G t c c'' hr]
          exact step_liftL F G c'' c' h

theorem step_liftR (F G : Frag K σ) (c : TM2.Cfg (BΓ K) G.L σ) :
    TM2.step (seq F G).code (liftR F G c) = (TM2.step G.code c).map (liftR F G) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
      show some (TM2.stepAux (relab Sum.inr _ (G.code l)) v S) =
        (some (TM2.stepAux (G.code l) v S)).map (liftR F G)
      rw [stepAux_relab]
      generalize TM2.stepAux (G.code l) v S = c'
      obtain ⟨l', v', S'⟩ := c'
      cases l' <;> rfl

theorem iter_liftR (F G : Frag K σ) : ∀ (t : ℕ) (c : TM2.Cfg (BΓ K) G.L σ),
    (flip bind (TM2.step (seq F G).code))^[t] (some (liftR F G c)) =
      ((flip bind (TM2.step G.code))^[t] (some c)).map (liftR F G)
  | 0, c => rfl
  | t + 1, c => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_liftR F G t c]
      cases (flip bind (TM2.step G.code))^[t] (some c) with
      | none => rfl
      | some c'' => exact step_liftR F G c''

theorem runs_seq {F G : Frag K σ} {v v₁ v₂ : σ} {S S₁ S₂ : ∀ k, List (BΓ K k)} {t₁ t₂ : ℕ}
    (h₁ : Runs F v S v₁ S₁ t₁) (h₂ : Runs G v₁ S₁ v₂ S₂ t₂) :
    Runs (seq F G) v S v₂ S₂ (t₂ + t₁) := by
  unfold Runs at *
  rw [Function.iterate_add_apply]
  have e1 := iter_liftL F G t₁ _ _ h₁
  have e1' : (flip bind (TM2.step (seq F G).code))^[t₁] (some ⟨some (seq F G).start, v, S⟩) =
      some (liftR F G ⟨some G.start, v₁, S₁⟩) := e1
  rw [e1', iter_liftR, h₂]
  rfl

abbrev loop (test : TM2.Stmt (BΓ K) Unit σ) (body : Frag K σ) : Frag K σ where
  L := Unit ⊕ body.L
  start := .inl ()
  code
    | .inl _ => relab (fun _ => .inr body.start) .halt test
    | .inr l => relab Sum.inr (.goto fun _ => .inl ()) (body.code l)

theorem loop_exit {test : TM2.Stmt (BΓ K) Unit σ} {body : Frag K σ} {v v' : σ}
    {S S' : ∀ k, List (BΓ K k)} (h : TM2.stepAux test v S = ⟨none, v', S'⟩) :
    Runs (loop test body) v S v' S' 1 := by
  show some (TM2.stepAux (relab _ _ test) v S) = _
  rw [stepAux_relab, h]; rfl

def liftB (test : TM2.Stmt (BΓ K) Unit σ) (body : Frag K σ) (c : TM2.Cfg (BΓ K) body.L σ) :
    TM2.Cfg (BΓ K) (loop test body).L σ :=
  ⟨some (match c.l with | some l => .inr l | none => .inl ()), c.var, c.stk⟩

theorem step_liftB (test : TM2.Stmt (BΓ K) Unit σ) (body : Frag K σ)
    (c c' : TM2.Cfg (BΓ K) body.L σ) (h : TM2.step body.code c = some c') :
    TM2.step (loop test body).code (liftB test body c) = some (liftB test body c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact absurd h (by simp [TM2.step])
  | some l =>
      have h' : TM2.stepAux (body.code l) v S = c' := by simpa [TM2.step] using h
      subst h'
      show some (TM2.stepAux (relab Sum.inr _ (body.code l)) v S) = _
      rw [stepAux_relab]
      simp only [relabCfg, liftB]
      cases (TM2.stepAux (body.code l) v S).l <;> rfl

theorem iter_liftB (test : TM2.Stmt (BΓ K) Unit σ) (body : Frag K σ) :
    ∀ (t : ℕ) (c c' : TM2.Cfg (BΓ K) body.L σ),
    (flip bind (TM2.step body.code))^[t] (some c) = some c' →
    (flip bind (TM2.step (loop test body).code))^[t] (some (liftB test body c)) =
      some (liftB test body c')
  | 0, c, c', h => by simp_all
  | t + 1, c, c', h => by
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hr : (flip bind (TM2.step body.code))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          rw [iter_liftB test body t c c'' hr]
          exact step_liftB test body c'' c' h

theorem loop_iter {test : TM2.Stmt (BΓ K) Unit σ} {body : Frag K σ} {v u v₁ v' : σ}
    {S U S₁ S' : ∀ k, List (BΓ K k)} {t t' : ℕ}
    (h : TM2.stepAux test v S = ⟨some (), u, U⟩) (hb : Runs body u U v₁ S₁ t)
    (hl : Runs (loop test body) v₁ S₁ v' S' t') :
    Runs (loop test body) v S v' S' (t' + t + 1) := by
  unfold Runs at *
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  have e0 : (flip bind (TM2.step (loop test body).code))^[1]
      (some ⟨some (loop test body).start, v, S⟩) =
        some (liftB test body ⟨some body.start, u, U⟩) := by
    show some (TM2.stepAux (relab _ _ test) v S) = _
    rw [stepAux_relab, h]; rfl
  rw [e0, iter_liftB test body t _ _ hb]
  exact hl

abbrev blk (s : TM2.Stmt (BΓ K) Unit σ) : Frag K σ where
  L := Unit
  start := ()
  code := fun _ => s

theorem runs_blk {s : TM2.Stmt (BΓ K) Unit σ} {v v' : σ} {S S' : ∀ k, List (BΓ K k)}
    (h : TM2.stepAux s v S = ⟨none, v', S'⟩) : Runs (blk s) v S v' S' 1 := by
  show some (TM2.stepAux s v S) = _
  rw [h]

def RunsLe (F : Frag K σ) (v : σ) (S : ∀ k, List (BΓ K k)) (v' : σ) (S' : ∀ k, List (BΓ K k))
    (B : ℕ) : Prop :=
  ∃ t ≤ B, Runs F v S v' S' t

theorem RunsLe.mono {F : Frag K σ} {v v' : σ} {S S' : ∀ k, List (BΓ K k)} {B B' : ℕ}
    (h : RunsLe F v S v' S' B) (hB : B ≤ B') : RunsLe F v S v' S' B' := by
  obtain ⟨t, ht, hr⟩ := h; exact ⟨t, le_trans ht hB, hr⟩

theorem RunsLe.seq {F G : Frag K σ} {v v₁ v₂ : σ} {S S₁ S₂ : ∀ k, List (BΓ K k)} {B₁ B₂ : ℕ}
    (h₁ : RunsLe F v S v₁ S₁ B₁) (h₂ : RunsLe G v₁ S₁ v₂ S₂ B₂) :
    RunsLe (seq F G) v S v₂ S₂ (B₁ + B₂) := by
  obtain ⟨t₁, ht₁, r₁⟩ := h₁
  obtain ⟨t₂, ht₂, r₂⟩ := h₂
  exact ⟨t₂ + t₁, by omega, runs_seq r₁ r₂⟩

theorem RunsLe.blk {s : TM2.Stmt (BΓ K) Unit σ} {v v' : σ} {S S' : ∀ k, List (BΓ K k)}
    (h : TM2.stepAux s v S = ⟨none, v', S'⟩) : RunsLe (Poly.blk s) v S v' S' 1 :=
  ⟨1, le_refl _, runs_blk h⟩

theorem RunsLe.exit {test : TM2.Stmt (BΓ K) Unit σ} {body : Frag K σ} {v v' : σ}
    {S S' : ∀ k, List (BΓ K k)} (h : TM2.stepAux test v S = ⟨none, v', S'⟩) :
    RunsLe (loop test body) v S v' S' 1 :=
  ⟨1, le_refl _, loop_exit h⟩

theorem RunsLe.iter {test : TM2.Stmt (BΓ K) Unit σ} {body : Frag K σ} {v u v₁ v' : σ}
    {S U S₁ S' : ∀ k, List (BΓ K k)} {B B' : ℕ}
    (h : TM2.stepAux test v S = ⟨some (), u, U⟩) (hb : RunsLe body u U v₁ S₁ B)
    (hl : RunsLe (loop test body) v₁ S₁ v' S' B') :
    RunsLe (loop test body) v S v' S' (B' + B + 1) := by
  obtain ⟨t, ht, rb⟩ := hb
  obtain ⟨t', ht', rl⟩ := hl
  exact ⟨t' + t + 1, by omega, loop_iter h rb rl⟩

abbrev toTM [Fintype K] [Fintype σ] (F : Frag K σ) (kin kout : K) (v₀ : σ) : FinTM2 where
  K := K
  k₀ := kin
  k₁ := kout
  Γ := BΓ K
  Λ := F.L
  main := F.start
  σ := σ
  initialState := v₀
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := F.code

theorem toTM_outputs [Fintype K] [Fintype σ] (F : Frag K σ) (kin kout : K) (v₀ : σ)
    (x y : List Bool) (B : ℕ)
    (h : RunsLe F v₀ (fun k => if k = kin then x else []) v₀
      (fun k => if k = kout then y else []) B) :
    ∃ t ≤ B, (flip bind (TM2.step F.code))^[t]
      (some (initList (toTM F kin kout v₀) x)) = some (haltList (toTM F kin kout v₀) y) := by aesop

end B0016.Poly
