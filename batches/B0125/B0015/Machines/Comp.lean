module

public import B0015.Statements.Main
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.Common

@[expose] public section

namespace B0015.Poly.Comp

open Turing Computability StateTransition

def initCfg (tm : FinTM2) (x : List (tm.Γ tm.k₀)) : TM2.Cfg tm.Γ tm.Λ tm.σ := initList tm x

def haltCfg (tm : FinTM2) (y : List (tm.Γ tm.k₁)) : TM2.Cfg tm.Γ tm.Λ tm.σ := haltList tm y

section Comp

variable (tm₁ tm₂ : FinTM2)

abbrev CK : Type := tm₁.K ⊕ tm₂.K ⊕ Unit

abbrev CΓ : CK tm₁ tm₂ → Type
  | .inl k => tm₁.Γ k
  | .inr (.inl k) => tm₂.Γ k
  | .inr (.inr _) => tm₂.Γ tm₂.k₀

abbrev CΛ : Type := tm₁.Λ ⊕ tm₂.Λ ⊕ Bool

abbrev Cσ : Type := tm₁.σ × tm₂.σ × Option (tm₂.Γ tm₂.k₀)

def stk (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (a : List (tm₂.Γ tm₂.k₀)) :
    ∀ k : CK tm₁ tm₂, List (CΓ tm₁ tm₂ k)
  | .inl k => P k
  | .inr (.inl k) => Q k
  | .inr (.inr _) => a

theorem upd_inl (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (a : List (tm₂.Γ tm₂.k₀))
    (k : tm₁.K) (x : List (tm₁.Γ k)) :
    Function.update (stk tm₁ tm₂ P Q a) (.inl k) x = stk tm₁ tm₂ (Function.update P k x) Q a := by
  aesop

theorem upd_inr (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (a : List (tm₂.Γ tm₂.k₀))
    (k : tm₂.K) (x : List (tm₂.Γ k)) :
    Function.update (stk tm₁ tm₂ P Q a) (.inr (.inl k)) x =
      stk tm₁ tm₂ P (Function.update Q k x) a := by aesop

theorem upd_aux (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (a : List (tm₂.Γ tm₂.k₀))
    (x : List (tm₂.Γ tm₂.k₀)) :
    Function.update (stk tm₁ tm₂ P Q a) (.inr (.inr ())) x = stk tm₁ tm₂ P Q x := by aesop

def tr₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (CΓ tm₁ tm₂) (CΛ tm₁ tm₂) (Cσ tm₁ tm₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (tr₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (tr₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr₁ q₁) (tr₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr false))

def tr₂ : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ → TM2.Stmt (CΓ tm₁ tm₂) (CΛ tm₁ tm₂) (Cσ tm₁ tm₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (tr₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (tr₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr₂ q₁) (tr₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

variable (conv : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀) (d₂ : tm₂.Γ tm₂.k₀)

def trans₁ : TM2.Stmt (CΓ tm₁ tm₂) (CΛ tm₁ tm₂) (Cσ tm₁ tm₂) :=
  .pop (.inl tm₁.k₁) (fun s o => (s.1, s.2.1, o.map conv))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inr ())) (fun s => s.2.2.getD d₂)
        (.load (fun s => (s.1, s.2.1, none)) (.goto fun _ => .inr (.inr false))))
      (.goto fun _ => .inr (.inr true)))

def trans₂ : TM2.Stmt (CΓ tm₁ tm₂) (CΛ tm₁ tm₂) (Cσ tm₁ tm₂) :=
  .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inl tm₂.k₀)) (fun s => s.2.2.getD d₂)
        (.load (fun s => (s.1, s.2.1, none)) (.goto fun _ => .inr (.inr true))))
      (.goto fun _ => .inr (.inl tm₂.main)))

def prog : CΛ tm₁ tm₂ → TM2.Stmt (CΓ tm₁ tm₂) (CΛ tm₁ tm₂) (Cσ tm₁ tm₂)
  | .inl l => tr₁ tm₁ tm₂ (tm₁.m l)
  | .inr (.inl l) => tr₂ tm₁ tm₂ (tm₂.m l)
  | .inr (.inr false) => trans₁ tm₁ tm₂ conv d₂
  | .inr (.inr true) => trans₂ tm₁ tm₂ d₂

abbrev compTM : FinTM2 where
  K := CK tm₁ tm₂
  kDecidableEq := inferInstance
  kFin := by haveI := tm₁.kFin; haveI := tm₂.kFin; exact inferInstance
  k₀ := .inl tm₁.k₀
  k₁ := .inr (.inl tm₂.k₁)
  Γ := CΓ tm₁ tm₂
  Λ := CΛ tm₁ tm₂
  main := .inl tm₁.main
  ΛFin := by haveI := tm₁.ΛFin; haveI := tm₂.ΛFin; exact inferInstance
  σ := Cσ tm₁ tm₂
  initialState := (tm₁.initialState, tm₂.initialState, none)
  σFin := by haveI := tm₁.σFin; haveI := tm₂.σFin; haveI := tm₂.Γk₀Fin; exact inferInstance
  Γk₀Fin := tm₁.Γk₀Fin
  m := prog tm₁ tm₂ conv d₂

def lift₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (Q : ∀ k, List (tm₂.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) (c : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) :
    TM2.Cfg (CΓ tm₁ tm₂) (CΛ tm₁ tm₂) (Cσ tm₁ tm₂) :=
  ⟨some (match c.l with | some l => .inl l | none => .inr (.inr false)), (c.var, w),
    stk tm₁ tm₂ c.stk Q a⟩

theorem stepAux_tr₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (Q : ∀ k, List (tm₂.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) : ∀ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v : tm₁.σ)
    (P : ∀ k, List (tm₁.Γ k)),
    TM2.stepAux (tr₁ tm₁ tm₂ q) (v, w) (stk tm₁ tm₂ P Q a) =
      lift₁ tm₁ tm₂ w Q a (TM2.stepAux q v P)
  | .push k f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      rw [show stk tm₁ tm₂ P Q a (.inl k) = P k from rfl, upd_inl]
      exact stepAux_tr₁ w Q a q v _
  | .peek k f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      exact stepAux_tr₁ w Q a q _ P
  | .pop k f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      rw [show stk tm₁ tm₂ P Q a (.inl k) = P k from rfl, upd_inl]
      exact stepAux_tr₁ w Q a q _ _
  | .load f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      exact stepAux_tr₁ w Q a q _ P
  | .branch f q₁ q₂, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      cases f v
      · exact stepAux_tr₁ w Q a q₂ v P
      · exact stepAux_tr₁ w Q a q₁ v P
  | .goto f, v, P => rfl
  | .halt, v, P => rfl

def lift₂ (u : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (P : ∀ k, List (tm₁.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) :
    TM2.Cfg (CΓ tm₁ tm₂) (CΛ tm₁ tm₂) (Cσ tm₁ tm₂) :=
  ⟨c.l.map (fun l => .inr (.inl l)), (u, c.var, b), stk tm₁ tm₂ P c.stk a⟩

theorem stepAux_tr₂ (u : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (P : ∀ k, List (tm₁.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) : ∀ (q : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v : tm₂.σ)
    (Q : ∀ k, List (tm₂.Γ k)),
    TM2.stepAux (tr₂ tm₁ tm₂ q) (u, v, b) (stk tm₁ tm₂ P Q a) =
      lift₂ tm₁ tm₂ u b P a (TM2.stepAux q v Q)
  | .push k f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      rw [show stk tm₁ tm₂ P Q a (.inr (.inl k)) = Q k from rfl, upd_inr]
      exact stepAux_tr₂ u b P a q v _
  | .peek k f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      exact stepAux_tr₂ u b P a q _ Q
  | .pop k f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      rw [show stk tm₁ tm₂ P Q a (.inr (.inl k)) = Q k from rfl, upd_inr]
      exact stepAux_tr₂ u b P a q _ _
  | .load f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      exact stepAux_tr₂ u b P a q _ Q
  | .branch f q₁ q₂, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      cases f v
      · exact stepAux_tr₂ u b P a q₂ v Q
      · exact stepAux_tr₂ u b P a q₁ v Q
  | .goto f, v, Q => rfl
  | .halt, v, Q => rfl

end Comp

section Run

variable (tm₁ tm₂ : FinTM2) (conv : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀) (d₂ : tm₂.Γ tm₂.k₀)

theorem step_lift₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (Q : ∀ k, List (tm₂.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ)
    (h : TM2.step tm₁.m c = some c') :
    TM2.step (prog tm₁ tm₂ conv d₂) (lift₁ tm₁ tm₂ w Q a c) = some (lift₁ tm₁ tm₂ w Q a c') := by
  obtain ⟨l, v, P⟩ := c
  cases l with
  | none => exact absurd h (by simp [TM2.step])
  | some l =>
      have h' : TM2.stepAux (tm₁.m l) v P = c' := by simpa [TM2.step] using h
      subst h'
      show some (TM2.stepAux (tr₁ tm₁ tm₂ (tm₁.m l)) (v, w) (stk tm₁ tm₂ P Q a)) = _
      rw [stepAux_tr₁]

theorem iter_lift₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (Q : ∀ k, List (tm₂.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) : ∀ (t : ℕ) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ),
    (flip bind (TM2.step tm₁.m))^[t] (some c) = some c' →
    (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[t] (some (lift₁ tm₁ tm₂ w Q a c)) =
      some (lift₁ tm₁ tm₂ w Q a c')
  | 0, c, c', h => by simp_all
  | t + 1, c, c', h => by
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hr : (flip bind (TM2.step tm₁.m))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          rw [iter_lift₁ w Q a t c c'' hr]
          exact step_lift₁ tm₁ tm₂ conv d₂ w Q a c'' c' h

theorem step_lift₂ (u : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (P : ∀ k, List (tm₁.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) :
    TM2.step (prog tm₁ tm₂ conv d₂) (lift₂ tm₁ tm₂ u b P a c) =
      (TM2.step tm₂.m c).map (lift₂ tm₁ tm₂ u b P a) := by
  obtain ⟨l, v, Q⟩ := c
  cases l with
  | none => rfl
  | some l =>
      show some (TM2.stepAux (tr₂ tm₁ tm₂ (tm₂.m l)) (u, v, b) (stk tm₁ tm₂ P Q a)) = _
      rw [stepAux_tr₂]; rfl

theorem iter_lift₂ (u : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (P : ∀ k, List (tm₁.Γ k))
    (a : List (tm₂.Γ tm₂.k₀)) : ∀ (t : ℕ) (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ),
    (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[t] (some (lift₂ tm₁ tm₂ u b P a c)) =
      ((flip bind (TM2.step tm₂.m))^[t] (some c)).map (lift₂ tm₁ tm₂ u b P a)
  | 0, c => rfl
  | t + 1, c => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_lift₂ u b P a t c]
      cases hr : (flip bind (TM2.step tm₂.m))^[t] (some c) with
      | none => rfl
      | some c'' => exact step_lift₂ tm₁ tm₂ conv d₂ u b P a c''

theorem trans₁_loop (u : tm₁.σ) (v : tm₂.σ) (Q : ∀ k, List (tm₂.Γ k)) :
    ∀ (y : List (tm₁.Γ tm₁.k₁)) (P : ∀ k, List (tm₁.Γ k)) (A : List (tm₂.Γ tm₂.k₀)),
    P tm₁.k₁ = y →
    (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[y.length + 1]
        (some ⟨some (.inr (.inr false)), (u, v, none), stk tm₁ tm₂ P Q A⟩) =
      some ⟨some (.inr (.inr true)), (u, v, none),
        stk tm₁ tm₂ (Function.update P tm₁.k₁ []) Q ((y.map conv).reverse ++ A)⟩
  | [], P, A, hP => by
      show some (TM2.stepAux (trans₁ tm₁ tm₂ conv d₂) (u, v, none) (stk tm₁ tm₂ P Q A)) = _
      dsimp only [trans₁, TM2.stepAux]
      rw [show stk tm₁ tm₂ P Q A (.inl tm₁.k₁) = P tm₁.k₁ from rfl, hP]
      aesop
  | x :: ys, P, A, hP => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : flip bind (TM2.step (prog tm₁ tm₂ conv d₂))
          (some ⟨some (.inr (.inr false)), (u, v, none), stk tm₁ tm₂ P Q A⟩) =
          some ⟨some (.inr (.inr false)), (u, v, none),
            stk tm₁ tm₂ (Function.update P tm₁.k₁ ys) Q (conv x :: A)⟩ := by
        show some (TM2.stepAux (trans₁ tm₁ tm₂ conv d₂) (u, v, none) (stk tm₁ tm₂ P Q A)) = _
        dsimp only [trans₁, TM2.stepAux]
        rw [show stk tm₁ tm₂ P Q A (.inl tm₁.k₁) = P tm₁.k₁ from rfl, hP]
        aesop
      rw [h1, trans₁_loop u v Q ys _ _ (by simp)]
      simp [Function.update_idem]

theorem trans₂_loop (u : tm₁.σ) (v : tm₂.σ) (P : ∀ k, List (tm₁.Γ k)) :
    ∀ (B : List (tm₂.Γ tm₂.k₀)) (Q : ∀ k, List (tm₂.Γ k)),
    (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[B.length + 1]
        (some ⟨some (.inr (.inr true)), (u, v, none), stk tm₁ tm₂ P Q B⟩) =
      some ⟨some (.inr (.inl tm₂.main)), (u, v, none),
        stk tm₁ tm₂ P (Function.update Q tm₂.k₀ (B.reverse ++ Q tm₂.k₀)) []⟩
  | [], Q => by
      show some (TM2.stepAux (trans₂ tm₁ tm₂ d₂) (u, v, none) (stk tm₁ tm₂ P Q [])) = _
      dsimp only [trans₂, TM2.stepAux]
      rw [show stk tm₁ tm₂ P Q [] (.inr (.inr ())) = [] from rfl]
      aesop
  | x :: xs, Q => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : flip bind (TM2.step (prog tm₁ tm₂ conv d₂))
          (some ⟨some (.inr (.inr true)), (u, v, none), stk tm₁ tm₂ P Q (x :: xs)⟩) =
          some ⟨some (.inr (.inr true)), (u, v, none),
            stk tm₁ tm₂ P (Function.update Q tm₂.k₀ (x :: Q tm₂.k₀)) xs⟩ := by
        show some (TM2.stepAux (trans₂ tm₁ tm₂ d₂) (u, v, none)
          (stk tm₁ tm₂ P Q (x :: xs))) = _
        dsimp only [trans₂, TM2.stepAux]
        rw [show stk tm₁ tm₂ P Q (x :: xs) (.inr (.inr ())) = x :: xs from rfl]
        aesop
      rw [h1, trans₂_loop u v P xs _]
      simp [Function.update_idem]

theorem init_comp (x : List (tm₁.Γ tm₁.k₀)) :
    initCfg (compTM tm₁ tm₂ conv d₂) x =
      lift₁ tm₁ tm₂ (tm₂.initialState, none) (fun _ => []) [] (initCfg tm₁ x) := by
  simp only [initCfg, initList, lift₁]
  congr 1
  funext k
  aesop

theorem halt₁_stk (y : List (tm₁.Γ tm₁.k₁)) :
    Function.update (haltCfg tm₁ y).stk tm₁.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm₁.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [haltCfg, haltList, h]

theorem halt₁_out (y : List (tm₁.Γ tm₁.k₁)) : (haltCfg tm₁ y).stk tm₁.k₁ = y := by
  simp [haltCfg, haltList]

theorem init₂_stk (x : List (tm₂.Γ tm₂.k₀)) :
    Function.update (fun _ => ([] : List _)) tm₂.k₀ x = (initCfg tm₂ x).stk := by
  funext k
  by_cases h : k = tm₂.k₀
  · subst h; simp [initCfg, initList]
  · rw [Function.update_of_ne h]; simp [initCfg, initList, h]

theorem halt_comp (y : List (tm₂.Γ tm₂.k₁)) :
    lift₂ tm₁ tm₂ tm₁.initialState none (fun _ => []) [] (haltCfg tm₂ y) =
      haltCfg (compTM tm₁ tm₂ conv d₂) y := by
  simp only [haltCfg, haltList, lift₂]
  congr 1
  funext k
  aesop

end Run

def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} :
    ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q
  | .push k' f q, v, S, k => by
      have ih := stepAux_len q v (Function.update S k' (f v :: S k')) k
      have hu : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by grind
      simp only [TM2.stepAux, pushes]; omega
  | .peek k' f q, v, S, k => by
      simp only [TM2.stepAux, pushes]; exact stepAux_len q _ S k
  | .pop k' f q, v, S, k => by
      have ih := stepAux_len q (f v (S k').head?) (Function.update S k' (S k').tail) k
      have hu : (Function.update S k' (S k').tail k).length ≤ (S k).length := by grind
      simp only [TM2.stepAux, pushes]; omega
  | .load f q, v, S, k => by
      simp only [TM2.stepAux, pushes]; exact stepAux_len q _ S k
  | .branch f q₁ q₂, v, S, k => by
      simp only [TM2.stepAux, pushes]
      cases f v
      · have h := stepAux_len q₂ v S k
        exact le_trans h (Nat.add_le_add_left (le_max_right _ _) _)
      · have h := stepAux_len q₁ v S k
        exact le_trans h (Nat.add_le_add_left (le_max_left _ _) _)
  | .goto f, v, S, k => by simp [TM2.stepAux]
  | .halt, v, S, k => by simp [TM2.stepAux]

def maxPush (tm : FinTM2) : ℕ :=
  @Finset.sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pushes (tm.m l))

theorem step_len (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ) (h : TM2.step tm.m c = some c')
    (k : tm.K) : (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact absurd h (by simp [TM2.step])
  | some l =>
      have h' : TM2.stepAux (tm.m l) v S = c' := by simpa [TM2.step] using h
      subst h'
      have hp : pushes (tm.m l) ≤ maxPush tm :=
        @Finset.le_sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pushes (tm.m l)) l
          (@Finset.mem_univ tm.Λ tm.ΛFin l)
      exact le_trans (stepAux_len _ v S k) (Nat.add_le_add_left hp _)

theorem iter_len (tm : FinTM2) : ∀ (t : ℕ) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ),
    (flip bind (TM2.step tm.m))^[t] (some c) = some c' →
    ∀ k, (c'.stk k).length ≤ (c.stk k).length + maxPush tm * t
  | 0, c, c', h, k => by simp_all
  | t + 1, c, c', h, k => by
      rw [Function.iterate_succ_apply'] at h
      cases hr : (flip bind (TM2.step tm.m))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          have h1 := iter_len tm t c c'' hr k
          have h2 := step_len tm c'' c' h k
          rw [Nat.mul_succ]; omega

theorem eval_mono_nat (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_left h i)

theorem init_len (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initCfg tm x).stk k).length ≤ x.length := by
  by_cases h : k = tm.k₀
  · subst h; simp [initCfg, initList]
  · simp [initCfg, initList, h]

section Poly

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ}

def convOf (M₁ : TM2ComputableInPolyTime ea eb f) (M₂ : TM2ComputableInPolyTime eb ec g) :
    M₁.tm.Γ M₁.tm.k₁ → M₂.tm.Γ M₂.tm.k₀ :=
  fun x => M₂.inputAlphabet.symm (M₁.outputAlphabet x)

noncomputable def compTime (M₁ : TM2ComputableInPolyTime ea eb f)
    (M₂ : TM2ComputableInPolyTime eb ec g) :
    Polynomial ℕ :=
  M₁.time + 2 * (Polynomial.X + Polynomial.C (maxPush M₁.tm) * M₁.time) + 2 +
    M₂.time.comp (Polynomial.X + Polynomial.C (maxPush M₁.tm) * M₁.time)

theorem comp_run (tm₁ tm₂ : FinTM2) (conv : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀)
    (d₂ : tm₂.Γ tm₂.k₀) (x₁ : List (tm₁.Γ tm₁.k₀)) (y₁ : List (tm₁.Γ tm₁.k₁))
    (x₂ : List (tm₂.Γ tm₂.k₀)) (y₂ : List (tm₂.Γ tm₂.k₁)) (hx₂ : y₁.map conv = x₂)
    (t₁ t₂ : ℕ)
    (e₁ : (flip bind (TM2.step tm₁.m))^[t₁] (some (initCfg tm₁ x₁)) = some (haltCfg tm₁ y₁))
    (e₂ : (flip bind (TM2.step tm₂.m))^[t₂] (some (initCfg tm₂ x₂)) = some (haltCfg tm₂ y₂)) :
    (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[t₂ + ((y₁.length + 1) + ((y₁.length + 1) + t₁))]
        (some (initCfg (compTM tm₁ tm₂ conv d₂) x₁)) =
      some (haltCfg (compTM tm₁ tm₂ conv d₂) y₂) := by
  have r1 : (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[t₁]
      (some (initCfg (compTM tm₁ tm₂ conv d₂) x₁)) =
      some ⟨some (.inr (.inr false)), (tm₁.initialState, tm₂.initialState, none),
        stk tm₁ tm₂ (haltCfg tm₁ y₁).stk (fun _ => []) []⟩ := by
    rw [init_comp]
    exact iter_lift₁ tm₁ tm₂ conv d₂ _ _ _ t₁ _ _ e₁
  have r2 : (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[y₁.length + 1]
      (some ⟨some (.inr (.inr false)), (tm₁.initialState, tm₂.initialState, none),
        stk tm₁ tm₂ (haltCfg tm₁ y₁).stk (fun _ => []) []⟩) =
      some ⟨some (.inr (.inr true)), (tm₁.initialState, tm₂.initialState, none),
        stk tm₁ tm₂ (fun _ => []) (fun _ => []) (y₁.map conv).reverse⟩ := by
    rw [trans₁_loop tm₁ tm₂ conv d₂ _ _ _ y₁ _ _ (halt₁_out tm₁ y₁), halt₁_stk, List.append_nil]
  have r3 : (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[y₁.length + 1]
      (some ⟨some (.inr (.inr true)), (tm₁.initialState, tm₂.initialState, none),
        stk tm₁ tm₂ (fun _ => []) (fun _ => []) (y₁.map conv).reverse⟩) =
      some (lift₂ tm₁ tm₂ tm₁.initialState none (fun _ => []) [] (initCfg tm₂ x₂)) := by
    have h := trans₂_loop tm₁ tm₂ conv d₂ tm₁.initialState tm₂.initialState (fun _ => [])
      (y₁.map conv).reverse (fun _ => [])
    simp only [List.length_reverse, List.length_map, List.reverse_reverse,
      List.append_nil] at h
    rw [h, hx₂, init₂_stk]
    rfl
  have r4 : (flip bind (TM2.step (prog tm₁ tm₂ conv d₂)))^[t₂]
      (some (lift₂ tm₁ tm₂ tm₁.initialState none (fun _ => []) [] (initCfg tm₂ x₂))) =
      some (haltCfg (compTM tm₁ tm₂ conv d₂) y₂) := by
    rw [iter_lift₂, e₂]
    exact congrArg some (halt_comp tm₁ tm₂ conv d₂ y₂)
  rw [Function.iterate_add_apply _ t₂, Function.iterate_add_apply _ (y₁.length + 1),
    Function.iterate_add_apply _ (y₁.length + 1), r1, r2, r3, r4]

def compOut (M₁ : TM2ComputableInPolyTime ea eb f) (M₂ : TM2ComputableInPolyTime eb ec g)
    (d : βΓ) (a : α) :
    TM2OutputsInTime (compTM M₁.tm M₂.tm (convOf M₁ M₂) (M₂.inputAlphabet.symm d))
      (List.map M₁.inputAlphabet.invFun (ea a))
      (some (List.map M₂.outputAlphabet.invFun (ec (g (f a)))))
      ((compTime M₁ M₂).eval (ea a).length) :=
  let h₁ := M₁.outputsFun a
  let h₂ := M₂.outputsFun (f a)
  { steps := h₂.steps + (((eb (f a)).length + 1) + (((eb (f a)).length + 1) + h₁.steps))
    evals_in_steps := by
      have e := comp_run M₁.tm M₂.tm (convOf M₁ M₂) (M₂.inputAlphabet.symm d)
        (List.map M₁.inputAlphabet.invFun (ea a)) (List.map M₁.outputAlphabet.invFun (eb (f a)))
        (List.map M₂.inputAlphabet.invFun (eb (f a)))
        (List.map M₂.outputAlphabet.invFun (ec (g (f a))))
        (by simp [convOf, List.map_map, Function.comp_def]) h₁.steps h₂.steps
        h₁.evals_in_steps h₂.evals_in_steps
      aesop
    steps_le_m := by
      have s1 : h₁.steps ≤ M₁.time.eval (ea a).length := h₁.steps_le_m
      have s2 : h₂.steps ≤ M₂.time.eval (eb (f a)).length := h₂.steps_le_m
      have hlen := iter_len M₁.tm h₁.steps (initCfg M₁.tm (List.map M₁.inputAlphabet.invFun (ea a)))
        (haltCfg M₁.tm (List.map M₁.outputAlphabet.invFun (eb (f a)))) h₁.evals_in_steps M₁.tm.k₁
      rw [halt₁_out, List.length_map] at hlen
      have hin := init_len M₁.tm (List.map M₁.inputAlphabet.invFun (ea a)) M₁.tm.k₁
      rw [List.length_map] at hin
      have hc : maxPush M₁.tm * h₁.steps ≤ maxPush M₁.tm * M₁.time.eval (ea a).length :=
        Nat.mul_le_mul (le_refl _) s1
      have hL : (eb (f a)).length ≤
          (ea a).length + maxPush M₁.tm * M₁.time.eval (ea a).length := by omega
      have hm := eval_mono_nat M₂.time hL
      have hev : (compTime M₁ M₂).eval (ea a).length =
          M₁.time.eval (ea a).length +
            2 * ((ea a).length + maxPush M₁.tm * M₁.time.eval (ea a).length) + 2 +
            M₂.time.eval ((ea a).length + maxPush M₁.tm * M₁.time.eval (ea a).length) := by
        simp [compTime]
      omega }

noncomputable def compPoly (M₁ : TM2ComputableInPolyTime ea eb f)
    (M₂ : TM2ComputableInPolyTime eb ec g)
    (d : βΓ) : TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := compTM M₁.tm M₂.tm (convOf M₁ M₂) (M₂.inputAlphabet.symm d)
  inputAlphabet := M₁.inputAlphabet
  outputAlphabet := M₂.outputAlphabet
  time := compTime M₁ M₂
  outputsFun := compOut M₁ M₂ d

end Poly

end B0015.Poly.Comp

namespace B0015.Poly

open Turing Computability B0015.Statements B0015.Poly.Comp

theorem polyTimeFun_length_le {f : Word → Word} (hf : PolyTimeFun f) :
    ∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval x.length := by
  obtain ⟨M⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (maxPush M.tm) * M.time, fun x => ?_⟩
  have h := M.outputsFun x
  have s : h.steps ≤ M.time.eval x.length := h.steps_le_m
  have hlen := iter_len M.tm h.steps
    (initCfg M.tm (List.map M.inputAlphabet.invFun ((encodingList Bool).encode x)))
    (haltCfg M.tm (List.map M.outputAlphabet.invFun ((encodingList Bool).encode (f x))))
    h.evals_in_steps M.tm.k₁
  rw [halt₁_out, List.length_map] at hlen
  have hin := init_len M.tm (List.map M.inputAlphabet.invFun ((encodingList Bool).encode x))
    M.tm.k₁
  rw [List.length_map] at hin
  change (f x).length ≤ _ at hlen
  change _ ≤ x.length at hin
  have hc : maxPush M.tm * h.steps ≤ maxPush M.tm * M.time.eval x.length :=
    Nat.mul_le_mul (le_refl _) s
  have hev : (Polynomial.X + Polynomial.C (maxPush M.tm) * M.time).eval x.length =
      x.length + maxPush M.tm * M.time.eval x.length := by simp
  omega

end B0015.Poly

namespace B0015.Poly

open Turing Computability B0015.Statements

theorem polyTimeFun_comp {f g : Word → Word} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (g ∘ f) := by
  obtain ⟨M₁⟩ := hf
  obtain ⟨M₂⟩ := hg
  exact ⟨Comp.compPoly M₁ M₂ false⟩

theorem polyTimeFun_id : PolyTimeFun id :=
  ⟨idComputableInPolyTime (encodingList Bool).encode⟩

end B0015.Poly
