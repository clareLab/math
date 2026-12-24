module

public import B0015.Machines.Comp

@[expose] public section

namespace B0015.Poly.Cat

open Turing Computability StateTransition

section Mach

variable (tm₁ tm₂ : FinTM2)

abbrev AK : Type := tm₁.K ⊕ tm₂.K ⊕ Bool

abbrev AΓ : AK tm₁ tm₂ → Type
  | .inl k => tm₁.Γ k
  | .inr (.inl k) => tm₂.Γ k
  | .inr (.inr _) => Bool

abbrev AΛ : Type := tm₁.Λ ⊕ tm₂.Λ ⊕ (Bool × Bool)

abbrev Aσ : Type := tm₁.σ × tm₂.σ × Option Bool

def cstk (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (A C : List Bool) :
    ∀ k : AK tm₁ tm₂, List (AΓ tm₁ tm₂ k)
  | .inl k => P k
  | .inr (.inl k) => Q k
  | .inr (.inr false) => A
  | .inr (.inr true) => C

theorem upd_inl (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (A C : List Bool)
    (k : tm₁.K) (x : List (tm₁.Γ k)) :
    Function.update (cstk tm₁ tm₂ P Q A C) (.inl k) x =
      cstk tm₁ tm₂ (Function.update P k x) Q A C := by
  funext j
  rcases j with j | j | j
  · by_cases h : j = k
    · subst h; simp [cstk]
    · rw [Function.update_of_ne (by simpa using h)]; simp [cstk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl

theorem upd_inr (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (A C : List Bool)
    (k : tm₂.K) (x : List (tm₂.Γ k)) :
    Function.update (cstk tm₁ tm₂ P Q A C) (.inr (.inl k)) x =
      cstk tm₁ tm₂ P (Function.update Q k x) A C := by
  funext j
  rcases j with j | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h; simp [cstk]
    · rw [Function.update_of_ne (by simpa using h)]; simp [cstk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl

theorem upd_A (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (A C x : List Bool) :
    Function.update (cstk tm₁ tm₂ P Q A C) (.inr (.inr false)) x = cstk tm₁ tm₂ P Q x C := by
  funext j
  rcases j with j | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases j
    · simp [cstk]
    · rw [Function.update_of_ne (by simp)]; rfl

theorem upd_C (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (A C x : List Bool) :
    Function.update (cstk tm₁ tm₂ P Q A C) (.inr (.inr true)) x = cstk tm₁ tm₂ P Q A x := by
  funext j
  rcases j with j | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases j
    · rw [Function.update_of_ne (by simp)]; rfl
    · simp [cstk]

def tr₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (tr₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (tr₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr₁ q₁) (tr₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr (true, false)))

def tr₂ : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ → TM2.Stmt (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (tr₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (tr₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr₂ q₁) (tr₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .goto (fun _ => .inr (.inr (true, true)))

variable (a₁ : tm₁.Γ tm₁.k₀ → Bool) (b₁ : Bool → tm₁.Γ tm₁.k₀) (b₂ : Bool → tm₂.Γ tm₂.k₀)
  (o₁ : tm₁.Γ tm₁.k₁ → Bool) (c₂ : Bool → tm₂.Γ tm₂.k₁)

def ph0 : TM2.Stmt (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂) :=
  .pop (.inl tm₁.k₀) (fun s o => (s.1, s.2.1, o.map a₁))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inr false)) (fun s => s.2.2.getD false)
        (.goto fun _ => .inr (.inr (false, false))))
      (.goto fun _ => .inr (.inr (false, true))))

def ph1 : TM2.Stmt (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂) :=
  .pop (.inr (.inr false)) (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inl tm₁.k₀) (fun s => b₁ (s.2.2.getD false))
        (.push (.inr (.inl tm₂.k₀)) (fun s => b₂ (s.2.2.getD false))
          (.goto fun _ => .inr (.inr (false, true)))))
      (.goto fun _ => .inl tm₁.main))

def ph2 : TM2.Stmt (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂) :=
  .pop (.inl tm₁.k₁) (fun s o => (s.1, s.2.1, o.map o₁))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inr true)) (fun s => s.2.2.getD false)
        (.goto fun _ => .inr (.inr (true, false))))
      (.goto fun _ => .inr (.inl tm₂.main)))

def ph3 : TM2.Stmt (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂) :=
  .pop (.inr (.inr true)) (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inl tm₂.k₁)) (fun s => c₂ (s.2.2.getD false))
        (.goto fun _ => .inr (.inr (true, true))))
      .halt)

def prog : AΛ tm₁ tm₂ → TM2.Stmt (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂)
  | .inl l => tr₁ tm₁ tm₂ (tm₁.m l)
  | .inr (.inl l) => tr₂ tm₁ tm₂ (tm₂.m l)
  | .inr (.inr (false, false)) => ph0 tm₁ tm₂ a₁
  | .inr (.inr (false, true)) => ph1 tm₁ tm₂ b₁ b₂
  | .inr (.inr (true, false)) => ph2 tm₁ tm₂ o₁
  | .inr (.inr (true, true)) => ph3 tm₁ tm₂ c₂

abbrev catTM : FinTM2 where
  K := AK tm₁ tm₂
  kDecidableEq := inferInstance
  kFin := by haveI := tm₁.kFin; haveI := tm₂.kFin; exact inferInstance
  k₀ := .inl tm₁.k₀
  k₁ := .inr (.inl tm₂.k₁)
  Γ := AΓ tm₁ tm₂
  Λ := AΛ tm₁ tm₂
  main := .inr (.inr (false, false))
  ΛFin := by haveI := tm₁.ΛFin; haveI := tm₂.ΛFin; exact inferInstance
  σ := Aσ tm₁ tm₂
  initialState := (tm₁.initialState, tm₂.initialState, none)
  σFin := by haveI := tm₁.σFin; haveI := tm₂.σFin; exact inferInstance
  Γk₀Fin := tm₁.Γk₀Fin
  m := prog tm₁ tm₂ a₁ b₁ b₂ o₁ c₂

end Mach

section Lift

variable (tm₁ tm₂ : FinTM2)

def lift₁ (w : tm₂.σ × Option Bool) (Q : ∀ k, List (tm₂.Γ k)) (A C : List Bool)
    (c : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) : TM2.Cfg (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂) :=
  ⟨some (match c.l with | some l => .inl l | none => .inr (.inr (true, false))), (c.var, w),
    cstk tm₁ tm₂ c.stk Q A C⟩

theorem stepAux_tr₁ (w : tm₂.σ × Option Bool) (Q : ∀ k, List (tm₂.Γ k)) (A C : List Bool) :
    ∀ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v : tm₁.σ) (P : ∀ k, List (tm₁.Γ k)),
    TM2.stepAux (tr₁ tm₁ tm₂ q) (v, w) (cstk tm₁ tm₂ P Q A C) =
      lift₁ tm₁ tm₂ w Q A C (TM2.stepAux q v P)
  | .push k f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q A C (.inl k) = P k from rfl, upd_inl]
      exact stepAux_tr₁ w Q A C q v _
  | .peek k f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      exact stepAux_tr₁ w Q A C q _ P
  | .pop k f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q A C (.inl k) = P k from rfl, upd_inl]
      exact stepAux_tr₁ w Q A C q _ _
  | .load f q, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      exact stepAux_tr₁ w Q A C q _ P
  | .branch f q₁ q₂, v, P => by
      dsimp only [tr₁, TM2.stepAux]
      cases f v
      · exact stepAux_tr₁ w Q A C q₂ v P
      · exact stepAux_tr₁ w Q A C q₁ v P
  | .goto f, v, P => rfl
  | .halt, v, P => rfl

def lift₂ (u : tm₁.σ) (b : Option Bool) (P : ∀ k, List (tm₁.Γ k)) (A C : List Bool)
    (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) : TM2.Cfg (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂) :=
  ⟨some (match c.l with | some l => .inr (.inl l) | none => .inr (.inr (true, true))),
    (u, c.var, b), cstk tm₁ tm₂ P c.stk A C⟩

theorem stepAux_tr₂ (u : tm₁.σ) (b : Option Bool) (P : ∀ k, List (tm₁.Γ k)) (A C : List Bool) :
    ∀ (q : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v : tm₂.σ) (Q : ∀ k, List (tm₂.Γ k)),
    TM2.stepAux (tr₂ tm₁ tm₂ q) (u, v, b) (cstk tm₁ tm₂ P Q A C) =
      lift₂ tm₁ tm₂ u b P A C (TM2.stepAux q v Q)
  | .push k f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q A C (.inr (.inl k)) = Q k from rfl, upd_inr]
      exact stepAux_tr₂ u b P A C q v _
  | .peek k f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      exact stepAux_tr₂ u b P A C q _ Q
  | .pop k f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q A C (.inr (.inl k)) = Q k from rfl, upd_inr]
      exact stepAux_tr₂ u b P A C q _ _
  | .load f q, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      exact stepAux_tr₂ u b P A C q _ Q
  | .branch f q₁ q₂, v, Q => by
      dsimp only [tr₂, TM2.stepAux]
      cases f v
      · exact stepAux_tr₂ u b P A C q₂ v Q
      · exact stepAux_tr₂ u b P A C q₁ v Q
  | .goto f, v, Q => rfl
  | .halt, v, Q => rfl

variable (a₁ : tm₁.Γ tm₁.k₀ → Bool) (b₁ : Bool → tm₁.Γ tm₁.k₀) (b₂ : Bool → tm₂.Γ tm₂.k₀)
  (o₁ : tm₁.Γ tm₁.k₁ → Bool) (c₂ : Bool → tm₂.Γ tm₂.k₁)

theorem iter_lift₁ (w : tm₂.σ × Option Bool) (Q : ∀ k, List (tm₂.Γ k)) (A C : List Bool) :
    ∀ (t : ℕ) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ),
    (flip bind (TM2.step tm₁.m))^[t] (some c) = some c' →
    (flip bind (TM2.step (prog tm₁ tm₂ a₁ b₁ b₂ o₁ c₂)))^[t] (some (lift₁ tm₁ tm₂ w Q A C c)) =
      some (lift₁ tm₁ tm₂ w Q A C c')
  | 0, c, c', h => by simp_all
  | t + 1, c, c', h => by
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hr : (flip bind (TM2.step tm₁.m))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          rw [iter_lift₁ w Q A C t c c'' hr]
          obtain ⟨l, v, P⟩ := c''
          cases l with
          | none => exact absurd h (by simp [flip, TM2.step])
          | some l =>
              have h' : TM2.stepAux (tm₁.m l) v P = c' := by simpa [flip, TM2.step] using h
              subst h'
              show some (TM2.stepAux (tr₁ tm₁ tm₂ (tm₁.m l)) (v, w) (cstk tm₁ tm₂ P Q A C)) = _
              rw [stepAux_tr₁]

theorem iter_lift₂ (u : tm₁.σ) (b : Option Bool) (P : ∀ k, List (tm₁.Γ k)) (A C : List Bool) :
    ∀ (t : ℕ) (c c' : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ),
    (flip bind (TM2.step tm₂.m))^[t] (some c) = some c' →
    (flip bind (TM2.step (prog tm₁ tm₂ a₁ b₁ b₂ o₁ c₂)))^[t] (some (lift₂ tm₁ tm₂ u b P A C c)) =
      some (lift₂ tm₁ tm₂ u b P A C c')
  | 0, c, c', h => by simp_all
  | t + 1, c, c', h => by
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hr : (flip bind (TM2.step tm₂.m))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          rw [iter_lift₂ u b P A C t c c'' hr]
          obtain ⟨l, v, Q⟩ := c''
          cases l with
          | none => exact absurd h (by simp [flip, TM2.step])
          | some l =>
              have h' : TM2.stepAux (tm₂.m l) v Q = c' := by simpa [flip, TM2.step] using h
              subst h'
              show some (TM2.stepAux (tr₂ tm₁ tm₂ (tm₂.m l)) (u, v, b) (cstk tm₁ tm₂ P Q A C)) = _
              rw [stepAux_tr₂]

end Lift

section Loops

variable (tm₁ tm₂ : FinTM2)
  (a₁ : tm₁.Γ tm₁.k₀ → Bool) (b₁ : Bool → tm₁.Γ tm₁.k₀) (b₂ : Bool → tm₂.Γ tm₂.k₀)
  (o₁ : tm₁.Γ tm₁.k₁ → Bool) (c₂ : Bool → tm₂.Γ tm₂.k₁)

local notation "STEP" => flip bind (TM2.step (prog tm₁ tm₂ a₁ b₁ b₂ o₁ c₂))

theorem ph0_loop (u : tm₁.σ) (v : tm₂.σ) (Q : ∀ k, List (tm₂.Γ k)) (C : List Bool) :
    ∀ (x : List (tm₁.Γ tm₁.k₀)) (P : ∀ k, List (tm₁.Γ k)) (A : List Bool) (o : Option Bool),
    P tm₁.k₀ = x →
    STEP^[x.length + 1]
        (some ⟨some (.inr (.inr (false, false))), (u, v, o), cstk tm₁ tm₂ P Q A C⟩) =
      some ⟨some (.inr (.inr (false, true))), (u, v, none),
        cstk tm₁ tm₂ (Function.update P tm₁.k₀ []) Q ((x.map a₁).reverse ++ A) C⟩
  | [], P, A, o, hP => by
      show some (TM2.stepAux (ph0 tm₁ tm₂ a₁) (u, v, o) (cstk tm₁ tm₂ P Q A C)) = _
      dsimp only [ph0, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q A C (.inl tm₁.k₀) = P tm₁.k₀ from rfl, hP, upd_inl]
      rfl
  | γ :: xs, P, A, o, hP => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : STEP (some ⟨some (.inr (.inr (false, false))), (u, v, o), cstk tm₁ tm₂ P Q A C⟩) =
          some ⟨some (.inr (.inr (false, false))), (u, v, some (a₁ γ)),
            cstk tm₁ tm₂ (Function.update P tm₁.k₀ xs) Q (a₁ γ :: A) C⟩ := by
        show some (TM2.stepAux (ph0 tm₁ tm₂ a₁) (u, v, o) (cstk tm₁ tm₂ P Q A C)) = _
        dsimp only [ph0, TM2.stepAux]
        rw [show cstk tm₁ tm₂ P Q A C (.inl tm₁.k₀) = P tm₁.k₀ from rfl, hP, upd_inl]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, Option.getD_some,
          List.tail_cons]
        rw [show cstk tm₁ tm₂ (Function.update P tm₁.k₀ xs) Q A C (.inr (.inr false)) = A
          from rfl, upd_A]
        rfl
      rw [h1, ph0_loop u v Q C xs _ _ _ (by simp)]
      simp [Function.update_idem]

theorem ph1_loop (u : tm₁.σ) (v : tm₂.σ) (C : List Bool) :
    ∀ (B : List Bool) (P : ∀ k, List (tm₁.Γ k)) (Q : ∀ k, List (tm₂.Γ k)) (o : Option Bool),
    STEP^[B.length + 1]
        (some ⟨some (.inr (.inr (false, true))), (u, v, o), cstk tm₁ tm₂ P Q B C⟩) =
      some ⟨some (.inl tm₁.main), (u, v, none),
        cstk tm₁ tm₂ (Function.update P tm₁.k₀ (B.reverse.map b₁ ++ P tm₁.k₀))
          (Function.update Q tm₂.k₀ (B.reverse.map b₂ ++ Q tm₂.k₀)) [] C⟩
  | [], P, Q, o => by
      show some (TM2.stepAux (ph1 tm₁ tm₂ b₁ b₂) (u, v, o) (cstk tm₁ tm₂ P Q [] C)) = _
      dsimp only [ph1, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q [] C (.inr (.inr false)) = [] from rfl, upd_A]
      simp
  | b :: bs, P, Q, o => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : STEP (some ⟨some (.inr (.inr (false, true))), (u, v, o),
          cstk tm₁ tm₂ P Q (b :: bs) C⟩) =
          some ⟨some (.inr (.inr (false, true))), (u, v, some b),
            cstk tm₁ tm₂ (Function.update P tm₁.k₀ (b₁ b :: P tm₁.k₀))
              (Function.update Q tm₂.k₀ (b₂ b :: Q tm₂.k₀)) bs C⟩ := by
        show some (TM2.stepAux (ph1 tm₁ tm₂ b₁ b₂) (u, v, o) (cstk tm₁ tm₂ P Q (b :: bs) C)) = _
        dsimp only [ph1, TM2.stepAux]
        rw [show cstk tm₁ tm₂ P Q (b :: bs) C (.inr (.inr false)) = b :: bs from rfl, upd_A]
        simp only [List.head?_cons, Option.isSome_some, Option.getD_some, List.tail_cons]
        rw [show cstk tm₁ tm₂ P Q bs C (.inl tm₁.k₀) = P tm₁.k₀ from rfl, upd_inl]
        rw [show cstk tm₁ tm₂ (Function.update P tm₁.k₀ (b₁ b :: P tm₁.k₀)) Q bs C
          (.inr (.inl tm₂.k₀)) = Q tm₂.k₀ from rfl, upd_inr]
        rfl
      rw [h1, ph1_loop u v C bs _ _ _]
      simp [Function.update_idem]

theorem ph2_loop (u : tm₁.σ) (v : tm₂.σ) (Q : ∀ k, List (tm₂.Γ k)) (A : List Bool) :
    ∀ (y : List (tm₁.Γ tm₁.k₁)) (P : ∀ k, List (tm₁.Γ k)) (C : List Bool) (o : Option Bool),
    P tm₁.k₁ = y →
    STEP^[y.length + 1]
        (some ⟨some (.inr (.inr (true, false))), (u, v, o), cstk tm₁ tm₂ P Q A C⟩) =
      some ⟨some (.inr (.inl tm₂.main)), (u, v, none),
        cstk tm₁ tm₂ (Function.update P tm₁.k₁ []) Q A ((y.map o₁).reverse ++ C)⟩
  | [], P, C, o, hP => by
      show some (TM2.stepAux (ph2 tm₁ tm₂ o₁) (u, v, o) (cstk tm₁ tm₂ P Q A C)) = _
      dsimp only [ph2, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q A C (.inl tm₁.k₁) = P tm₁.k₁ from rfl, hP, upd_inl]
      rfl
  | γ :: ys, P, C, o, hP => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : STEP (some ⟨some (.inr (.inr (true, false))), (u, v, o), cstk tm₁ tm₂ P Q A C⟩) =
          some ⟨some (.inr (.inr (true, false))), (u, v, some (o₁ γ)),
            cstk tm₁ tm₂ (Function.update P tm₁.k₁ ys) Q A (o₁ γ :: C)⟩ := by
        show some (TM2.stepAux (ph2 tm₁ tm₂ o₁) (u, v, o) (cstk tm₁ tm₂ P Q A C)) = _
        dsimp only [ph2, TM2.stepAux]
        rw [show cstk tm₁ tm₂ P Q A C (.inl tm₁.k₁) = P tm₁.k₁ from rfl, hP, upd_inl]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, Option.getD_some,
          List.tail_cons]
        rw [show cstk tm₁ tm₂ (Function.update P tm₁.k₁ ys) Q A C (.inr (.inr true)) = C
          from rfl, upd_C]
        rfl
      rw [h1, ph2_loop u v Q A ys _ _ _ (by simp)]
      simp [Function.update_idem]

theorem ph3_loop (u : tm₁.σ) (v : tm₂.σ) (P : ∀ k, List (tm₁.Γ k)) (A : List Bool) :
    ∀ (C : List Bool) (Q : ∀ k, List (tm₂.Γ k)) (o : Option Bool),
    STEP^[C.length + 1]
        (some ⟨some (.inr (.inr (true, true))), (u, v, o), cstk tm₁ tm₂ P Q A C⟩) =
      some ⟨none, (u, v, none),
        cstk tm₁ tm₂ P (Function.update Q tm₂.k₁ (C.reverse.map c₂ ++ Q tm₂.k₁)) A []⟩
  | [], Q, o => by
      show some (TM2.stepAux (ph3 tm₁ tm₂ c₂) (u, v, o) (cstk tm₁ tm₂ P Q A [])) = _
      dsimp only [ph3, TM2.stepAux]
      rw [show cstk tm₁ tm₂ P Q A [] (.inr (.inr true)) = [] from rfl, upd_C]
      simp
  | b :: bs, Q, o => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : STEP (some ⟨some (.inr (.inr (true, true))), (u, v, o),
          cstk tm₁ tm₂ P Q A (b :: bs)⟩) =
          some ⟨some (.inr (.inr (true, true))), (u, v, some b),
            cstk tm₁ tm₂ P (Function.update Q tm₂.k₁ (c₂ b :: Q tm₂.k₁)) A bs⟩ := by
        show some (TM2.stepAux (ph3 tm₁ tm₂ c₂) (u, v, o) (cstk tm₁ tm₂ P Q A (b :: bs))) = _
        dsimp only [ph3, TM2.stepAux]
        rw [show cstk tm₁ tm₂ P Q A (b :: bs) (.inr (.inr true)) = b :: bs from rfl, upd_C]
        simp only [List.head?_cons, Option.isSome_some, Option.getD_some, List.tail_cons]
        rw [show cstk tm₁ tm₂ P Q A bs (.inr (.inl tm₂.k₁)) = Q tm₂.k₁ from rfl, upd_inr]
        rfl
      rw [h1, ph3_loop u v P A bs _ _]
      simp [Function.update_idem]

end Loops

section Run

theorem upd_nil {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    Function.update (fun j => ([] : List (Γ j))) k [] = fun j => ([] : List (Γ j)) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem init_stk (tm : FinTM2) (x : List (tm.Γ tm.k₀)) :
    Function.update (fun _ => ([] : List _)) tm.k₀ x = (Comp.initCfg tm x).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [Comp.initCfg, initList]
  · rw [Function.update_of_ne h]; simp [Comp.initCfg, initList, h]

theorem halt_out (tm : FinTM2) (y : List (tm.Γ tm.k₁)) : (Comp.haltCfg tm y).stk tm.k₁ = y := by
  simp [Comp.haltCfg, haltList]

theorem halt_upd (tm : FinTM2) (y z : List (tm.Γ tm.k₁)) :
    Function.update (Comp.haltCfg tm y).stk tm.k₁ z =
      Function.update (fun _ => ([] : List _)) tm.k₁ z := by
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]; simp [Comp.haltCfg, haltList, h]

variable (tm₁ tm₂ : FinTM2)
  (a₁ : tm₁.Γ tm₁.k₀ → Bool) (b₁ : Bool → tm₁.Γ tm₁.k₀) (b₂ : Bool → tm₂.Γ tm₂.k₀)
  (o₁ : tm₁.Γ tm₁.k₁ → Bool) (c₂ : Bool → tm₂.Γ tm₂.k₁)

theorem init_cat (x : List (tm₁.Γ tm₁.k₀)) :
    Comp.initCfg (catTM tm₁ tm₂ a₁ b₁ b₂ o₁ c₂) x =
      ⟨some (.inr (.inr (false, false))), (tm₁.initialState, tm₂.initialState, none),
        cstk tm₁ tm₂ (Function.update (fun _ => []) tm₁.k₀ x) (fun _ => []) [] []⟩ := by
  simp only [Comp.initCfg, initList]
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = tm₁.k₀
    · subst h; simp [cstk]
    · simp [cstk, h]
  · simp [cstk]
  · cases k <;> simp [cstk]

theorem halt_cat (z : List (tm₂.Γ tm₂.k₁)) :
    (⟨none, (tm₁.initialState, tm₂.initialState, none),
        cstk tm₁ tm₂ (fun _ => []) (Function.update (fun _ => []) tm₂.k₁ z) [] []⟩ :
        TM2.Cfg (AΓ tm₁ tm₂) (AΛ tm₁ tm₂) (Aσ tm₁ tm₂)) =
      Comp.haltCfg (catTM tm₁ tm₂ a₁ b₁ b₂ o₁ c₂) z := by
  simp only [Comp.haltCfg, haltList]
  congr 1
  funext k
  rcases k with k | k | k
  · simp [cstk]
  · by_cases h : k = tm₂.k₁
    · subst h; simp [cstk]
    · simp [cstk, h]
  · cases k <;> simp [cstk]

theorem iter_chain {α : Type} {f : α → α} {a b c : α} (m n : ℕ) (h₁ : f^[n] a = b)
    (h₂ : f^[m] b = c) : f^[m + n] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

local notation "STEP" => flip bind (TM2.step (prog tm₁ tm₂ a₁ b₁ b₂ o₁ c₂))

theorem cat_run (x₁ : List (tm₁.Γ tm₁.k₀)) (y₁ : List (tm₁.Γ tm₁.k₁))
    (x₂ : List (tm₂.Γ tm₂.k₀)) (y₂ : List (tm₂.Γ tm₂.k₁)) (hb : ∀ γ, b₁ (a₁ γ) = γ)
    (hx₂ : x₁.map (fun γ => b₂ (a₁ γ)) = x₂) (t₁ t₂ : ℕ)
    (e₁ : (flip bind (TM2.step tm₁.m))^[t₁] (some (Comp.initCfg tm₁ x₁)) =
      some (Comp.haltCfg tm₁ y₁))
    (e₂ : (flip bind (TM2.step tm₂.m))^[t₂] (some (Comp.initCfg tm₂ x₂)) =
      some (Comp.haltCfg tm₂ y₂)) :
    STEP^[(y₁.length + 1) + (t₂ + ((y₁.length + 1) + (t₁ + ((x₁.length + 1) +
        (x₁.length + 1)))))] (some (Comp.initCfg (catTM tm₁ tm₂ a₁ b₁ b₂ o₁ c₂) x₁)) =
      some (Comp.haltCfg (catTM tm₁ tm₂ a₁ b₁ b₂ o₁ c₂)
        (y₁.map (fun γ => c₂ (o₁ γ)) ++ y₂)) := by
  set i₁ := tm₁.initialState
  set i₂ := tm₂.initialState
  set Q₂ := (Comp.initCfg tm₂ x₂).stk
  set Cr := (y₁.map o₁).reverse
  have h0 : STEP^[x₁.length + 1] (some (Comp.initCfg (catTM tm₁ tm₂ a₁ b₁ b₂ o₁ c₂) x₁)) =
      some ⟨some (.inr (.inr (false, true))), (i₁, i₂, none),
        cstk tm₁ tm₂ (fun _ => []) (fun _ => []) (x₁.map a₁).reverse []⟩ := by
    rw [init_cat, ph0_loop tm₁ tm₂ a₁ b₁ b₂ o₁ c₂ i₁ i₂ _ [] x₁ _ [] none (by simp)]
    simp only [Function.update_idem, upd_nil, List.append_nil]
  have h1 : STEP^[x₁.length + 1] (some ⟨some (.inr (.inr (false, true))), (i₁, i₂, none),
        cstk tm₁ tm₂ (fun _ => []) (fun _ => []) (x₁.map a₁).reverse []⟩) =
      some (lift₁ tm₁ tm₂ (i₂, none) Q₂ [] [] (Comp.initCfg tm₁ x₁)) := by
    have h := ph1_loop tm₁ tm₂ a₁ b₁ b₂ o₁ c₂ i₁ i₂ [] (x₁.map a₁).reverse
      (fun _ => []) (fun _ => []) none
    rw [List.length_reverse, List.length_map] at h
    rw [h]
    have e1 : List.map b₁ (List.map a₁ x₁) = x₁ := by
      simp [List.map_map, Function.comp_def, hb]
    have e2 : List.map b₂ (List.map a₁ x₁) = x₂ := by
      rw [← hx₂, List.map_map]; rfl
    simp only [List.reverse_reverse, List.append_nil, e1, e2]
    rw [init_stk, init_stk]
    rfl
  have h2 : STEP^[t₁] (some (lift₁ tm₁ tm₂ (i₂, none) Q₂ [] [] (Comp.initCfg tm₁ x₁))) =
      some ⟨some (.inr (.inr (true, false))), (i₁, i₂, none),
        cstk tm₁ tm₂ (Comp.haltCfg tm₁ y₁).stk Q₂ [] []⟩ :=
    iter_lift₁ tm₁ tm₂ a₁ b₁ b₂ o₁ c₂ _ _ _ _ t₁ _ _ e₁
  have h3 : STEP^[y₁.length + 1] (some ⟨some (.inr (.inr (true, false))), (i₁, i₂, none),
        cstk tm₁ tm₂ (Comp.haltCfg tm₁ y₁).stk Q₂ [] []⟩) =
      some (lift₂ tm₁ tm₂ i₁ none (fun _ => []) [] Cr (Comp.initCfg tm₂ x₂)) := by
    rw [ph2_loop tm₁ tm₂ a₁ b₁ b₂ o₁ c₂ i₁ i₂ Q₂ [] y₁ _ [] none (halt_out tm₁ y₁)]
    have e : Function.update (Comp.haltCfg tm₁ y₁).stk tm₁.k₁ [] = fun _ => [] := by
      rw [halt_upd, upd_nil]
    rw [e, List.append_nil]
    rfl
  have h4 : STEP^[t₂] (some (lift₂ tm₁ tm₂ i₁ none (fun _ => []) [] Cr (Comp.initCfg tm₂ x₂))) =
      some ⟨some (.inr (.inr (true, true))), (i₁, i₂, none),
        cstk tm₁ tm₂ (fun _ => []) (Comp.haltCfg tm₂ y₂).stk [] Cr⟩ :=
    iter_lift₂ tm₁ tm₂ a₁ b₁ b₂ o₁ c₂ _ _ _ _ _ t₂ _ _ e₂
  have h5 : STEP^[y₁.length + 1] (some ⟨some (.inr (.inr (true, true))), (i₁, i₂, none),
        cstk tm₁ tm₂ (fun _ => []) (Comp.haltCfg tm₂ y₂).stk [] Cr⟩) =
      some (Comp.haltCfg (catTM tm₁ tm₂ a₁ b₁ b₂ o₁ c₂)
        (y₁.map (fun γ => c₂ (o₁ γ)) ++ y₂)) := by
    have h := ph3_loop tm₁ tm₂ a₁ b₁ b₂ o₁ c₂ i₁ i₂ (fun _ => []) [] Cr
      (Comp.haltCfg tm₂ y₂).stk none
    have hl : Cr.length = y₁.length := by simp [Cr]
    rw [hl] at h
    rw [h, halt_out, halt_upd]
    have e : Cr.reverse.map c₂ = y₁.map (fun γ => c₂ (o₁ γ)) := by
      simp [Cr, List.map_map, Function.comp_def]
    rw [e]
    exact congrArg some (halt_cat tm₁ tm₂ a₁ b₁ b₂ o₁ c₂ _)
  exact iter_chain _ _ (iter_chain _ _ (iter_chain _ _ (iter_chain _ _
    (iter_chain _ _ h0 h1) h2) h3) h4) h5

end Run

section Poly

variable {f₁ f₂ : List Bool → List Bool}

abbrev Enc : List Bool → List Bool := (encodingList Bool).encode

noncomputable def catTime (M₁ : TM2ComputableInPolyTime Enc Enc f₁)
    (M₂ : TM2ComputableInPolyTime Enc Enc f₂) : Polynomial ℕ :=
  2 * (Polynomial.X + 1) + M₁.time +
    2 * (Polynomial.X + Polynomial.C (Comp.maxPush M₁.tm) * M₁.time + 1) + M₂.time

noncomputable abbrev catMach (M₁ : TM2ComputableInPolyTime Enc Enc f₁)
    (M₂ : TM2ComputableInPolyTime Enc Enc f₂) : FinTM2 :=
  catTM M₁.tm M₂.tm M₁.inputAlphabet M₁.inputAlphabet.symm M₂.inputAlphabet.symm
    M₁.outputAlphabet M₂.outputAlphabet.symm

def catOut (M₁ : TM2ComputableInPolyTime Enc Enc f₁) (M₂ : TM2ComputableInPolyTime Enc Enc f₂)
    (x : List Bool) :
    TM2OutputsInTime (catMach M₁ M₂) (List.map M₁.inputAlphabet.invFun (Enc x))
      (some (List.map M₂.outputAlphabet.invFun (Enc (f₁ x ++ f₂ x))))
      ((catTime M₁ M₂).eval (Enc x).length) :=
  let h₁ := M₁.outputsFun x
  let h₂ := M₂.outputsFun x
  let y₁ := List.map M₁.outputAlphabet.invFun (Enc (f₁ x))
  let x₁ := List.map M₁.inputAlphabet.invFun (Enc x)
  { steps := (y₁.length + 1) + (h₂.steps + ((y₁.length + 1) + (h₁.steps + ((x₁.length + 1) +
      (x₁.length + 1)))))
    evals_in_steps := by
      have e := cat_run M₁.tm M₂.tm M₁.inputAlphabet M₁.inputAlphabet.symm
        M₂.inputAlphabet.symm M₁.outputAlphabet M₂.outputAlphabet.symm x₁ y₁
        (List.map M₂.inputAlphabet.invFun (Enc x))
        (List.map M₂.outputAlphabet.invFun (Enc (f₂ x)))
        (fun γ => Equiv.symm_apply_apply _ γ)
        (by simp [x₁, List.map_map, Function.comp_def]) h₁.steps h₂.steps
        h₁.evals_in_steps h₂.evals_in_steps
      have hy : y₁.map (fun γ => M₂.outputAlphabet.symm (M₁.outputAlphabet γ)) ++
          List.map M₂.outputAlphabet.invFun (Enc (f₂ x)) =
          List.map M₂.outputAlphabet.invFun (Enc (f₁ x ++ f₂ x)) := by
        simp [y₁, Enc, encodingList, List.map_map, Function.comp_def]
      rw [hy] at e
      exact e
    steps_le_m := by
      have s1 : h₁.steps ≤ M₁.time.eval (Enc x).length := h₁.steps_le_m
      have s2 : h₂.steps ≤ M₂.time.eval (Enc x).length := h₂.steps_le_m
      have hlen := Comp.iter_len M₁.tm h₁.steps (Comp.initCfg M₁.tm x₁) (Comp.haltCfg M₁.tm y₁)
        h₁.evals_in_steps M₁.tm.k₁
      rw [halt_out] at hlen
      have hin := Comp.init_len M₁.tm x₁ M₁.tm.k₁
      have hx : x₁.length = (Enc x).length := by simp [x₁]
      have hc : Comp.maxPush M₁.tm * h₁.steps ≤ Comp.maxPush M₁.tm * M₁.time.eval (Enc x).length :=
        Nat.mul_le_mul (le_refl _) s1
      have hev : (catTime M₁ M₂).eval (Enc x).length =
          2 * ((Enc x).length + 1) + M₁.time.eval (Enc x).length +
            2 * ((Enc x).length + Comp.maxPush M₁.tm * M₁.time.eval (Enc x).length + 1) +
            M₂.time.eval (Enc x).length := by
        simp [catTime]
      show (y₁.length + 1) + (h₂.steps + ((y₁.length + 1) + (h₁.steps + ((x₁.length + 1) +
        (x₁.length + 1))))) ≤ _
      omega }

noncomputable def catPoly (M₁ : TM2ComputableInPolyTime Enc Enc f₁)
    (M₂ : TM2ComputableInPolyTime Enc Enc f₂) :
    TM2ComputableInPolyTime Enc Enc (fun x => f₁ x ++ f₂ x) where
  tm := catMach M₁ M₂
  inputAlphabet := M₁.inputAlphabet
  outputAlphabet := M₂.outputAlphabet
  time := catTime M₁ M₂
  outputsFun := catOut M₁ M₂

end Poly

end B0015.Poly.Cat

namespace B0015.Poly

open B0015.Statements

theorem polyTimeFun_append {f₁ f₂ : Word → Word} (h₁ : PolyTimeFun f₁) (h₂ : PolyTimeFun f₂) :
    PolyTimeFun (fun x => f₁ x ++ f₂ x) := by
  obtain ⟨M₁⟩ := h₁
  obtain ⟨M₂⟩ := h₂
  exact ⟨Cat.catPoly M₁ M₂⟩

end B0015.Poly
