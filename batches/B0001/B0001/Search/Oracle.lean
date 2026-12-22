import B0001.Search.OracleSpec
import B0001.TM2.Comp

noncomputable section

namespace B0001.Oracle

open Turing Computability B0001.TM2Block

theorem oiter_trans {α : Type*} (g : α → Option α) {a b c : α} {m n : ℕ}
    (h₁ : (flip bind g)^[m] (some a) = some b) (h₂ : (flip bind g)^[n] (some b) = some c) :
    (flip bind g)^[n + m] (some a) = some c := by
  rw [Function.iterate_add_apply, h₁, h₂]

inductive OMove
  | head
  | transfer
  | read
  deriving DecidableEq

instance : Fintype OMove :=
  ⟨{.head, .transfer, .read}, fun g => by cases g <;> simp⟩

abbrev OΓ (K : Type) (D : FinTM2) : K ⊕ D.K → Type
  | .inl _ => Bool
  | .inr k => D.Γ k

abbrev OΛ {K : Type} (C : Ctrl K) (D : FinTM2) : Type :=
  C.pre.L ⊕ C.ask.L ⊕ C.use.L ⊕ C.post.L ⊕ D.Λ ⊕ OMove

abbrev Oσ (D : FinTM2) : Type := Option Bool × D.σ

def ostk {K : Type} (D : FinTM2) (S : ∀ k : K, List (BΓ K k)) (Q : ∀ k, List (D.Γ k)) :
    ∀ k : K ⊕ D.K, List (OΓ K D k)
  | .inl k => S k
  | .inr k => Q k

section Code

variable {K : Type} (C : Ctrl K) (D : FinTM2)

abbrev lP (l : C.pre.L) : OΛ C D := .inl l
abbrev lA (l : C.ask.L) : OΛ C D := .inr (.inl l)
abbrev lU (l : C.use.L) : OΛ C D := .inr (.inr (.inl l))
abbrev lF (l : C.post.L) : OΛ C D := .inr (.inr (.inr (.inl l)))
abbrev lD (l : D.Λ) : OΛ C D := .inr (.inr (.inr (.inr (.inl l))))
abbrev lG (g : OMove) : OΛ C D := .inr (.inr (.inr (.inr (.inr g))))

def trC {L : Type} (emb : L → OΛ C D) (ex : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D)) :
    TM2.Stmt (BΓ K) L (Option Bool) → TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D)
  | .push k f q => .push (.inl k) (fun s => f s.1) (trC emb ex q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (trC emb ex q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (trC emb ex q)
  | .load f q => .load (fun s => (f s.1, s.2)) (trC emb ex q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trC emb ex q₁) (trC emb ex q₂)
  | .goto f => .goto (fun s => emb (f s.1))
  | .halt => ex

def trD : TM2.Stmt D.Γ D.Λ D.σ → TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D)
  | .push k f q => .push (.inr k) (fun s => f s.2) (trD q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (trD q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (trD q)
  | .load f q => .load (fun s => (s.1, f s.2)) (trD q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (trD q₁) (trD q₂)
  | .goto f => .goto (fun s => lD C D (f s.2))
  | .halt => .goto (fun _ => lG C D .read)

def gHead : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D) :=
  .pop (.inl C.ck) (fun s o => (o, s.2))
    (.branch (fun s => s.1.isSome) (.goto fun _ => lA C D C.ask.start)
      (.goto fun _ => lF C D C.post.start))

def gTransfer (dIn : Bool → D.Γ D.k₀) : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D) :=
  .pop (.inl C.qk) (fun s o => (o, s.2))
    (.branch (fun s => s.1.isSome)
      (.push (.inr D.k₀) (fun s => dIn (s.1.getD false))
        (.load (fun s => (none, s.2)) (.goto fun _ => lG C D .transfer)))
      (.goto fun _ => lD C D D.main))

def gRead (dOut : D.Γ D.k₁ → Bool) : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D) :=
  .pop (.inr D.k₁) (fun s o => (o.map dOut, s.2)) (.goto fun _ => lU C D C.use.start)

def oprog (dIn : Bool → D.Γ D.k₀) (dOut : D.Γ D.k₁ → Bool) :
    OΛ C D → TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D)
  | .inl l => trC C D (lP C D) (.goto fun _ => lG C D .head) (C.pre.code l)
  | .inr (.inl l) => trC C D (lA C D) (.goto fun _ => lG C D .transfer) (C.ask.code l)
  | .inr (.inr (.inl l)) => trC C D (lU C D) (.goto fun _ => lG C D .head) (C.use.code l)
  | .inr (.inr (.inr (.inl l))) => trC C D (lF C D) .halt (C.post.code l)
  | .inr (.inr (.inr (.inr (.inl l)))) => trD C D (D.m l)
  | .inr (.inr (.inr (.inr (.inr .head)))) => gHead C D
  | .inr (.inr (.inr (.inr (.inr .transfer)))) => gTransfer C D dIn
  | .inr (.inr (.inr (.inr (.inr .read)))) => gRead C D dOut

end Code

section Run

variable {K : Type} [DecidableEq K] (C : Ctrl K) (D : FinTM2) (dIn : Bool → D.Γ D.k₀)
  (dOut : D.Γ D.k₁ → Bool)

theorem ostk_inl (S : ∀ k : K, List (BΓ K k)) (Q : ∀ k, List (D.Γ k)) (k : K) (x : List Bool) :
    Function.update (ostk D S Q) (.inl k) x = ostk D (Function.update S k x) Q := by aesop

theorem ostk_inr (S : ∀ k : K, List (BΓ K k)) (Q : ∀ k, List (D.Γ k)) (k : D.K)
    (x : List (D.Γ k)) :
    Function.update (ostk D S Q) (.inr k) x = ostk D S (Function.update Q k x) := by aesop

abbrev orTM [Fintype K] : FinTM2 where
  K := K ⊕ D.K
  kDecidableEq := inferInstance
  kFin := by haveI := D.kFin; exact inferInstance
  k₀ := .inl C.kin
  k₁ := .inl C.kout
  Γ := OΓ K D
  Λ := OΛ C D
  main := lP C D C.pre.start
  ΛFin := by haveI := D.ΛFin; exact inferInstance
  σ := Oσ D
  initialState := (none, D.initialState)
  σFin := by haveI := D.σFin; exact inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := oprog C D dIn dOut

def liftC {L : Type} (emb : L → OΛ C D) (ex : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D)) (w : D.σ)
    (Q : ∀ k, List (D.Γ k)) (c : TM2.Cfg (BΓ K) L (Option Bool)) :
    TM2.Cfg (OΓ K D) (OΛ C D) (Oσ D) :=
  match c.l with
  | some l => ⟨some (emb l), (c.var, w), ostk D c.stk Q⟩
  | none => TM2.stepAux ex (c.var, w) (ostk D c.stk Q)

theorem stepAux_trC {L : Type} (emb : L → OΛ C D) (ex : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D))
    (w : D.σ) (Q : ∀ k, List (D.Γ k)) :
    ∀ (q : TM2.Stmt (BΓ K) L (Option Bool)) (v : Option Bool) (S : ∀ k, List (BΓ K k)),
      TM2.stepAux (trC C D emb ex q) (v, w) (ostk D S Q) = liftC C D emb ex w Q (TM2.stepAux q v S)
  | .push k f q, v, S => by
      dsimp only [trC, TM2.stepAux]
      rw [show ostk D S Q (.inl k) = S k from rfl, ostk_inl]
      exact stepAux_trC emb ex w Q q v _
  | .peek k f q, v, S => by
      dsimp only [trC, TM2.stepAux]
      exact stepAux_trC emb ex w Q q _ S
  | .pop k f q, v, S => by
      dsimp only [trC, TM2.stepAux]
      rw [show ostk D S Q (.inl k) = S k from rfl, ostk_inl]
      exact stepAux_trC emb ex w Q q _ _
  | .load f q, v, S => by
      dsimp only [trC, TM2.stepAux]
      exact stepAux_trC emb ex w Q q _ S
  | .branch f q₁ q₂, v, S => by
      dsimp only [trC, TM2.stepAux]
      cases f v
      · exact stepAux_trC emb ex w Q q₂ v S
      · exact stepAux_trC emb ex w Q q₁ v S
  | .goto f, v, S => rfl
  | .halt, v, S => rfl

theorem step_liftC {F : Block K (Option Bool)} (emb : F.L → OΛ C D)
    (ex : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D))
    (hc : ∀ l, oprog C D dIn dOut (emb l) = trC C D emb ex (F.code l)) (w : D.σ)
    (Q : ∀ k, List (D.Γ k)) (c c' : TM2.Cfg (BΓ K) F.L (Option Bool))
    (hs : TM2.step F.code c = some c') :
    TM2.step (oprog C D dIn dOut) (liftC C D emb ex w Q c) = some (liftC C D emb ex w Q c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact absurd hs (by simp [TM2.step])
  | some l =>
      have h' : TM2.stepAux (F.code l) v S = c' := by simpa [TM2.step] using hs
      subst h'
      show some (TM2.stepAux (oprog C D dIn dOut (emb l)) (v, w) (ostk D S Q)) = _
      rw [hc, stepAux_trC]

theorem iter_liftC {F : Block K (Option Bool)} (emb : F.L → OΛ C D)
    (ex : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D))
    (hc : ∀ l, oprog C D dIn dOut (emb l) = trC C D emb ex (F.code l)) (w : D.σ)
    (Q : ∀ k, List (D.Γ k)) : ∀ (t : ℕ) (c c' : TM2.Cfg (BΓ K) F.L (Option Bool)),
    (flip bind (TM2.step F.code))^[t] (some c) = some c' →
    (flip bind (TM2.step (oprog C D dIn dOut)))^[t] (some (liftC C D emb ex w Q c)) =
      some (liftC C D emb ex w Q c')
  | 0, c, c', h => by simp_all
  | t + 1, c, c', h => by
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hr : (flip bind (TM2.step F.code))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          rw [iter_liftC emb ex hc w Q t c c'' hr]
          exact step_liftC C D dIn dOut emb ex hc w Q c'' c' h

theorem runs_liftC {F : Block K (Option Bool)} (emb : F.L → OΛ C D)
    (ex : TM2.Stmt (OΓ K D) (OΛ C D) (Oσ D))
    (hc : ∀ l, oprog C D dIn dOut (emb l) = trC C D emb ex (F.code l)) (w : D.σ)
    (Q : ∀ k, List (D.Γ k)) {v v' : Option Bool} {S S' : ∀ k, List (BΓ K k)} {t : ℕ}
    (hr : Runs F v S v' S' t) :
    (flip bind (TM2.step (oprog C D dIn dOut)))^[t]
        (some ⟨some (emb F.start), (v, w), ostk D S Q⟩) =
      some (TM2.stepAux ex (v', w) (ostk D S' Q)) :=
  iter_liftC C D dIn dOut emb ex hc w Q t ⟨some F.start, v, S⟩ ⟨none, v', S'⟩ hr

def liftD (b : Option Bool) (S : ∀ k : K, List (BΓ K k)) (c : TM2.Cfg D.Γ D.Λ D.σ) :
    TM2.Cfg (OΓ K D) (OΛ C D) (Oσ D) :=
  ⟨some (match c.l with | some l => lD C D l | none => lG C D .read), (b, c.var),
    ostk D S c.stk⟩

theorem stepAux_trD (b : Option Bool) (S : ∀ k : K, List (BΓ K k)) :
    ∀ (q : TM2.Stmt D.Γ D.Λ D.σ) (v : D.σ) (Q : ∀ k, List (D.Γ k)),
      TM2.stepAux (trD C D q) (b, v) (ostk D S Q) = liftD C D b S (TM2.stepAux q v Q)
  | .push k f q, v, Q => by
      dsimp only [trD, TM2.stepAux]
      rw [show ostk D S Q (.inr k) = Q k from rfl, ostk_inr]
      exact stepAux_trD b S q v _
  | .peek k f q, v, Q => by
      dsimp only [trD, TM2.stepAux]
      exact stepAux_trD b S q _ Q
  | .pop k f q, v, Q => by
      dsimp only [trD, TM2.stepAux]
      rw [show ostk D S Q (.inr k) = Q k from rfl, ostk_inr]
      exact stepAux_trD b S q _ _
  | .load f q, v, Q => by
      dsimp only [trD, TM2.stepAux]
      exact stepAux_trD b S q _ Q
  | .branch f q₁ q₂, v, Q => by
      dsimp only [trD, TM2.stepAux]
      cases f v
      · exact stepAux_trD b S q₂ v Q
      · exact stepAux_trD b S q₁ v Q
  | .goto f, v, Q => rfl
  | .halt, v, Q => rfl

theorem step_liftD (b : Option Bool) (S : ∀ k : K, List (BΓ K k)) (c c' : TM2.Cfg D.Γ D.Λ D.σ)
    (hs : TM2.step D.m c = some c') :
    TM2.step (oprog C D dIn dOut) (liftD C D b S c) = some (liftD C D b S c') := by
  obtain ⟨l, v, Q⟩ := c
  cases l with
  | none => exact absurd hs (by simp [TM2.step])
  | some l =>
      have h' : TM2.stepAux (D.m l) v Q = c' := by simpa [TM2.step] using hs
      subst h'
      show some (TM2.stepAux (trD C D (D.m l)) (b, v) (ostk D S Q)) = _
      rw [stepAux_trD]

theorem iter_liftD (b : Option Bool) (S : ∀ k : K, List (BΓ K k)) :
    ∀ (t : ℕ) (c c' : TM2.Cfg D.Γ D.Λ D.σ), (flip bind (TM2.step D.m))^[t] (some c) = some c' →
    (flip bind (TM2.step (oprog C D dIn dOut)))^[t] (some (liftD C D b S c)) =
      some (liftD C D b S c')
  | 0, c, c', h => by simp_all
  | t + 1, c, c', h => by
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hr : (flip bind (TM2.step D.m))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          rw [iter_liftD b S t c c'' hr]
          exact step_liftD C D dIn dOut b S c'' c' h

theorem haltD_stk (y : List (D.Γ D.k₁)) :
    Function.update (TMComp.haltCfg D y).stk D.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = D.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [TMComp.haltCfg, haltList, h]

theorem haltD_out (y : List (D.Γ D.k₁)) : (TMComp.haltCfg D y).stk D.k₁ = y := by
  simp [TMComp.haltCfg, haltList]

theorem initD_stk (x : List (D.Γ D.k₀)) :
    Function.update (fun _ => ([] : List _)) D.k₀ x = (TMComp.initCfg D x).stk := by
  funext k
  by_cases h : k = D.k₀
  · subst h; simp [TMComp.initCfg, initList]
  · rw [Function.update_of_ne h]; simp [TMComp.initCfg, initList, h]

theorem head_some (S : ∀ k : K, List (BΓ K k)) (Q : ∀ k, List (D.Γ k)) (b₀ : Option Bool)
    (w : D.σ) (b : Bool) (c : List Bool) (hS : S C.ck = b :: c) :
    TM2.step (oprog C D dIn dOut) ⟨some (lG C D .head), (b₀, w), ostk D S Q⟩ =
      some ⟨some (lA C D C.ask.start), (some b, w), ostk D (Function.update S C.ck c) Q⟩ := by
  show some (TM2.stepAux (gHead C D) (b₀, w) (ostk D S Q)) = _
  dsimp only [gHead, TM2.stepAux]
  rw [show ostk D S Q (.inl C.ck) = S C.ck from rfl, hS]
  aesop

theorem head_none (S : ∀ k : K, List (BΓ K k)) (Q : ∀ k, List (D.Γ k)) (b₀ : Option Bool)
    (w : D.σ) (hS : S C.ck = []) :
    TM2.step (oprog C D dIn dOut) ⟨some (lG C D .head), (b₀, w), ostk D S Q⟩ =
      some ⟨some (lF C D C.post.start), (none, w), ostk D S Q⟩ := by
  show some (TM2.stepAux (gHead C D) (b₀, w) (ostk D S Q)) = _
  dsimp only [gHead, TM2.stepAux]
  rw [show ostk D S Q (.inl C.ck) = S C.ck from rfl, hS]
  aesop

theorem transfer_loop (w : D.σ) : ∀ (l : List Bool) (S : ∀ k : K, List (BΓ K k))
    (Q : ∀ k, List (D.Γ k)), S C.qk = l →
    (flip bind (TM2.step (oprog C D dIn dOut)))^[l.length + 1]
        (some ⟨some (lG C D .transfer), (none, w), ostk D S Q⟩) =
      some ⟨some (lD C D D.main), (none, w),
        ostk D (Function.update S C.qk []) (Function.update Q D.k₀ (l.reverse.map dIn ++ Q D.k₀))⟩
  | [], S, Q, hS => by
      show some (TM2.stepAux (gTransfer C D dIn) (none, w) (ostk D S Q)) = _
      dsimp only [gTransfer, TM2.stepAux]
      rw [show ostk D S Q (.inl C.qk) = S C.qk from rfl, hS]
      aesop
  | x :: l, S, Q, hS => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : flip bind (TM2.step (oprog C D dIn dOut))
          (some ⟨some (lG C D .transfer), (none, w), ostk D S Q⟩) =
          some ⟨some (lG C D .transfer), (none, w),
            ostk D (Function.update S C.qk l) (Function.update Q D.k₀ (dIn x :: Q D.k₀))⟩ := by
        show some (TM2.stepAux (gTransfer C D dIn) (none, w) (ostk D S Q)) = _
        dsimp only [gTransfer, TM2.stepAux]
        rw [show ostk D S Q (.inl C.qk) = S C.qk from rfl, hS]
        aesop
      rw [h1, transfer_loop w l _ _ (by simp)]
      simp [Function.update_idem]

theorem read_step (S : ∀ k : K, List (BΓ K k)) (b : Option Bool) (y : D.Γ D.k₁) :
    TM2.step (oprog C D dIn dOut)
        ⟨some (lG C D .read), (b, D.initialState), ostk D S (TMComp.haltCfg D [y]).stk⟩ =
      some ⟨some (lU C D C.use.start), (some (dOut y), D.initialState),
        ostk D S (fun _ => [])⟩ := by
  show some (TM2.stepAux (gRead C D dOut) (b, D.initialState)
    (ostk D S (TMComp.haltCfg D [y]).stk)) = _
  dsimp only [gRead, TM2.stepAux]
  rw [show ostk D S (TMComp.haltCfg D [y]).stk (.inr D.k₁) = (TMComp.haltCfg D [y]).stk D.k₁
    from rfl, haltD_out, ostk_inr]
  dsimp only [List.head?, List.tail, Option.map]
  rw [haltD_stk]

def Decides (d : List Bool → Bool) (T : ℕ → ℕ) : Prop :=
  ∀ q : List Bool, ∃ s ≤ T q.length, ∃ y : D.Γ D.k₁, dOut y = d q ∧
    (flip bind (TM2.step D.m))^[s] (some (TMComp.initCfg D (q.map dIn))) =
      some (TMComp.haltCfg D [y])

def headCfg (S : ∀ k : K, List (BΓ K k)) : TM2.Cfg (OΓ K D) (OΛ C D) (Oσ D) :=
  ⟨some (lG C D .head), (none, D.initialState), ostk D S (fun _ => [])⟩

theorem round_reach {d : List Bool → Bool} {T : ℕ → ℕ} (hD : Decides D dIn dOut d T)
    {S S' : ∀ k : K, List (BΓ K k)} {B : ℕ} (hR : RoundLe C d T S S' B) :
    ∃ t ≤ B, (flip bind (TM2.step (oprog C D dIn dOut)))^[t] (some (headCfg C D S)) =
      some (headCfg C D S') := by
  obtain ⟨b, c, S₁, q, t₁, t₂, hck, ⟨t₁', ht₁, r₁⟩, hq, ⟨t₂', ht₂, r₂⟩, hB⟩ := hR
  obtain ⟨s, hs, y, hy, hrun⟩ := hD q
  have e1 : (flip bind (TM2.step (oprog C D dIn dOut)))^[1] (some (headCfg C D S)) =
      some ⟨some (lA C D C.ask.start), (some b, D.initialState),
        ostk D (Function.update S C.ck c) (fun _ => [])⟩ :=
    head_some C D dIn dOut S (fun _ => []) none D.initialState b c hck
  have e2 : (flip bind (TM2.step (oprog C D dIn dOut)))^[t₁']
      (some ⟨some (lA C D C.ask.start), (some b, D.initialState),
        ostk D (Function.update S C.ck c) (fun _ => [])⟩) =
      some ⟨some (lG C D .transfer), (none, D.initialState), ostk D S₁ (fun _ => [])⟩ :=
    runs_liftC C D dIn dOut (lA C D) (.goto fun _ => lG C D .transfer) (fun _ => rfl)
      D.initialState (fun _ => []) r₁
  have e3 : (flip bind (TM2.step (oprog C D dIn dOut)))^[q.length + 1]
      (some ⟨some (lG C D .transfer), (none, D.initialState), ostk D S₁ (fun _ => [])⟩) =
      some (liftD C D none (Function.update S₁ C.qk []) (TMComp.initCfg D (q.map dIn))) := by
    have h := transfer_loop C D dIn dOut D.initialState q.reverse S₁ (fun _ => []) hq
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h
    rw [initD_stk] at h
    exact h
  have e4 : (flip bind (TM2.step (oprog C D dIn dOut)))^[s]
      (some (liftD C D none (Function.update S₁ C.qk []) (TMComp.initCfg D (q.map dIn)))) =
      some (liftD C D none (Function.update S₁ C.qk []) (TMComp.haltCfg D [y])) :=
    iter_liftD C D dIn dOut none _ s _ _ hrun
  have e5 : (flip bind (TM2.step (oprog C D dIn dOut)))^[1]
      (some (liftD C D none (Function.update S₁ C.qk []) (TMComp.haltCfg D [y]))) =
      some ⟨some (lU C D C.use.start), (some (d q), D.initialState),
        ostk D (Function.update S₁ C.qk []) (fun _ => [])⟩ := by
    rw [← hy]
    exact read_step C D dIn dOut (Function.update S₁ C.qk []) none y
  have e6 : (flip bind (TM2.step (oprog C D dIn dOut)))^[t₂']
      (some ⟨some (lU C D C.use.start), (some (d q), D.initialState),
        ostk D (Function.update S₁ C.qk []) (fun _ => [])⟩) =
      some (headCfg C D S') :=
    runs_liftC C D dIn dOut (lU C D) (.goto fun _ => lG C D .head) (fun _ => rfl)
      D.initialState (fun _ => []) r₂
  exact ⟨t₂' + (1 + (s + ((q.length + 1) + (t₁' + 1)))), by omega,
    oiter_trans _ (oiter_trans _ (oiter_trans _ (oiter_trans _ (oiter_trans _ e1 e2) e3) e4) e5)
      e6⟩

theorem rounds_reach {d : List Bool → Bool} {T : ℕ → ℕ} (hD : Decides D dIn dOut d T) (N : ℕ)
    (S : ℕ → ∀ k : K, List (BΓ K k)) (B : ℕ → ℕ)
    (hr : ∀ i < N, RoundLe C d T (S i) (S (i + 1)) (B i)) :
    ∀ i ≤ N, ∃ t ≤ ∑ j ∈ Finset.range i, B j,
      (flip bind (TM2.step (oprog C D dIn dOut)))^[t] (some (headCfg C D (S 0))) =
        some (headCfg C D (S i)) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨0, Nat.zero_le _, rfl⟩
  | succ i ih =>
      intro hi
      obtain ⟨t, ht, e⟩ := ih (by omega)
      obtain ⟨t', ht', e'⟩ := round_reach C D dIn dOut hD (hr i (by omega))
      refine ⟨t' + t, ?_, oiter_trans _ e e'⟩
      rw [Finset.sum_range_succ]; omega

theorem init_or [Fintype K] (x : List Bool) :
    TMComp.initCfg (orTM C D dIn dOut) x =
      ⟨some (lP C D C.pre.start), (none, D.initialState), ostk D (inS C x) (fun _ => [])⟩ := by
  simp only [TMComp.initCfg, initList]
  congr 1
  funext k
  aesop

theorem halt_or [Fintype K] (y : List Bool) :
    (⟨none, (none, D.initialState), ostk D (outS C y) (fun _ => [])⟩ :
        TM2.Cfg (OΓ K D) (OΛ C D) (Oσ D)) = TMComp.haltCfg (orTM C D dIn dOut) y := by
  simp only [TMComp.haltCfg, haltList]
  congr 1
  funext k
  aesop

theorem or_run [Fintype K] {d : List Bool → Bool} {T : ℕ → ℕ} (hD : Decides D dIn dOut d T)
    (f : List Bool → List Bool) (x : List Bool) (N t₀ tF : ℕ) (S : ℕ → ∀ k : K, List (BΓ K k))
    (B : ℕ → ℕ) (hpre : RunsLe C.pre none (inS C x) none (S 0) t₀)
    (hr : ∀ i < N, RoundLe C d T (S i) (S (i + 1)) (B i)) (hck : S N C.ck = [])
    (hpost : RunsLe C.post none (S N) none (outS C (f x)) tF) :
    ∃ t ≤ t₀ + (∑ i ∈ Finset.range N, B i) + 1 + tF,
      (flip bind (TM2.step (oprog C D dIn dOut)))^[t]
          (some (TMComp.initCfg (orTM C D dIn dOut) x)) =
        some (TMComp.haltCfg (orTM C D dIn dOut) (f x)) := by
  obtain ⟨t₀', ht₀, r₀⟩ := hpre
  obtain ⟨tF', htF, rF⟩ := hpost
  have e0 : (flip bind (TM2.step (oprog C D dIn dOut)))^[t₀']
      (some (TMComp.initCfg (orTM C D dIn dOut) x)) = some (headCfg C D (S 0)) := by
    rw [init_or]
    exact runs_liftC C D dIn dOut (lP C D) (.goto fun _ => lG C D .head) (fun _ => rfl)
      D.initialState (fun _ => []) r₀
  obtain ⟨tR, htR, eR⟩ := rounds_reach C D dIn dOut hD N S B hr N le_rfl
  have eX : (flip bind (TM2.step (oprog C D dIn dOut)))^[1] (some (headCfg C D (S N))) =
      some ⟨some (lF C D C.post.start), (none, D.initialState), ostk D (S N) (fun _ => [])⟩ :=
    head_none C D dIn dOut (S N) (fun _ => []) none D.initialState hck
  have eF : (flip bind (TM2.step (oprog C D dIn dOut)))^[tF']
      (some ⟨some (lF C D C.post.start), (none, D.initialState), ostk D (S N) (fun _ => [])⟩) =
      some (TMComp.haltCfg (orTM C D dIn dOut) (f x)) := by
    rw [← halt_or]
    exact runs_liftC C D dIn dOut (lF C D) .halt (fun _ => rfl) D.initialState (fun _ => []) rF
  exact ⟨tF' + (1 + (tR + t₀')), by omega,
    oiter_trans _ (oiter_trans _ (oiter_trans _ e0 eR) eX) eF⟩

end Run

theorem decides_of {d : List Bool → Bool}
    (M : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode d) :
    Decides M.tm M.inputAlphabet.symm M.outputAlphabet d (fun n => M.time.eval n) := fun q =>
  ⟨(M.outputsFun q).steps, (M.outputsFun q).steps_le_m, M.outputAlphabet.symm (d q),
    M.outputAlphabet.apply_symm_apply (d q), (M.outputsFun q).evals_in_steps⟩

def orPoly {K : Type} [DecidableEq K] [Fintype K] {d : List Bool → Bool}
    (C : Ctrl K)
    (M : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode d)
    (f : List Bool → List Bool) (P : Polynomial ℕ)
    (h : ∀ x : List Bool, ∃ (N t₀ tF : ℕ) (S : ℕ → ∀ k : K, List (BΓ K k)) (B : ℕ → ℕ),
      RunsLe C.pre none (inS C x) none (S 0) t₀ ∧
      (∀ i < N, RoundLe C d (fun n => M.time.eval n) (S i) (S (i + 1)) (B i)) ∧
      S N C.ck = [] ∧
      RunsLe C.post none (S N) none (outS C (f x)) tF ∧
      t₀ + (∑ i ∈ Finset.range N, B i) + 1 + tF ≤ P.eval x.length) :
    TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f where
  tm := orTM C M.tm M.inputAlphabet.symm M.outputAlphabet
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := P
  outputsFun := fun x => by
    have hx : ∃ t ≤ P.eval x.length,
        (flip bind (TM2.step (oprog C M.tm M.inputAlphabet.symm M.outputAlphabet)))^[t]
            (some (TMComp.initCfg (orTM C M.tm M.inputAlphabet.symm M.outputAlphabet) x)) =
          some (TMComp.haltCfg (orTM C M.tm M.inputAlphabet.symm M.outputAlphabet) (f x)) := by
      obtain ⟨N, t₀, tF, S, B, hpre, hr, hck, hpost, hle⟩ := h x
      obtain ⟨t, ht, e⟩ := or_run C M.tm M.inputAlphabet.symm M.outputAlphabet (decides_of M) f x
        N t₀ tF S B hpre hr hck hpost
      exact ⟨t, le_trans ht hle, e⟩
    have e1 : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode x) = x := by aesop
    have e2 : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode (f x)) = f x := by
      simp [encodingList]
    refine ⟨⟨hx.choose, ?_⟩, ?_⟩
    · show (flip bind (TM2.step (oprog C M.tm M.inputAlphabet.symm M.outputAlphabet)))^[hx.choose]
          (some (TMComp.initCfg (orTM C M.tm M.inputAlphabet.symm M.outputAlphabet)
            (List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode x)))) =
        some (TMComp.haltCfg (orTM C M.tm M.inputAlphabet.symm M.outputAlphabet)
            (List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode (f x))))
      grind
    · exact hx.choose_spec.1

end B0001.Oracle
