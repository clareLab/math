module

public import B0180.Ram.CommandCorrect

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {A M Q base : ℕ}

namespace State

variable (σ : State) (g g' : ℕ → ℤ)

@[simp] theorem sys_arrays_zero : (σ.sys g).arrays 0 = g := by
  simp [State.sys]

theorem sys_arrays_ne {j : ℕ} (h : j ≠ 0) : (σ.sys g).arrays j = σ.arrays j := by
  simp [State.sys, h]

@[simp] theorem sys_memory : (σ.sys g).memory = σ.memory := rfl

theorem sys_self : σ.sys (σ.arrays 0) = σ := by
  cases σ
  simp [State.sys, Function.update_eq_self]

@[simp] theorem sys_sys : (σ.sys g).sys g' = σ.sys g' := by
  simp [State.sys, Function.update_idem]

theorem write_sys {j : ℕ} (hj : j ≠ 0) (i : ℕ) (v : ℤ) :
    (σ.sys g).write j i v = (σ.write j i v).sys g := by
  unfold State.write State.sys
  simp only [Function.update_of_ne hj]
  rw [Function.update_comm (Ne.symm hj)]

theorem write_zero_sys (i : ℕ) (v : ℤ) :
    (σ.sys g).write 0 i v = σ.sys (Function.update g i v) := by
  unfold State.write State.sys
  simp only [Function.update_self, Function.update_idem]

theorem write_zero_eq (i : ℕ) (v : ℤ) :
    σ.write 0 i v = σ.sys (Function.update (σ.arrays 0) i v) := rfl

theorem writeMemory_sys (i : ℕ) (v : ℤ) :
    (σ.sys g).writeMemory i v = (σ.writeMemory i v).sys g := rfl

theorem write_arrays_zero {j : ℕ} (hj : j ≠ 0) (i : ℕ) (v : ℤ) :
    (σ.write j i v).arrays 0 = σ.arrays 0 := by
  unfold State.write
  exact Function.update_of_ne (Ne.symm hj) _ _

end State

theorem Term.val_sys (σ : State) (g : ℕ → ℤ) (e : Term) :
    e.val Q base (σ.sys g) = e.val Q base σ := by
  induction e with
  | lit v => rfl
  | var k =>
    show (σ.sys g).arrays 1 k = σ.arrays 1 k
    rw [State.sys_arrays_ne σ g one_ne_zero]
  | get j e ih =>
    show (σ.sys g).arrays (j + 2) _ = σ.arrays (j + 2) _
    rw [ih, State.sys_arrays_ne σ g (by omega)]
  | input e ih =>
    show (σ.sys g).memory _ = σ.memory _
    rw [ih]
    rfl
  | bin o a b iha ihb =>
    show operate Q o _ _ = operate Q o _ _
    rw [iha, ihb]

theorem loopRun_sys {f : State → State} {g : ℕ → ℤ} (hf : ∀ τ, f (τ.sys g) = (f τ).sys g)
    (k : ℕ) : ∀ m i σ, loopRun f k m i (σ.sys g) = (loopRun f k m i σ).sys g := by
  intro m
  induction m with
  | zero => intro i σ; rfl
  | succ m ih =>
    intro i σ
    show loopRun f k m (i + 1) (f ((σ.sys g).write 1 k i)) =
      (loopRun f k m (i + 1) (f (σ.write 1 k i))).sys g
    rw [State.write_sys σ g one_ne_zero, hf, ih]

theorem loopCost_sys {f : State → State} {c : State → ℕ} {g : ℕ → ℤ}
    (hf : ∀ τ, f (τ.sys g) = (f τ).sys g) (hc : ∀ τ, c (τ.sys g) = c τ) (k : ℕ) :
    ∀ m i σ, loopCost f c k m i (σ.sys g) = loopCost f c k m i σ := by
  intro m
  induction m with
  | zero => intro i σ; rfl
  | succ m ih =>
    intro i σ
    show 47 + c ((σ.sys g).write 1 k i) + loopCost f c k m (i + 1) (f ((σ.sys g).write 1 k i)) =
      47 + c (σ.write 1 k i) + loopCost f c k m (i + 1) (f (σ.write 1 k i))
    rw [State.write_sys σ g one_ne_zero, hc, hf, ih]

theorem Command.exec_sys (p : Command) : ∀ (σ : State) (g : ℕ → ℤ),
    p.exec Q base (σ.sys g) = (p.exec Q base σ).sys g := by
  induction p with
  | skip => intro σ g; rfl
  | assign k e =>
    intro σ g
    show (σ.sys g).write 1 k _ = _
    rw [Term.val_sys, State.write_sys σ g one_ne_zero]
    rfl
  | put j i e =>
    intro σ g
    show (σ.sys g).write (j + 2) _ _ = _
    rw [Term.val_sys, Term.val_sys, State.write_sys σ g (by omega)]
    rfl
  | output i e =>
    intro σ g
    show (σ.sys g).writeMemory _ _ = _
    rw [Term.val_sys, Term.val_sys, State.writeMemory_sys]
    rfl
  | seq a b iha ihb =>
    intro σ g
    show b.exec Q base (a.exec Q base (σ.sys g)) = _
    rw [iha, ihb]
    rfl
  | cond e a b iha ihb =>
    intro σ g
    show (if e.val Q base (σ.sys g) ≠ 0 then _ else _) = _
    rw [Term.val_sys]
    split_ifs with h
    · rw [iha]
      show _ = State.sys (if e.val Q base σ ≠ 0 then a.exec Q base σ else b.exec Q base σ) g
      rw [ite_eq_left h]
    · rw [ihb]
      show _ = State.sys (if e.val Q base σ ≠ 0 then a.exec Q base σ else b.exec Q base σ) g
      rw [ite_eq_right h]
  | loop k e b ih =>
    intro σ g
    show loopRun (b.exec Q base) k (e.val Q base (σ.sys g)).toNat 0 (σ.sys g) = _
    rw [Term.val_sys, loopRun_sys (fun τ => ih τ g)]
    rfl

theorem Command.cost_sys (p : Command) : ∀ (σ : State) (g : ℕ → ℤ),
    p.cost Q base (σ.sys g) = p.cost Q base σ := by
  induction p with
  | skip => intro σ g; rfl
  | assign k e => intro σ g; rfl
  | put j i e => intro σ g; rfl
  | output i e => intro σ g; rfl
  | seq a b iha ihb =>
    intro σ g
    show a.cost Q base (σ.sys g) + b.cost Q base (a.exec Q base (σ.sys g)) = _
    rw [iha, Command.exec_sys, ihb]
    rfl
  | cond e a b iha ihb =>
    intro σ g
    show (if e.val Q base (σ.sys g) ≠ 0 then _ else _) = _
    rw [Term.val_sys]
    split_ifs with h
    · rw [iha]
      show _ = if e.val Q base σ ≠ 0 then e.toExpression.length + 1 + a.cost Q base σ
        else e.toExpression.length + 2 + b.cost Q base σ
      rw [ite_eq_left h]
    · rw [ihb]
      show _ = if e.val Q base σ ≠ 0 then e.toExpression.length + 1 + a.cost Q base σ
        else e.toExpression.length + 2 + b.cost Q base σ
      rw [ite_eq_right h]
  | loop k e b ih =>
    intro σ g
    show e.toExpression.length + 32 + loopCost (b.exec Q base) (b.cost Q base) k
      (e.val Q base (σ.sys g)).toNat 0 (σ.sys g) = _
    rw [Term.val_sys, loopCost_sys (fun τ => Command.exec_sys b τ g) (fun τ => ih τ g)]
    rfl

theorem loopRun_arrays_zero {f : State → State} (hf : ∀ τ, (f τ).arrays 0 = τ.arrays 0)
    (k : ℕ) : ∀ m i σ, (loopRun f k m i σ).arrays 0 = σ.arrays 0 := by
  intro m
  induction m with
  | zero => intro i σ; rfl
  | succ m ih =>
    intro i σ
    show (loopRun f k m (i + 1) (f (σ.write 1 k i))).arrays 0 = _
    rw [ih, hf, State.write_arrays_zero σ one_ne_zero]

theorem Command.exec_arrays_zero (p : Command) :
    ∀ σ : State, (p.exec Q base σ).arrays 0 = σ.arrays 0 := by
  induction p with
  | skip => intro σ; rfl
  | assign k e => intro σ; exact State.write_arrays_zero σ one_ne_zero _ _
  | put j i e => intro σ; exact State.write_arrays_zero σ (by omega) _ _
  | output i e => intro σ; rfl
  | seq a b iha ihb =>
    intro σ
    show (b.exec Q base (a.exec Q base σ)).arrays 0 = _
    rw [ihb, iha]
  | cond e a b iha ihb =>
    intro σ
    show (if e.val Q base σ ≠ 0 then _ else _ : State).arrays 0 = _
    split_ifs
    · exact iha σ
    · exact ihb σ
  | loop k e b ih => intro σ; exact loopRun_arrays_zero ih k _ _ σ

theorem loopRun_induction (f : State → State) (k : ℕ) (P : ℕ → State → Prop) :
    ∀ m i σ, P i σ → (∀ j τ, i ≤ j → j < i + m → P j τ → P (j + 1) (f (τ.write 1 k j))) →
      P (i + m) (loopRun f k m i σ) := by
  intro m
  induction m with
  | zero => intro i σ h _; exact h
  | succ m ih =>
    intro i σ h hs
    have h1 := hs i σ le_rfl (by omega) h
    have := ih (i + 1) (f (σ.write 1 k i)) h1 fun j τ hj hjm hτ => hs j τ (by omega) (by omega) hτ
    rw [show i + 1 + m = i + (m + 1) by omega] at this
    exact this

namespace Bounded

variable {σ : State} (h : Bounded A Q base σ)
include h

theorem sys {g : ℕ → ℤ} (hg : ∀ j < 3, g j = σ.arrays 0 j) : Bounded A Q base (σ.sys g) :=
  ⟨fun j hj hjA i => by rw [State.sys_arrays_ne σ g (by omega)]; exact h.arrays j hj hjA i,
    h.memory, by rw [State.sys_arrays_zero, hg 0 (by omega), h.q],
    by rw [State.sys_arrays_zero, hg 1 (by omega), h.w],
    by rw [State.sys_arrays_zero, hg 2 (by omega), h.b]⟩

theorem write {j : ℕ} (hj : 1 ≤ j) (i : ℕ) {v : ℤ} (hv : |v| ≤ Q) :
    Bounded A Q base (σ.write j i v) := by
  refine ⟨fun j' hj' hj'A i' => ?_, h.memory, ?_, ?_, ?_⟩
  · rw [State.write_arrays]
    split_ifs
    · exact hv
    · exact h.arrays j' hj' hj'A i'
  all_goals rw [State.write_arrays_zero σ (by omega)]
  · exact h.q
  · exact h.w
  · exact h.b

theorem writeMemory (i : ℕ) {v : ℤ} (hv : |v| ≤ Q) : Bounded A Q base (σ.writeMemory i v) := by
  refine ⟨h.arrays, fun i' hi' => ?_, h.q, h.w, h.b⟩
  rw [State.writeMemory_memory]
  split_ifs
  · exact hv
  · exact h.memory i' hi'

end Bounded

theorem Command.exec_bounded (hQ : 1024 ≤ Q) (hb : 1 ≤ base) (hA : 3 ≤ A) (p : Command) :
    ∀ (δ : ℕ) (σ : State), p.wf A δ = true → Bounded A Q base σ →
      Bounded A Q base (p.exec Q base σ) := by
  induction p with
  | skip => intro δ σ _ h; exact h
  | assign k e =>
    intro δ σ hw h
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact h.write le_rfl k (Term.abs_val_le hQ hb hA h e hw.1.2)
  | put j i e =>
    intro δ σ hw h
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact h.write (by omega) _ (Term.abs_val_le hQ hb hA h e hw.1.1.2)
  | output i e =>
    intro δ σ hw h
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact h.writeMemory _ (Term.abs_val_le hQ hb hA h e hw.1.1.2)
  | seq a b iha ihb =>
    intro δ σ hw h
    simp only [Command.wf, Bool.and_eq_true] at hw
    exact ihb δ _ hw.2 (iha δ σ hw.1 h)
  | cond e a b iha ihb =>
    intro δ σ hw h
    simp only [Command.wf, Bool.and_eq_true] at hw
    show Bounded A Q base (if e.val Q base σ ≠ 0 then _ else _)
    split_ifs
    · exact iha δ σ hw.1.2 h
    · exact ihb δ σ hw.2 h
  | loop k e b ih =>
    intro δ σ hw h
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hv := Term.abs_val_le hQ hb hA h e hw.1.1.2
    have := loopRun_induction (b.exec Q base) k (fun _ τ => Bounded A Q base τ)
      (e.val Q base σ).toNat 0 σ h fun j τ _ hj hτ => by
        refine ih (δ + 1) _ hw.2 (hτ.write le_rfl k ?_)
        rw [abs_of_nonneg (Int.natCast_nonneg j)]
        rw [abs_le] at hv
        omega
    exact this

end B0180.Ram
