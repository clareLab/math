module

public import B0180.Ram.CommandState
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {A M Q base : ℕ}

theorem BigStep.cast {s : Statement} {σ σ' : State} {k k' : ℕ} (h : BigStep A M base s σ k σ')
    (e : k = k') : BigStep A M base s σ k' σ' := e ▸ h

theorem BigStep.cast_state {s : Statement} {σ σ' σ'' : State} {k : ℕ}
    (h : BigStep A M base s σ k σ') (e : σ' = σ'') : BigStep A M base s σ k σ'' := e ▸ h

theorem bigStep_write {j : ℕ} {e₁ e₂ : Expression} {σ : State} {i v : ℤ}
    (h₁ : e₁.eval A M base σ = some i) (h₂ : e₂.eval A M base σ = some v)
    (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14) (hj : j < A) (hi : 0 ≤ i) (hiM : i ≤ M) :
    BigStep A M base (.write j e₁ e₂) σ (e₁.length + e₂.length + 6) (σ.write j i.toNat v) :=
  BigStep.write h₁ h₂ d₁ d₂ hj hi hiM

theorem bigStep_writeMemory {e₁ e₂ : Expression} {σ : State} {i v : ℤ}
    (h₁ : e₁.eval A M base σ = some i) (h₂ : e₂.eval A M base σ = some v)
    (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14) (hi : 0 ≤ i) (hb : i < base) :
    BigStep A M base (.writeMemory e₁ e₂) σ (e₁.length + e₂.length + 1)
      (σ.writeMemory i.toNat v) :=
  BigStep.writeMemory h₁ h₂ d₁ d₂ hi hb

theorem eval_const_nat {σ : State} {k : ℕ} (hk : k ≤ M) :
    (Expression.const (k : ℤ)).eval A M base σ = some (k : ℤ) := by
  simp only [Expression.eval, abs_of_nonneg (Int.natCast_nonneg k)]
  rw [ite_eq_left (by exact_mod_cast hk)]

theorem eval_systemCell {σ : State} {i : ℕ} (hA : 0 < A) (hi : i ≤ M) {v : ℤ}
    (hv : σ.arrays 0 i = v) (hvM : |v| ≤ M) : (systemCell i).eval A M base σ = some v := by
  rw [Expression.eval_of_safe _ (safe_systemCell hA hi (by rw [hv]; exact hvM)),
    value_systemCell, hv]

section Compilation

variable (hp : Params A M Q base)
include hp

theorem params_m : 1024 ≤ M ∧ (Q : ℤ) + 1 ≤ M := by
  have h := hp.m
  have hq := hp.q
  constructor
  · nlinarith
  · have : Q + 1 ≤ M := by nlinarith
    exact_mod_cast this

theorem index_mod {σ : State} (hσ : Bounded A Q base σ) {i : Term} (hi : i.wf A = true) :
    (Expression.op .mod i.toExpression (systemCell 0)).eval A M base σ =
      some (i.val Q base σ % Q) ∧ 0 ≤ i.val Q base σ % Q ∧ i.val Q base σ % Q ≤ M := by
  obtain ⟨si, vi⟩ := Term.correct hp hσ i hi
  obtain ⟨sq, vq⟩ := safe_cell_q hp hσ
  obtain ⟨h1, -, -, -, h5⟩ := params_facts hp
  have hQ0 : (0 : ℤ) < Q := by omega
  have hm0 := Int.emod_nonneg (i.val Q base σ) hQ0.ne'
  have hm1 := Int.emod_lt_of_pos (i.val Q base σ) hQ0
  obtain ⟨s1, v1⟩ := safe_op (o := .mod) si sq (v := i.val Q base σ % Q)
    (by rw [vi, vq]; simp [Operation.eval]; omega)
    (by rw [abs_of_nonneg hm0]; omega)
  exact ⟨by rw [Expression.eval_of_safe _ s1, v1], hm0, by omega⟩

theorem index_mod_base {σ : State} (hσ : Bounded A Q base σ) {i : Term} (hi : i.wf A = true) :
    (Expression.op .mod i.toExpression (systemCell 2)).eval A M base σ =
      some (i.val Q base σ % base) ∧ 0 ≤ i.val Q base σ % base ∧
        i.val Q base σ % base < base := by
  obtain ⟨si, vi⟩ := Term.correct hp hσ i hi
  obtain ⟨sb, vb⟩ := safe_cell_b hp hσ
  obtain ⟨h1, -, -, -, h5⟩ := params_facts hp
  have hb0 : (0 : ℤ) < base := by have := hp.b; omega
  have hbq : (base : ℤ) ≤ Q := by exact_mod_cast hp.bq
  have hm0 := Int.emod_nonneg (i.val Q base σ) hb0.ne'
  have hm1 := Int.emod_lt_of_pos (i.val Q base σ) hb0
  obtain ⟨s1, v1⟩ := safe_op (o := .mod) si sb (v := i.val Q base σ % base)
    (by rw [vi, vb]; simp [Operation.eval]; omega)
    (by rw [abs_of_nonneg hm0]; omega)
  exact ⟨by rw [Expression.eval_of_safe _ s1, v1], hm0, hm1⟩

omit hp in
theorem of_exact {p : Command} {δ : ℕ} {σ : State}
    (h : BigStep A M base (p.toStatement δ) σ (p.cost Q base σ) (p.exec Q base σ)) :
    ∃ g : ℕ → ℤ, (∀ i < 3 + 2 * δ, g i = σ.arrays 0 i) ∧
      BigStep A M base (p.toStatement δ) σ (p.cost Q base σ) ((p.exec Q base σ).sys g) :=
  ⟨σ.arrays 0, fun _ _ => rfl, by
    rw [← Command.exec_arrays_zero p σ, State.sys_self]
    exact h⟩

theorem eval_lt_cells {τ : State} {g : ℕ → ℤ} {a b : ℕ} {x y : ℤ} (ha : a ≤ M) (hb : b ≤ M)
    (hx : g a = x) (hy : g b = y) (hxM : |x| ≤ M) (hyM : |y| ≤ M) :
    (Expression.op .lt (systemCell a) (systemCell b)).eval A M base (τ.sys g) =
      some (if x < y then 1 else 0) := by
  have hA : 0 < A := by have := hp.a; omega
  have sa := safe_systemCell (A := A) (M := M) (base := base) (σ := τ.sys g) hA ha
    (by rw [State.sys_arrays_zero, hx]; exact hxM)
  have sb := safe_systemCell (A := A) (M := M) (base := base) (σ := τ.sys g) hA hb
    (by rw [State.sys_arrays_zero, hy]; exact hyM)
  obtain ⟨s, v⟩ := safe_op (o := .lt) sa sb (v := if x < y then 1 else 0)
    (by rw [value_systemCell, value_systemCell, State.sys_arrays_zero, hx, hy]; rfl)
    ((abs_ite_le (Q := M) _ (by have := (params_m hp).1; omega)))
  rw [Expression.eval_of_safe _ s, v]

theorem eval_succ_cell {τ : State} {g : ℕ → ℤ} {a : ℕ} {x : ℤ} (ha : a ≤ M) (hx : g a = x)
    (hxM : |x| + 1 ≤ M) :
    (Expression.op .add (systemCell a) (.const 1)).eval A M base (τ.sys g) = some (x + 1) := by
  have hA : 0 < A := by have := hp.a; omega
  have sa := safe_systemCell (A := A) (M := M) (base := base) (σ := τ.sys g) hA ha
    (by rw [State.sys_arrays_zero, hx]; omega)
  have s1 : (Expression.const 1).Safe A M base (τ.sys g) := by
    simp only [Expression.Safe, abs_one]
    have := (params_m hp).1
    omega
  obtain ⟨s, v⟩ := safe_op (o := .add) sa s1 (v := x + 1)
    (by rw [value_systemCell, State.sys_arrays_zero, hx]; rfl)
    (by have := abs_add_le x 1; rw [abs_one] at this; omega)
  rw [Expression.eval_of_safe _ s, v]

theorem loop_correct {k δ : ℕ} {b : Command} (hk : k ≤ 1024) (hδ : 4 + 2 * δ ≤ 1024)
    (hb : b.wf A (δ + 1) = true)
    (ih : ∀ σ, Bounded A Q base σ → ∃ g : ℕ → ℤ, (∀ i < 3 + 2 * (δ + 1), g i = σ.arrays 0 i) ∧
      BigStep A M base (b.toStatement (δ + 1)) σ (b.cost Q base σ) ((b.exec Q base σ).sys g))
    {ve : ℤ} (hve : |ve| ≤ Q) :
    ∀ m i (τ : State) (g : ℕ → ℤ), i + m = ve.toNat → Bounded A Q base τ →
      g (3 + 2 * δ) = ve → g (4 + 2 * δ) = i → (∀ j < 3, g j = τ.arrays 0 j) →
      ∃ g' : ℕ → ℤ, (∀ j < 3 + 2 * δ, g' j = g j) ∧
        BigStep A M base (.loop (.op .lt (systemCell (4 + 2 * δ)) (systemCell (3 + 2 * δ)))
          (.seq (.write 1 (.const (k : ℤ)) (systemCell (4 + 2 * δ)))
            (.seq (b.toStatement (δ + 1))
              (.write 0 (.const ((4 + 2 * δ : ℕ) : ℤ))
                (.op .add (systemCell (4 + 2 * δ)) (.const 1))))))
          (τ.sys g) (loopCost (b.exec Q base) (b.cost Q base) k m i τ + 17)
          ((loopRun (b.exec Q base) k m i τ).sys g') := by
  obtain ⟨hM, hQM⟩ := params_m hp
  have hA : 0 < A := by have := hp.a; omega
  have hA1 : 1 < A := by have := hp.a; omega
  rw [abs_le] at hve
  intro m
  induction m with
  | zero =>
    intro i τ g hm hτ hb' hc h3
    refine ⟨g, fun _ _ => rfl, ?_⟩
    have he := eval_lt_cells hp (τ := τ) (by omega) (by omega) hc hb'
      (by rw [abs_of_nonneg (Int.natCast_nonneg i)]; omega) (by rw [abs_le]; omega)
    rw [ite_eq_right (by omega)] at he
    exact (BigStep.loopExit he (by simp [Expression.depth, systemCell])).cast
      (by simp [loopCost, Expression.length, systemCell])
  | succ m ihm =>
    intro i τ g hm hτ hb' hc h3
    have hil : (i : ℤ) < ve := by omega
    have he := eval_lt_cells hp (τ := τ) (by omega) (by omega) hc hb'
      (by rw [abs_of_nonneg (Int.natCast_nonneg i)]; omega) (by rw [abs_le]; omega)
    rw [ite_eq_left hil] at he
    have hiQ : |(i : ℤ)| ≤ Q := by rw [abs_of_nonneg (Int.natCast_nonneg i)]; omega
    have s1 : BigStep A M base (.write 1 (.const (k : ℤ)) (systemCell (4 + 2 * δ))) (τ.sys g) 14
        ((τ.write 1 k i).sys g) := by
      have := bigStep_write (j := 1) (eval_const_nat (A := A) (base := base) (σ := τ.sys g)
        (show k ≤ M by omega)) (eval_systemCell (σ := τ.sys g) (i := 4 + 2 * δ)
          (v := (i : ℤ)) hA (by omega)
          (by rw [State.sys_arrays_zero, hc]) (show |(i : ℤ)| ≤ M by
            rw [abs_of_nonneg (Int.natCast_nonneg i)]; omega))
        (by simp [Expression.depth]) (by simp [Expression.depth, systemCell]) hA1
        (Int.natCast_nonneg k) (by exact_mod_cast (show k ≤ M by omega))
      rw [Int.toNat_natCast, State.write_sys τ g one_ne_zero] at this
      exact this.cast (by simp [Expression.length, systemCell])
    have hτ1 : Bounded A Q base (τ.write 1 k i) := hτ.write le_rfl k hiQ
    have h31 : ∀ j < 3, g j = (τ.write 1 k i).arrays 0 j := by
      intro j hj
      rw [State.write_arrays_zero τ one_ne_zero, h3 j hj]
    obtain ⟨g2, hg2, s2⟩ := ih _ (hτ1.sys h31)
    rw [Command.exec_sys, Command.cost_sys, State.sys_sys] at s2
    have hg2c : g2 (4 + 2 * δ) = i := by
      rw [hg2 _ (by omega), State.sys_arrays_zero, hc]
    have hg2b : g2 (3 + 2 * δ) = ve := by
      rw [hg2 _ (by omega), State.sys_arrays_zero, hb']
    have s3 : BigStep A M base
        (.write 0 (.const ((4 + 2 * δ : ℕ) : ℤ)) (.op .add (systemCell (4 + 2 * δ)) (.const 1)))
        ((b.exec Q base (τ.write 1 k i)).sys g2) 16
        ((b.exec Q base (τ.write 1 k i)).sys
          (Function.update g2 (4 + 2 * δ) ((i : ℤ) + 1))) := by
      have := bigStep_write (j := 0)
        (eval_const_nat (A := A) (base := base) (σ := (b.exec Q base (τ.write 1 k i)).sys g2)
        (show 4 + 2 * δ ≤ M by omega))
        (eval_succ_cell hp (τ := b.exec Q base (τ.write 1 k i)) (a := 4 + 2 * δ) (by omega)
          hg2c (by rw [abs_of_nonneg (Int.natCast_nonneg i)]; omega))
        (by simp [Expression.depth]) (by simp [Expression.depth, systemCell]) hA
        (Int.natCast_nonneg _) (by exact_mod_cast (show 4 + 2 * δ ≤ M by omega))
      rw [Int.toNat_natCast, State.write_zero_sys] at this
      exact this.cast (by simp [Expression.length, systemCell])
    have hτ' : Bounded A Q base (b.exec Q base (τ.write 1 k i)) :=
      Command.exec_bounded hp.q hp.b hp.a b (δ + 1) _ hb hτ1
    obtain ⟨g', hg', s4⟩ := ihm (i + 1) (b.exec Q base (τ.write 1 k i))
      (Function.update g2 (4 + 2 * δ) ((i : ℤ) + 1))
      (by omega) hτ' (by rw [Function.update_of_ne (by omega), hg2b])
      (by rw [Function.update_self, Nat.cast_succ])
      (fun j hj => by
        rw [Function.update_of_ne (by omega), hg2 j (by omega), State.sys_arrays_zero, h3 j hj,
          Command.exec_arrays_zero, State.write_arrays_zero τ one_ne_zero])
    refine ⟨g', fun j hj => by
      rw [hg' j hj, Function.update_of_ne (by omega), hg2 j (by omega), State.sys_arrays_zero],
      ?_⟩
    have := BigStep.loopStep he one_ne_zero (by simp [Expression.depth, systemCell])
      (BigStep.seq s1 (BigStep.seq s2 s3)) s4
    refine this.cast ?_
    simp only [loopCost, Expression.length, systemCell]
    omega

theorem Command.correct : ∀ (p : Command) (δ : ℕ) (σ : State), p.wf A δ = true →
    Bounded A Q base σ → ∃ g : ℕ → ℤ, (∀ i < 3 + 2 * δ, g i = σ.arrays 0 i) ∧
      BigStep A M base (p.toStatement δ) σ (p.cost Q base σ) ((p.exec Q base σ).sys g) := by
  obtain ⟨hM, hQM⟩ := params_m hp
  have hA : 0 < A := by have := hp.a; omega
  have hA1 : 1 < A := by have := hp.a; omega
  intro p
  induction p with
  | skip =>
    intro δ σ _ _
    exact of_exact (BigStep.skip σ)
  | assign k e =>
    intro δ σ hw hσ
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hk, he⟩, hd⟩ := hw
    refine of_exact ?_
    have := bigStep_write (j := 1) (eval_const_nat (A := A) (base := base) (σ := σ)
      (show k ≤ M by omega)) (Term.eval_eq hp hσ e he) (by simp [Expression.depth]) hd hA1
      (Int.natCast_nonneg k) (by exact_mod_cast (show k ≤ M by omega))
    rw [Int.toNat_natCast] at this
    refine this.cast ?_
    simp only [Command.cost, Expression.length]
    omega
  | put j i e =>
    intro δ σ hw hσ
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hj, hi⟩, he⟩, hdi⟩, hde⟩ := hw
    refine of_exact ?_
    obtain ⟨ei, h0, hiM⟩ := index_mod hp hσ hi
    have := bigStep_write (j := j + 2) ei (Term.eval_eq hp hσ e he)
      (by simp only [Expression.depth, systemCell]; omega) hde hj h0 hiM
    refine this.cast ?_
    simp only [Command.cost, Expression.length, systemCell]
    omega
  | output i e =>
    intro δ σ hw hσ
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hi, he⟩, hdi⟩, hde⟩ := hw
    refine of_exact ?_
    obtain ⟨ei, h0, hib⟩ := index_mod_base hp hσ hi
    have := bigStep_writeMemory ei (Term.eval_eq hp hσ e he)
      (by simp only [Expression.depth, systemCell]; omega) hde h0 hib
    refine this.cast ?_
    simp only [Command.cost, Expression.length, systemCell]
    omega
  | seq a b iha ihb =>
    intro δ σ hw hσ
    simp only [Command.wf, Bool.and_eq_true] at hw
    obtain ⟨g1, hg1, s1⟩ := iha δ σ hw.1 hσ
    have hσ1 : Bounded A Q base ((a.exec Q base σ).sys g1) :=
      (Command.exec_bounded hp.q hp.b hp.a a δ σ hw.1 hσ).sys fun j hj => by
        rw [hg1 j (by omega), Command.exec_arrays_zero]
    obtain ⟨g2, hg2, s2⟩ := ihb δ _ hw.2 hσ1
    rw [Command.exec_sys, Command.cost_sys, State.sys_sys] at s2
    refine ⟨g2, fun i hi => by rw [hg2 i hi, State.sys_arrays_zero, hg1 i hi], ?_⟩
    exact BigStep.seq s1 s2
  | cond e a b iha ihb =>
    intro δ σ hw hσ
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨he, hde⟩, ha⟩, hb⟩ := hw
    have ee := Term.eval_eq hp hσ e he
    by_cases hv : e.val Q base σ = 0
    · obtain ⟨g, hg, s⟩ := ihb δ σ hb hσ
      refine ⟨g, hg, ?_⟩
      have := BigStep.iteFalse (s₁ := a.toStatement δ) (by rw [ee, hv]) (by omega) s
      refine (this.cast_state ?_).cast ?_
      · rw [show (Command.cond e a b).exec Q base σ = b.exec Q base σ from
          ite_eq_right (not_not.2 hv)]
      · rw [show (Command.cond e a b).cost Q base σ =
          e.toExpression.length + 2 + b.cost Q base σ from ite_eq_right (not_not.2 hv)]
        omega
    · obtain ⟨g, hg, s⟩ := iha δ σ ha hσ
      refine ⟨g, hg, ?_⟩
      have := BigStep.iteTrue (s₂ := b.toStatement δ) ee hv (by omega) s
      refine (this.cast_state ?_).cast ?_
      · rw [show (Command.cond e a b).exec Q base σ = a.exec Q base σ from ite_eq_left hv]
      · rw [show (Command.cond e a b).cost Q base σ =
          e.toExpression.length + 1 + a.cost Q base σ from ite_eq_left hv]
  | loop k e b ih =>
    intro δ σ hw hσ
    simp only [Command.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hk, hδ⟩, he⟩, hde⟩, hb⟩ := hw
    have hve := Term.abs_val_le hp.q hp.b hp.a hσ e he
    have s1 := bigStep_write (j := 0) (eval_const_nat (A := A) (base := base) (σ := σ)
      (show 3 + 2 * δ ≤ M by omega)) (Term.eval_eq hp hσ e he) (by simp [Expression.depth]) hde
      hA
      (Int.natCast_nonneg _) (by exact_mod_cast (show 3 + 2 * δ ≤ M by omega))
    rw [Int.toNat_natCast, State.write_zero_eq] at s1
    obtain ⟨g0, hg0⟩ : ∃ g0 : ℕ → ℤ,
        g0 = Function.update (σ.arrays 0) (3 + 2 * δ) (e.val Q base σ) := ⟨_, rfl⟩
    rw [← hg0] at s1
    have s2 := bigStep_write (j := 0) (eval_const_nat (A := A) (base := base) (σ := σ.sys g0)
      (show 4 + 2 * δ ≤ M by omega)) (eval_const (A := A) (M := M) (base := base)
        (σ := σ.sys g0) (v := 0) (by simp)) (by simp [Expression.depth])
        (by simp [Expression.depth]) hA
      (Int.natCast_nonneg _) (by exact_mod_cast (show 4 + 2 * δ ≤ M by omega))
    rw [Int.toNat_natCast, State.write_zero_sys] at s2
    obtain ⟨g', hg', s3⟩ := loop_correct hp hk hδ hb (fun σ' hσ' => ih (δ + 1) σ' hb hσ') hve
      (e.val Q base σ).toNat 0 σ (Function.update g0 (4 + 2 * δ) 0) (by omega) hσ
      (by rw [Function.update_of_ne (by omega), hg0, Function.update_self])
      (by rw [Function.update_self, Nat.cast_zero])
      (fun j hj => by rw [Function.update_of_ne (by omega), hg0, Function.update_of_ne (by omega)])
    refine ⟨g', fun j hj => by
      rw [hg' j (by omega), Function.update_of_ne (by omega), hg0,
        Function.update_of_ne (by omega)], ?_⟩
    have := BigStep.seq s1 (BigStep.seq s2 s3)
    refine this.cast ?_
    simp only [Command.cost, Expression.length]
    omega

end Compilation

end B0180.Ram
