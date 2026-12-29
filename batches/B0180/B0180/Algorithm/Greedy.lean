module

public import B0180.Algorithm.Constants
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

def candCommand : Command :=
  .seq (.assign 26 (.var 36 * .var 40))
    (.seq (reachCommand 1)
      (.loop 42 inputSize (.put 4 (.var 42) ((1 - .get 2 (.var 42)) * (1 - .get 8 (.var 42))))))

def clearCommand : Command := .loop 42 inputSize (.seq (.put 5 (.var 42) 0) (.put 6 (.var 42) 0))

def markCommand : Command :=
  .loop 43 inputSize (.put 6 (.var 43)
    (.get 6 (.var 43) + .get 2 (.var 43) - .get 6 (.var 43) * .get 2 (.var 43)))

def chooseCommand : Command :=
  .seq (.put 7 (.var 42) 1)
    (.seq (.put 5 (.var 42) 1)
      (.seq (.assign 26 (.var 40)) (.seq (reachCommand 5) (.seq (.put 5 (.var 42) 0) markCommand))))

def greedyStep : Command :=
  .cond (.get 4 (.var 42) * (1 - .get 6 (.var 42))) chooseCommand (.put 7 (.var 42) 0)

def greedyCommand : Command := .seq candCommand (.seq clearCommand (.loop 42 inputSize greedyStep))

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)}

theorem defectFree_iff_not_reachSet {y : Fin n} {l : ℕ} : DefectFree s y l ↔ ¬
      ReachSet s (IsDefect s) l y := by
  constructor
  · rintro h ⟨z, hz, ℓ, hl, rfl⟩
    exact h ℓ hl hz
  · intro h ℓ hl hb
    exact h ⟨_, hb, ℓ, hl, rfl⟩

theorem wrap_small {v : ℤ} (hQ : 4 ≤ Q) (h : |v| ≤ 4) : wrap Q v = v :=
  wrap_of_abs_le (h.trans (by exact_mod_cast hQ))

theorem wrap_zero' (hQ : 4 ≤ Q) : wrap Q 0 = 0 := wrap_small hQ (by norm_num)

theorem wrap_one' (hQ : 4 ≤ Q) : wrap Q 1 = 1 := wrap_small hQ (by norm_num)

theorem wrap_two' (hQ : 4 ≤ Q) : wrap Q 2 = 2 := wrap_small hQ (by norm_num)

theorem isFlag_nor {a b : ℤ} {P R : Prop} (hQ : 4 ≤ Q) (ha : IsFlag a P) (hb : IsFlag b R) :
    IsFlag (wrap Q (wrap Q (1 - a) * wrap Q (1 - b))) (¬ P ∧ ¬ R) := by
  have h0 := wrap_zero' hQ
  have h1 := wrap_one' hQ
  by_cases hP : P <;> by_cases hR : R
  · rw [ha.1 hP, hb.1 hR, sub_self, h0, zero_mul, h0]
    exact isFlag_zero.congr ⟨False.elim, fun h => h.1 hP⟩
  · rw [ha.1 hP, hb.2 hR, sub_self, h0, zero_mul, h0]
    exact isFlag_zero.congr ⟨False.elim, fun h => h.1 hP⟩
  · rw [ha.2 hP, hb.1 hR, sub_self, sub_zero, h0, h1, mul_zero, h0]
    exact isFlag_zero.congr ⟨False.elim, fun h => h.2 hR⟩
  · rw [ha.2 hP, hb.2 hR, sub_zero, h1, one_mul, h1]
    exact isFlag_one.congr ⟨fun _ => ⟨hP, hR⟩, fun _ => trivial⟩

theorem isFlag_and_not {a b : ℤ} {P R : Prop} (hQ : 4 ≤ Q) (ha : IsFlag a P) (hb : IsFlag b R) :
    IsFlag (wrap Q (a * wrap Q (1 - b))) (P ∧ ¬ R) := by
  have h0 := wrap_zero' hQ
  have h1 := wrap_one' hQ
  by_cases hP : P <;> by_cases hR : R
  · rw [ha.1 hP, hb.1 hR, sub_self, h0, mul_zero, h0]
    exact isFlag_zero.congr ⟨False.elim, fun h => h.2 hR⟩
  · rw [ha.1 hP, hb.2 hR, sub_zero, h1, one_mul, h1]
    exact isFlag_one.congr ⟨fun _ => ⟨hP, hR⟩, fun _ => trivial⟩
  · rw [ha.2 hP, zero_mul, h0]
    exact isFlag_zero.congr ⟨False.elim, fun h => hP h.1⟩
  · rw [ha.2 hP, zero_mul, h0]
    exact isFlag_zero.congr ⟨False.elim, fun h => hP h.1⟩

theorem isFlag_or {a b : ℤ} {P R : Prop} (hQ : 4 ≤ Q) (ha : IsFlag a P) (hb : IsFlag b R) :
    IsFlag (wrap Q (wrap Q (a + b) - wrap Q (a * b))) (P ∨ R) := by
  have h0 := wrap_zero' hQ
  have h1 := wrap_one' hQ
  have h2 := wrap_two' hQ
  by_cases hP : P <;> by_cases hR : R
  · rw [ha.1 hP, hb.1 hR, one_mul, show (1 + 1 : ℤ) = 2 by norm_num, h2, h1,
      show (2 - 1 : ℤ) = 1 by norm_num, h1]
    exact isFlag_one.congr ⟨fun _ => Or.inl hP, fun _ => trivial⟩
  · rw [ha.1 hP, hb.2 hR, add_zero, mul_zero, h1, h0, sub_zero, h1]
    exact isFlag_one.congr ⟨fun _ => Or.inl hP, fun _ => trivial⟩
  · rw [ha.2 hP, hb.1 hR, zero_add, zero_mul, h1, h0, sub_zero, h1]
    exact isFlag_one.congr ⟨fun _ => Or.inr hR, fun _ => trivial⟩
  · rw [ha.2 hP, hb.2 hR, add_zero, mul_zero, h0, sub_zero, h0]
    exact isFlag_zero.congr ⟨False.elim, fun h => h.elim hP hR⟩

theorem sourceFlags_write_var {a k : ℕ} {S : Fin n → Prop} {σ : State} (h : SourceFlags a S σ)
    (v : ℤ) : SourceFlags a S (σ.write 1 k v) := fun z => by
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h z

theorem sourceFlags_write_other {a j i : ℕ} {S : Fin n → Prop} {σ : State}
    (h : SourceFlags a S σ) (hj : j ≠ a + 2) (v : ℤ) :
    SourceFlags a S (σ.write j i v) := fun z => by
  rw [State.write_arrays, ite_eq_right (fun h' => hj h'.1.symm)]
  exact h z

theorem sourceFlags_write_self {a : ℕ} {S S' : Fin n → Prop} {σ : State} (h : SourceFlags a S σ)
    (x : Fin n) {v : ℤ} (hv : IsFlag v (S' x)) (hS : ∀ z, z ≠ x → (S z ↔ S' z)) :
    SourceFlags a S' (σ.write (a + 2) x.1 v) := fun z => by
  rw [State.write_arrays]
  by_cases hz : z = x
  · subst hz
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact hv
  · rw [ite_eq_right (fun h' => hz (Fin.ext h'.2))]
    exact (h z).congr (hS z hz)

theorem reachCommand_writesArray (a : ℕ) {j : ℕ} (h2 : j ≠ 2) (h3 : j ≠ 3) :
    (reachCommand a).writesArray j = false := by
  simp [reachCommand, reachInit, reachSweep, reachCell, reachInner, Command.writesArray,
    Ne.symm h2, Ne.symm h3]

theorem reachCommand_writesVar (a : ℕ) {k : ℕ} (h : k < 20 ∨ 26 < k) :
    (reachCommand a).writesVar k = false := by
  have h20 : 20 ≠ k := by omega
  have h21 : 21 ≠ k := by omega
  have h22 : 22 ≠ k := by omega
  have h23 : 23 ≠ k := by omega
  have h24 : 24 ≠ k := by omega
  have h25 : 25 ≠ k := by omega
  simp [reachCommand, reachInit, reachSweep, reachCell, reachInner, Command.writesVar, h20, h21,
        h22,
    h23, h24, h25]

theorem reachCommand_writesOutput (a : ℕ) : (reachCommand a).writesOutput = false := by
  simp [reachCommand, reachInit, reachSweep, reachCell, reachInner, Command.writesOutput]

theorem BaseFrame.exec {p : Command} (h0 : p.writesArray 0 = false)
    (ho : p.writesOutput = false) {σ : State} (h : BaseFrame s σ) :
    BaseFrame s (p.exec Q base σ) := by
  have hm := Command.exec_memory_eq (Q := Q) (base := base) p ho σ
  have ha := Command.exec_array_eq (Q := Q) (base := base) p 0 h0 σ
  refine ⟨⟨by rw [hm]; exact h.1.dim, by rw [hm]; exact h.1.size, fun i x => by
    rw [hm]; exact h.1.perm i x⟩, fun i y => ?_⟩
  have e : (p.exec Q base σ).arrays 2 = σ.arrays 2 := ha
  rw [e]
  exact h.2 i y

theorem SourceFlags.exec {p : Command} {a : ℕ} {S : Fin n → Prop}
    (ha : p.writesArray a = false) {σ : State} (h : SourceFlags a S σ) :
    SourceFlags a S (p.exec Q base σ) := fun z => by
  rw [Command.exec_array_eq p a ha σ]
  exact h z

theorem var_exec {p : Command} {k : ℕ} (hk : p.writesVar k = false) {σ : State} {v : ℤ}
    (h : σ.arrays 1 k = v) : (p.exec Q base σ).arrays 1 k = v :=
  (Command.exec_var_eq p k hk σ).trans h

def GreedyFrame (s : Fin d → Equiv.Perm (Fin n)) (C : Fin n → Prop) (r : ℕ) (σ : State) :
    Prop :=
  (BaseFrame s σ ∧ SourceFlags 1 (IsDefect s) σ ∧ SourceFlags 8 C σ) ∧
    σ.arrays 1 36 = (aB d : ℤ) ∧ σ.arrays 1 40 = (r : ℤ)

theorem GreedyFrame.write_var {C : Fin n → Prop} {r k : ℕ} {σ : State}
    (h : GreedyFrame s C r σ) (h36 : k ≠ 36) (h40 : k ≠ 40) (v : ℤ) :
    GreedyFrame s C r (σ.write 1 k v) :=
  ⟨⟨h.1.1.write_var _ _, sourceFlags_write_var h.1.2.1 _, sourceFlags_write_var h.1.2.2 _⟩,
    (write_var_ne h36.symm v).trans h.2.1, (write_var_ne h40.symm v).trans h.2.2⟩

theorem GreedyFrame.write_array {C : Fin n → Prop} {r j i : ℕ} {σ : State}
    (h : GreedyFrame s C r σ) (hj2 : j ≠ 2) (hj3 : j ≠ 3) (hj10 : j ≠ 10) (hj1 : j ≠ 1)
    (v : ℤ) : GreedyFrame s C r (σ.write j i v) :=
  ⟨⟨h.1.1.write_array hj2 _ _, sourceFlags_write_other h.1.2.1 hj3 _,
    sourceFlags_write_other h.1.2.2 hj10 _⟩,
    by rw [State.write_arrays, ite_eq_right (fun h' => hj1 h'.1.symm)]; exact h.2.1,
    by rw [State.write_arrays, ite_eq_right (fun h' => hj1 h'.1.symm)]; exact h.2.2⟩

theorem GreedyFrame.reach {C : Fin n → Prop} {r a : ℕ} {σ : State} (h : GreedyFrame s C r σ) :
    GreedyFrame s C r ((reachCommand a).exec Q base σ) :=
  ⟨⟨h.1.1.exec (reachCommand_writesArray a (by decide) (by decide))
      (reachCommand_writesOutput a),
    h.1.2.1.exec (reachCommand_writesArray a (by decide) (by decide)),
    h.1.2.2.exec (reachCommand_writesArray a (by decide) (by decide))⟩,
    var_exec (reachCommand_writesVar a (by decide)) h.2.1,
    var_exec (reachCommand_writesVar a (by decide)) h.2.2⟩

theorem val_flag_get {σ : State} {j k y : ℕ} {P : Prop} (hk : σ.arrays 1 k = y) (hy : y < Q)
    (h : IsFlag (σ.arrays (j + 2) y) P) : IsFlag ((Term.get j (.var k)).val Q base σ) P := by
  rw [Term.val_get_nat j (Term.val_var_nat hk) hy]
  exact h

theorem triple_candCommand (hb : Sizes d n Q base) {C : Fin n → Prop} {r : ℕ}
    (hQ : aB d * r ≤ Q) (hQ4 : 4 ≤ Q) :
    Triple Q base candCommand (GreedyFrame s C r)
      (fun σ => GreedyFrame s C r σ ∧ SourceFlags 4 (fun y => DefectFree s y (aB d * r) ∧ ¬ C y) σ)
      (500 + n * 400 + aB d * r * (300 + n * (300 + d * 4000))) := by
  have hq := hb.q
  have s1 : Triple Q base (.assign 26 (.var 36 * .var 40)) (GreedyFrame s C r)
      (fun σ => GreedyFrame s C r σ ∧ σ.arrays 1 26 = ((aB d * r : ℕ) : ℤ)) 50 :=
    (Triple.assign fun σ h => ⟨h.write_var (by decide) (by decide) _, by
      rw [write_var_self, Term.val_mul_nat (Term.val_var_nat h.2.1) (Term.val_var_nat h.2.2)
        hQ]⟩).mono (fun _ h => h) (fun _ h => h) (by
          simp only [Term.toExpression_mul, Term.toExpression_var, Expression.length,
            length_wrapExpression]
          omega)
  have s2 : Triple Q base (reachCommand 1)
      (fun σ => GreedyFrame s C r σ ∧ σ.arrays 1 26 = ((aB d * r : ℕ) : ℤ))
      (fun σ => GreedyFrame s C r σ ∧ ReachTable s (IsDefect s) (aB d * r) σ)
      (200 + n * 100 + aB d * r * (300 + n * (300 + d * 4000))) := by
    intro σ ⟨hG, h26⟩
    obtain ⟨⟨hB, hN⟩, hc⟩ := triple_reachCommand (s := s) (S := IsDefect s) (l := aB d * r) hb
      (a := 1) (by decide) σ ⟨⟨hG.1.1, hG.1.2.1⟩, h26⟩
    exact ⟨⟨hG.reach, hN⟩, hc⟩
  have s3 := Triple.loop (Q := Q) (base := base) (k := 42) (e := inputSize) (N := n)
    (b := .put 4 (.var 42) ((1 - .get 2 (.var 42)) * (1 - .get 8 (.var 42)))) (T := 200)
    (P := fun σ => GreedyFrame s C r σ ∧ ReachTable s (IsDefect s) (aB d * r) σ)
    (I := fun y σ => (GreedyFrame s C r σ ∧ ReachTable s (IsDefect s) (aB d * r) σ) ∧
      ∀ y' : Fin n, y'.1 < y → IsFlag (σ.arrays 6 y'.1) (DefectFree s y' (aB d * r) ∧ ¬ C y'))
    (fun σ h => by rw [val_inputSize h.1.1.1.1 hb, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun y hy => by
      refine (Triple.put fun σ ⟨τ, ⟨⟨hG, hN⟩, hp⟩, hσ⟩ => ?_).mono (fun _ h => h)
        (fun _ h => h) (by
          simp only [Term.toExpression_mul, Term.toExpression_sub, Term.toExpression_var,
            Term.toExpression_get, Term.toExpression_ofNat, Expression.length,
            length_wrapExpression, length_systemCell]
          omega)
      subst hσ
      have h42 : (τ.write 1 42 y).arrays 1 42 = y := write_var_self _ _ _
      have hyQ : y < Q := by omega
      have f2 := val_flag_get (j := 2) (base := base) h42 hyQ
        (by rw [State.write_arrays, ite_eq_right (by omega)]; exact hN ⟨y, hy⟩)
      have f8 := val_flag_get (j := 8) (base := base) h42 hyQ
        (by rw [State.write_arrays, ite_eq_right (by omega)]; exact hG.1.2.2 ⟨y, hy⟩)
      have hv := isFlag_nor hQ4 f2 f8
      rw [Term.val_var, h42, emod_nat hyQ]
      refine ⟨⟨(hG.write_var (by decide) (by decide) _).write_array (by decide) (by decide)
        (by decide) (by decide) _, fun y' => ?_⟩, fun y' hy' => ?_⟩
      · rw [State.write_arrays, ite_eq_right (by omega), State.write_arrays,
          ite_eq_right (by omega)]
        exact hN y'
      · rw [State.write_arrays]
        by_cases hyy : y'.1 = y
        · rw [ite_eq_left ⟨rfl, hyy⟩]
          have e : y' = ⟨y, hy⟩ := Fin.ext hyy
          subst e
          simp only [Term.val_mul, Term.val_sub, Term.val_ofNat, Nat.cast_one]
          exact hv.congr (and_congr_left' defectFree_iff_not_reachSet.symm)
        · rw [ite_eq_right (fun h => hyy h.2), State.write_arrays, ite_eq_right (by omega)]
          exact hp y' (by omega)
  refine (s1.seq (s2.seq s3)).mono (fun _ h => h) (fun σ ⟨⟨hG, _⟩, hp⟩ =>
    ⟨hG, fun y' => hp y' y'.2⟩) ?_
  simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  nlinarith

end B0180.Ram
