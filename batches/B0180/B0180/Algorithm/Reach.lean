module

public import B0180.Algorithm.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)}

theorem wordPerm_singleton (p : Fin d × Bool) : wordPerm s [p] = letter s p := by
  simp [wordPerm]

theorem reach_zero_iff {y z : Fin n} : Reach s y z 0 ↔ y = z := by
  constructor
  · rintro ⟨ℓ, hl, he⟩
    have : ℓ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact he
  · rintro rfl
    exact reach_refl s y 0

theorem reach_succ_iff {y z : Fin n} {m : ℕ} :
    Reach s y z (m + 1) ↔
      Reach s y z m ∨ ∃ k : Fin d, ∃ b : Bool, Reach s (letter s (k, b) y) z m := by
  constructor
  · rintro ⟨ℓ, hl, he⟩
    by_cases hlm : ℓ.length ≤ m
    · exact Or.inl ⟨ℓ, hlm, he⟩
    · rcases List.eq_nil_or_concat ℓ with h | ⟨ℓ', p, rfl⟩
      · subst h
        simp at hlm
      · rw [List.concat_eq_append] at hl he
        refine Or.inr ⟨p.1, p.2, ℓ', ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton] at hl
          omega
        · rw [wordPerm_append_apply, wordPerm_singleton] at he
          exact he
  · rintro (h | ⟨k, b, ℓ', hl, he⟩)
    · exact h.mono s (Nat.le_succ m)
    · refine ⟨ℓ' ++ [(k, b)], by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [wordPerm_append_apply, wordPerm_singleton]
      exact he

def ReachSet (s : Fin d → Equiv.Perm (Fin n)) (S : Fin n → Prop) (m : ℕ) (y : Fin n) : Prop :=
  ∃ z, S z ∧ Reach s y z m

theorem reachSet_zero_iff {S : Fin n → Prop} {y : Fin n} : ReachSet s S 0 y ↔ S y := by
  constructor
  · rintro ⟨z, hz, hn⟩
    rwa [reach_zero_iff.1 hn]
  · intro h
    exact ⟨y, h, reach_refl s y 0⟩

theorem reachSet_succ_iff {S : Fin n → Prop} {m : ℕ} {y : Fin n} :
    ReachSet s S (m + 1) y ↔
      ReachSet s S m y ∨ ∃ k : Fin d, ∃ b : Bool, ReachSet s S m (letter s (k, b) y) := by
  constructor
  · rintro ⟨z, hz, hn⟩
    rcases reach_succ_iff.1 hn with h | ⟨k, b, h⟩
    · exact Or.inl ⟨z, hz, h⟩
    · exact Or.inr ⟨k, b, z, hz, h⟩
  · rintro (⟨z, hz, h⟩ | ⟨k, b, z, hz, h⟩)
    · exact ⟨z, hz, reach_succ_iff.2 (Or.inl h)⟩
    · exact ⟨z, hz, reach_succ_iff.2 (Or.inr ⟨k, b, h⟩)⟩

def reachInner : Command :=
  .cond (.eq (.get 2 (letterTerm (.var 22) (.var 23) (.var 21))) 0) .skip (.assign 25 1)

def reachCell : Command :=
  .seq (.assign 25 (.get 2 (.var 21))) (.loop 22 inputDim (.loop 23 2 reachInner))

def reachSweep : Command :=
  .seq (.loop 21 inputSize (.seq reachCell (.put 3 (.var 21) (.var 25))))
    (.loop 21 inputSize (.put 2 (.var 21) (.get 3 (.var 21))))

def reachInit (a : ℕ) : Command := .loop 20 inputSize (.put 2 (.var 20) (.get a (.var 20)))

def reachCommand (a : ℕ) : Command := .seq (reachInit a) (.loop 24 (.var 26) reachSweep)

def ReachTable (s : Fin d → Equiv.Perm (Fin n)) (S : Fin n → Prop) (m : ℕ) (σ : State) : Prop :=
  ∀ y : Fin n, IsFlag (σ.arrays 4 y.1) (ReachSet s S m y)

theorem reachTable_write_var {S : Fin n → Prop} {m k : ℕ} {σ : State}
    (h : ReachTable s S m σ) (v : ℤ) : ReachTable s S m (σ.write 1 k v) := fun y => by
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h y

def CellFrame (s : Fin d → Equiv.Perm (Fin n)) (S : Fin n → Prop) (m y : ℕ) (σ : State) : Prop :=
  (Input s σ ∧ InverseTable s σ) ∧ ReachTable s S m σ ∧ σ.arrays 1 21 = y

theorem CellFrame.write {S : Fin n → Prop} {m y k : ℕ} {σ : State} (h : CellFrame s S m y σ)
    (hk : k ≠ 21) (v : ℤ) : CellFrame s S m y (σ.write 1 k v) :=
  ⟨⟨h.1.1.write _ _ _, inverseTable_write_var h.1.2 _ _⟩, reachTable_write_var h.2.1 _,
    (write_var_ne hk.symm v).trans h.2.2⟩

theorem flag_value {v : ℤ} {P : Prop} (h : IsFlag v P) : v = 0 ∨ v = 1 := by
  by_cases hp : P
  · exact Or.inr (h.1 hp)
  · exact Or.inl (h.2 hp)

theorem triple_reachInner (hb : Sizes d n Q base) {S : Fin n → Prop} {m y k β : ℕ} (hy : y < n)
    (hk : k < d) (hβ : β < 2) (B : Prop) :
    Triple Q base reachInner
      (fun σ => (CellFrame s S m y σ ∧ σ.arrays 1 22 = k) ∧ σ.arrays 1 23 = β ∧
        IsFlag (σ.arrays 1 25) B)
      (fun σ => (CellFrame s S m y σ ∧ σ.arrays 1 22 = k) ∧ IsFlag (σ.arrays 1 25)
        (B ∨ ReachSet s S m (letter s (⟨k, hk⟩, decide (β = 1)) ⟨y, hy⟩))) 1000 := by
  intro σ ⟨⟨hF, h22⟩, h23, hfl⟩
  have hq := hb.q
  have hl := val_letterTerm (σ := σ) hF.1.1 hF.1.2 hb (Term.val_var_nat h22)
    (Term.val_var_nat h23) (Term.val_var_nat hF.2.2) hk hβ hy
  set z := letter s (⟨k, hk⟩, decide (β = 1)) ⟨y, hy⟩ with hz
  have hget : (Term.get 2 (letterTerm (.var 22) (.var 23) (.var 21))).val Q base σ =
      σ.arrays 4 z.1 := Term.val_get_nat 2 hl (by have := z.2; omega)
  have hflz := hF.2.1 z
  refine ⟨?_, ?_⟩
  · rw [reachInner, Command.exec_cond, Term.val_eq, hget, Term.val_ofNat, Nat.cast_zero]
    by_cases hn : ReachSet s S m z
    · have h1 : σ.arrays 4 z.1 = 1 := hflz.1 hn
      rw [ite_eq_right (show ¬ (σ.arrays 4 z.1 = 0) by rw [h1]; exact one_ne_zero),
        ite_eq_right (not_not.2 rfl : ¬ ((0 : ℤ) ≠ 0)), Command.exec_assign]
      refine ⟨⟨hF.write (by decide) _, (write_var_ne (by decide) _).trans h22⟩, ?_⟩
      rw [write_var_self]
      exact isFlag_set_or hn
    · have h0 : σ.arrays 4 z.1 = 0 := hflz.2 hn
      rw [ite_eq_left h0, ite_eq_left (one_ne_zero : (1 : ℤ) ≠ 0), Command.exec_skip]
      exact ⟨⟨hF, h22⟩, isFlag_keep_or hfl hn⟩
  · rw [reachInner, Command.cost_cond]
    simp only [Command.cost, letterTerm, inputPerm, inputSize, Term.toExpression_add,
      Term.toExpression_mul, Term.toExpression_sub, Term.toExpression_eq, Term.toExpression_var,
      Term.toExpression_input, Term.toExpression_get, Term.toExpression_ofNat, Expression.length,
      length_wrapExpression, length_systemCell]
    split_ifs <;> omega

theorem triple_reachLetters (hb : Sizes d n Q base) {S : Fin n → Prop} {m y k : ℕ} (hy : y < n)
    (hk : k < d) (A : Prop) :
    Triple Q base (.loop 23 2 reachInner)
      (fun σ => (CellFrame s S m y σ ∧ σ.arrays 1 22 = k) ∧ IsFlag (σ.arrays 1 25) A)
      (fun σ => (CellFrame s S m y σ ∧ σ.arrays 1 22 = k) ∧ IsFlag (σ.arrays 1 25)
        (A ∨ ∃ i < 2, ∃ hk' : k < d, ReachSet s S m (letter s (⟨k, hk'⟩, decide (i = 1)) ⟨y, hy⟩)))
      3000 :=
  (Triple.loop_flag (by decide) (fun σ _ => val_two_toNat σ)
    (fun σ i ⟨hF, h22⟩ => ⟨hF.write (by decide) _, (write_var_ne (by decide) _).trans h22⟩)
    fun i hi B => (triple_reachInner hb hy hk hi B).mono (fun _ h => h)
      (fun σ ⟨hF, hfl⟩ => ⟨hF, hfl.congr (or_congr_right ⟨fun h => ⟨hk, h⟩, fun ⟨_, h⟩ => h⟩)⟩)
      le_rfl).mono (fun _ h => h) (fun _ h => h) (by simp [Expression.length])

theorem reachSet_succ_iff' {S : Fin n → Prop} {m y : ℕ} (hy : y < n) :
    (ReachSet s S m ⟨y, hy⟩ ∨ ∃ k < d, ∃ i < 2, ∃ hk : k < d,
      ReachSet s S m (letter s (⟨k, hk⟩, decide (i = 1)) ⟨y, hy⟩)) ↔
      ReachSet s S (m + 1) ⟨y, hy⟩ := by
  rw [reachSet_succ_iff]
  refine or_congr_right ⟨fun ⟨k, hk, i, hi, hk', h⟩ => ⟨⟨k, hk'⟩, _, h⟩, fun ⟨k, b, h⟩ => ?_⟩
  refine ⟨k.1, k.2, if b then 1 else 0, by split_ifs <;> omega, k.2, ?_⟩
  have e : decide ((if b then 1 else 0 : ℕ) = 1) = b := by cases b <;> rfl
  rw [e]
  exact h

theorem triple_reachCell (hb : Sizes d n Q base) {S : Fin n → Prop} {m y : ℕ} (hy : y < n) :
    Triple Q base reachCell (CellFrame s S m y)
      (fun σ => CellFrame s S m y σ ∧ IsFlag (σ.arrays 1 25) (ReachSet s S (m + 1) ⟨y, hy⟩))
      (100 + d * 4000) := by
  have hq := hb.q
  have h1 : Triple Q base (.assign 25 (.get 2 (.var 21))) (CellFrame s S m y)
      (fun σ => CellFrame s S m y σ ∧ IsFlag (σ.arrays 1 25) (ReachSet s S m ⟨y, hy⟩)) 28 :=
    (Triple.assign fun σ hF => ⟨hF.write (by decide) _, by
      rw [write_var_self, Term.val_get_nat 2 (Term.val_var_nat hF.2.2) (by omega)]
      exact hF.2.1 ⟨y, hy⟩⟩).mono (fun _ h => h) (fun _ h => h) (by
        simp [Expression.length])
  have h2 := Triple.loop_flag (Q := Q) (base := base) (b := .loop 23 2 reachInner) (k := 22)
    (f := 25) (e := inputDim) (N := d) (F := CellFrame s S m y) (T := 3000)
    (A := ReachSet s S m ⟨y, hy⟩) (by decide)
    (fun σ hF => by rw [val_inputDim hF.1.1 hb, Int.toNat_natCast])
    (fun σ i hF => hF.write (by decide) _)
    fun k hk B => (triple_reachLetters hb hy hk B).mono (fun σ ⟨hF, h22, hfl⟩ => ⟨⟨hF, h22⟩, hfl⟩)
      (fun σ ⟨⟨hF, _⟩, hfl⟩ => ⟨hF, hfl⟩) le_rfl
  refine (h1.seq h2).mono (fun _ h => h) (fun σ ⟨hF, hfl⟩ => ⟨hF, hfl.congr
    (reachSet_succ_iff' hy)⟩) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

def BaseFrame (s : Fin d → Equiv.Perm (Fin n)) (σ : State) : Prop := Input s σ ∧ InverseTable s σ

theorem BaseFrame.write_var {σ : State} (h : BaseFrame s σ) (k : ℕ) (v : ℤ) :
    BaseFrame s (σ.write 1 k v) := ⟨h.1.write _ _ _, inverseTable_write_var h.2 _ _⟩

theorem BaseFrame.write_array {σ : State} (h : BaseFrame s σ) {j : ℕ} (hj : j ≠ 2) (i : ℕ)
    (v : ℤ) : BaseFrame s (σ.write j i v) := by
  refine ⟨h.1.write _ _ _, fun i' y => ?_⟩
  rw [State.write_arrays, ite_eq_right (fun h' => hj h'.1.symm)]
  exact h.2 i' y

theorem reachCell_writesArray : reachCell.writesArray 3 = false := by decide

theorem triple_reachFirst (hb : Sizes d n Q base) {S : Fin n → Prop} {m : ℕ} :
    Triple Q base (.loop 21 inputSize (.seq reachCell (.put 3 (.var 21) (.var 25))))
      (fun σ => BaseFrame s σ ∧ ReachTable s S m σ)
      (fun σ => (BaseFrame s σ ∧ ReachTable s S m σ) ∧
        ∀ y : Fin n, IsFlag (σ.arrays 5 y.1) (ReachSet s S (m + 1) y))
      (100 + n * (200 + d * 4000)) := by
  have hq := hb.q
  refine (Triple.loop (N := n) (T := 128 + d * 4000) (I := fun y σ =>
      (BaseFrame s σ ∧ ReachTable s S m σ) ∧
        ∀ y' : Fin n, y'.1 < y → IsFlag (σ.arrays 5 y'.1) (ReachSet s S (m + 1) y'))
    (fun σ h => by rw [val_inputSize h.1.1 hb, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun y hy => ?_).mono
    (fun _ h => h) (fun σ ⟨h, hp⟩ => ⟨h, fun y' => hp y' y'.2⟩) (by
      simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      nlinarith)
  have hc := (triple_reachCell (s := s) (S := S) (m := m) hb hy).frame
    (F := fun σ => ∀ y' : Fin n, y'.1 < y → IsFlag (σ.arrays 5 y'.1) (ReachSet s S (m + 1) y'))
    fun σ hp y' hy' => by
      have e : (reachCell.exec Q base σ).arrays 5 = σ.arrays 5 :=
        Command.exec_array_eq reachCell 3 reachCell_writesArray σ
      rw [e]
      exact hp y' hy'
  have hput : Triple Q base (.put 3 (.var 21) (.var 25))
      (fun σ => (CellFrame s S m y σ ∧ IsFlag (σ.arrays 1 25) (ReachSet s S (m + 1) ⟨y, hy⟩)) ∧
        ∀ y' : Fin n, y'.1 < y → IsFlag (σ.arrays 5 y'.1) (ReachSet s S (m + 1) y'))
      (fun σ => (BaseFrame s σ ∧ ReachTable s S m σ) ∧
        ∀ y' : Fin n, y'.1 < y + 1 → IsFlag (σ.arrays 5 y'.1) (ReachSet s S (m + 1) y')) 28 := by
    refine (Triple.put fun σ ⟨⟨hF, hfl⟩, hp⟩ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    rw [Term.val_var, hF.2.2, emod_nat (show y < Q by omega)]
    refine ⟨⟨BaseFrame.write_array hF.1 (by decide) _ _, fun y' => ?_⟩, fun y' hy' => ?_⟩
    · rw [State.write_arrays, ite_eq_right (fun h => by omega)]
      exact hF.2.1 y'
    · rw [State.write_arrays]
      by_cases hyy : y'.1 = y
      · rw [ite_eq_left ⟨rfl, hyy⟩, Term.val_var]
        have e : y' = ⟨y, hy⟩ := Fin.ext hyy
        subst e
        exact hfl
      · rw [ite_eq_right (fun h => hyy h.2)]
        exact hp y' (by omega)
  refine (hc.seq hput).mono (fun σ ⟨τ, ⟨⟨hB, hN⟩, hp⟩, hσ⟩ => ?_) (fun _ h => h) (by omega)
  subst hσ
  exact ⟨⟨hB.write_var _ _, reachTable_write_var hN _, write_var_self _ _ _⟩, fun y' hy' => by
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact hp y' hy'⟩

theorem triple_reachCopy (hb : Sizes d n Q base) {S : Fin n → Prop} {m : ℕ} :
    Triple Q base (.loop 21 inputSize (.put 2 (.var 21) (.get 3 (.var 21))))
      (fun σ => BaseFrame s σ ∧ ∀ y : Fin n, IsFlag (σ.arrays 5 y.1) (ReachSet s S (m + 1) y))
      (fun σ => BaseFrame s σ ∧ ReachTable s S (m + 1) σ) (100 + n * 100) := by
  have hq := hb.q
  refine (Triple.loop (N := n) (T := 50) (I := fun y σ =>
      (BaseFrame s σ ∧ ∀ y : Fin n, IsFlag (σ.arrays 5 y.1) (ReachSet s S (m + 1) y)) ∧
        ∀ y' : Fin n, y'.1 < y → IsFlag (σ.arrays 4 y'.1) (ReachSet s S (m + 1) y'))
    (fun σ h => by rw [val_inputSize h.1.1 hb, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun y hy => ?_).mono
    (fun _ h => h) (fun σ ⟨h, hp⟩ => ⟨h.1, fun y' => hp y' y'.2⟩) (by
      simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega)
  refine (Triple.put fun σ ⟨τ, ⟨⟨hB, ht⟩, hp⟩, hσ⟩ => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  subst hσ
  have h21 : (τ.write 1 21 y).arrays 1 21 = y := write_var_self _ _ _
  rw [Term.val_get_nat 3 (Term.val_var_nat h21) (by omega), Term.val_var, h21,
    emod_nat (show y < Q by omega)]
  refine ⟨⟨(hB.write_var _ _).write_array (by decide) _ _, fun y' => ?_⟩, fun y' hy' => ?_⟩
  · rw [State.write_arrays, ite_eq_right (fun h => by omega), State.write_arrays,
      ite_eq_right (by omega)]
    exact ht y'
  · rw [State.write_arrays]
    by_cases hyy : y'.1 = y
    · rw [ite_eq_left ⟨rfl, hyy⟩, State.write_arrays, ite_eq_right (by omega)]
      rw [← hyy]
      exact ht y'
    · rw [ite_eq_right (fun h => hyy h.2), State.write_arrays, ite_eq_right (by omega)]
      exact hp y' (by omega)

theorem triple_reachSweep (hb : Sizes d n Q base) {S : Fin n → Prop} {m : ℕ} :
    Triple Q base reachSweep (fun σ => BaseFrame s σ ∧ ReachTable s S m σ)
      (fun σ => BaseFrame s σ ∧ ReachTable s S (m + 1) σ) (200 + n * (300 + d * 4000)) :=
  ((triple_reachFirst hb).seq ((triple_reachCopy hb).mono (fun σ ⟨⟨hB, _⟩, ht⟩ => ⟨hB, ht⟩)
    (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h) (by nlinarith)

def SourceFlags (a : ℕ) (S : Fin n → Prop) (σ : State) : Prop :=
  ∀ z : Fin n, IsFlag (σ.arrays (a + 2) z.1) (S z)

theorem triple_reachInit (hb : Sizes d n Q base) {S : Fin n → Prop} {a : ℕ} (ha : a ≠ 2) :
    Triple Q base (reachInit a) (fun σ => BaseFrame s σ ∧ SourceFlags a S σ)
      (fun σ => BaseFrame s σ ∧ ReachTable s S 0 σ) (100 + n * 100) := by
  have hq := hb.q
  refine (Triple.loop (N := n) (T := 50) (I := fun y σ => (BaseFrame s σ ∧ SourceFlags a S σ) ∧
        ∀ y' : Fin n, y'.1 < y → IsFlag (σ.arrays 4 y'.1) (ReachSet s S 0 y'))
    (fun σ h => by rw [val_inputSize h.1.1 hb, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun y hy => ?_).mono
    (fun _ h => h) (fun σ ⟨h, hp⟩ => ⟨h.1, fun y' => hp y' y'.2⟩) (by
      simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega)
  refine (Triple.put fun σ ⟨τ, ⟨⟨hB, ht⟩, hp⟩, hσ⟩ => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  subst hσ
  have h20 : (τ.write 1 20 y).arrays 1 20 = y := write_var_self _ _ _
  rw [Term.val_get_nat a (Term.val_var_nat h20) (by omega), Term.val_var, h20,
    emod_nat (show y < Q by omega)]
  refine ⟨⟨(hB.write_var _ _).write_array (by decide) _ _, fun z => ?_⟩, fun y' hy' => ?_⟩
  · rw [State.write_arrays, ite_eq_right (fun h => by omega), State.write_arrays,
      ite_eq_right (by omega)]
    exact ht z
  · rw [State.write_arrays]
    by_cases hyy : y'.1 = y
    · rw [ite_eq_left ⟨rfl, hyy⟩, State.write_arrays, ite_eq_right (by omega), ← hyy]
      exact (ht y').congr reachSet_zero_iff.symm
    · rw [ite_eq_right (fun h => hyy h.2), State.write_arrays, ite_eq_right (by omega)]
      exact hp y' (by omega)

theorem reachInit_writesVar (a : ℕ) : (reachInit a).writesVar 26 = false := by
  simp [reachInit, Command.writesVar]

theorem triple_reachCommand (hb : Sizes d n Q base) {S : Fin n → Prop} {a l : ℕ} (ha : a ≠ 2) :
    Triple Q base (reachCommand a)
      (fun σ => (BaseFrame s σ ∧ SourceFlags a S σ) ∧ σ.arrays 1 26 = l)
      (fun σ => BaseFrame s σ ∧ ReachTable s S l σ)
      (200 + n * 100 + l * (300 + n * (300 + d * 4000))) := by
  have hinit := (triple_reachInit (s := s) (S := S) hb ha).frame
    (F := fun σ => σ.arrays 1 26 = l) fun σ h => by
      rw [Command.exec_var_eq (reachInit a) 26 (reachInit_writesVar a) σ]
      exact h
  have hloop := Triple.loop (Q := Q) (base := base) (k := 24) (e := .var 26) (N := l)
    (b := reachSweep) (T := 200 + n * (300 + d * 4000))
    (P := fun σ => (BaseFrame s σ ∧ ReachTable s S 0 σ) ∧ σ.arrays 1 26 = l)
    (I := fun m σ => BaseFrame s σ ∧ ReachTable s S m σ)
    (fun σ h => by rw [Term.val_var, h.2, Int.toNat_natCast]) (fun σ h => h.1)
    fun m _ => (triple_reachSweep hb).mono (fun σ ⟨τ, ⟨hB, hN⟩, hσ⟩ => by
      subst hσ
      exact ⟨hB.write_var _ _, reachTable_write_var hN _⟩) (fun _ h => h) le_rfl
  refine (hinit.seq hloop).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [Term.toExpression_var, Expression.length]
  nlinarith

end B0180.Ram
