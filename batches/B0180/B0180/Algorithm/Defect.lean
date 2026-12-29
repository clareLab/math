module

public import B0180.Algorithm.Inverse
public import B0180.Ram.CommandLoops
public import B0041.Action.Word
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements

def letterTerm (k b y : Term) : Term :=
  b * inputPerm k y + (1 - b) * .get 0 (k * inputSize + y)

def commutatorTest : Command :=
  .cond (.eq (letterTerm (.var 1) (.var 3) (.var 6)) (letterTerm (.var 2) (.var 4) (.var 7)))
    .skip (.assign 5 1)

def defectInner : Command :=
  .seq (.assign 6 (letterTerm (.var 2) (.var 4) (.var 0)))
    (.seq (.assign 7 (letterTerm (.var 1) (.var 3) (.var 0))) commutatorTest)

def defectPair : Command := .loop 3 2 (.loop 4 2 defectInner)

def defectRows : Command :=
  .loop 1 inputDim (.loop 2 inputDim (.cond (.lt (.var 1) (.var 2)) defectPair .skip))

def defectPoint : Command := .seq (.assign 5 0) (.seq defectRows (.put 1 (.var 0) (.var 5)))

def defectCommand : Command := .loop 0 inputSize defectPoint

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)} {σ : State}

theorem val_letterTerm (hin : Input s σ) (hinv : InverseTable s σ) (hb : Sizes d n Q base)
    {k b y : Term} {a β c : ℕ} (hk : k.val Q base σ = a) (hβ : b.val Q base σ = β)
    (hy : y.val Q base σ = c) (had : a < d) (hβ2 : β < 2) (hcn : c < n) :
    (letterTerm k b y).val Q base σ =
      ((letter s (⟨a, had⟩, decide (β = 1)) ⟨c, hcn⟩ : Fin n) : ℕ) := by
  have hq := hb.dn_le
  have hlt := index_lt had hcn
  have hnd : n ≤ d * n := Nat.le_mul_of_pos_left n (by omega)
  have hp := val_inputPerm hin hb hk hy had hcn
  have hg : (Term.get 0 (k * inputSize + y)).val Q base σ =
      ((((s ⟨a, had⟩)⁻¹ ⟨c, hcn⟩ : Fin n) : ℕ) : ℤ) := by
    rw [Term.val_get_nat 0 (Term.val_add_nat (Term.val_mul_nat hk (val_inputSize hin hb)
      (by omega)) hy (by omega)) (by omega)]
    exact hinv ⟨a, had⟩ ⟨c, hcn⟩
  have hpn := (s ⟨a, had⟩ ⟨c, hcn⟩).2
  have hgn := ((s ⟨a, had⟩)⁻¹ ⟨c, hcn⟩).2
  have hs := Term.val_sub_nat (Q := Q) (base := base) (σ := σ) (a := 1) (b := b) (x := 1)
    (Term.val_ofNat 1) hβ (by omega) (by omega)
  rw [letterTerm, Term.val_add_nat (Term.val_mul_nat hβ hp (Nat.le_trans
    (Nat.mul_le_mul (Nat.le_of_lt_succ hβ2) le_rfl) (by omega)))
    (Term.val_mul_nat hs hg (Nat.le_trans (Nat.mul_le_mul (Nat.sub_le 1 β) le_rfl) (by omega)))
    (by interval_cases β <;> simp <;> omega)]
  interval_cases β <;> simp

def Violation (s : Fin d → Equiv.Perm (Fin n)) (y k k' β β' : ℕ) : Prop :=
  ∃ (hy : y < n) (hk : k < d) (hk' : k' < d),
    letter s (⟨k, hk⟩, decide (β = 1)) (letter s (⟨k', hk'⟩, decide (β' = 1)) ⟨y, hy⟩) ≠
      letter s (⟨k', hk'⟩, decide (β' = 1)) (letter s (⟨k, hk⟩, decide (β = 1)) ⟨y, hy⟩)

theorem write_var_ne {σ : State} {k k' : ℕ} (h : k' ≠ k) (v : ℤ) :
    (σ.write 1 k v).arrays 1 k' = σ.arrays 1 k' := by
  rw [State.write_arrays, ite_eq_right (fun h' => h h'.2)]

theorem write_var_self (σ : State) (k : ℕ) (v : ℤ) : (σ.write 1 k v).arrays 1 k = v := by
  rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]

theorem inverseTable_write_var {σ : State} (h : InverseTable s σ) (k : ℕ) (v : ℤ) :
    InverseTable s (σ.write 1 k v) := fun i y => by
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h i y

def PointFrame (s : Fin d → Equiv.Perm (Fin n)) (y : ℕ) (σ : State) : Prop :=
  Input s σ ∧ InverseTable s σ ∧ σ.arrays 1 0 = y

theorem PointFrame.write {y k : ℕ} (h : PointFrame s y σ) (hk : k ≠ 0) (v : ℤ) :
    PointFrame s y (σ.write 1 k v) :=
  ⟨h.1.write _ _ _, inverseTable_write_var h.2.1 _ _, (write_var_ne hk.symm v).trans h.2.2⟩

theorem triple_defectInner (hb : Sizes d n Q base) {y k k' β β' : ℕ} (hy : y < n) (hk : k < d)
    (hk' : k' < d) (hβ : β < 2) (hβ' : β' < 2) (B : Prop) :
    Triple Q base defectInner
      (fun σ => ((PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ σ.arrays 1 2 = k') ∧
        σ.arrays 1 3 = β ∧ σ.arrays 1 4 = β' ∧ IsFlag (σ.arrays 1 5) B)
      (fun σ => (((PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ σ.arrays 1 2 = k') ∧
        σ.arrays 1 3 = β) ∧ IsFlag (σ.arrays 1 5) (B ∨ Violation s y k k' β β')) 2000 := by
  intro σ ⟨⟨⟨⟨hin, hinv, h0⟩, h1⟩, h2⟩, h3, h4, hf⟩
  obtain ⟨u, hu⟩ : ∃ u, u = letter s (⟨k', hk'⟩, decide (β' = 1)) ⟨y, hy⟩ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = letter s (⟨k, hk⟩, decide (β = 1)) ⟨y, hy⟩ := ⟨_, rfl⟩
  have e6 : (letterTerm (.var 2) (.var 4) (.var 0)).val Q base σ = ((u : ℕ) : ℤ) := by
    rw [hu]
    exact val_letterTerm hin hinv hb (Term.val_var_nat h2) (Term.val_var_nat h4)
      (Term.val_var_nat h0) hk' hβ' hy
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁, σ₁ = σ.write 1 6 ((u : ℕ) : ℤ) := ⟨_, rfl⟩
  have e7 : (letterTerm (.var 1) (.var 3) (.var 0)).val Q base σ₁ = ((v : ℕ) : ℤ) := by
    rw [hv]
    have hin₁ : Input s σ₁ := by rw [hσ₁]; exact hin.write _ _ _
    have hinv₁ : InverseTable s σ₁ := by rw [hσ₁]; exact inverseTable_write_var hinv _ _
    refine val_letterTerm hin₁ hinv₁ hb
      (Term.val_var_nat ?_) (Term.val_var_nat ?_) (Term.val_var_nat ?_) hk hβ hy
    · rw [hσ₁, write_var_ne (show (1 : ℕ) ≠ 6 by decide), h1]
    · rw [hσ₁, write_var_ne (show (3 : ℕ) ≠ 6 by decide), h3]
    · rw [hσ₁, write_var_ne (show (0 : ℕ) ≠ 6 by decide), h0]
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ₂, σ₂ = σ₁.write 1 7 ((v : ℕ) : ℤ) := ⟨_, rfl⟩
  have r : ∀ j, j ≠ 6 → j ≠ 7 → σ₂.arrays 1 j = σ.arrays 1 j := fun j h6 h7 => by
    rw [hσ₂, write_var_ne h7, hσ₁, write_var_ne h6]
  have r6 : σ₂.arrays 1 6 = (u : ℕ) := by
    rw [hσ₂, write_var_ne (show (6 : ℕ) ≠ 7 by decide), hσ₁, write_var_self]
  have r7 : σ₂.arrays 1 7 = (v : ℕ) := by rw [hσ₂, write_var_self]
  have hin₂ : Input s σ₂ := by rw [hσ₂, hσ₁]; exact (hin.write _ _ _).write _ _ _
  have hinv₂ : InverseTable s σ₂ := by
    rw [hσ₂, hσ₁]; exact inverseTable_write_var (inverseTable_write_var hinv _ _) _ _
  have eL := val_letterTerm (σ := σ₂) hin₂ hinv₂ hb
    (Term.val_var_nat ((r 1 (by decide) (by decide)).trans h1))
    (Term.val_var_nat ((r 3 (by decide) (by decide)).trans h3)) (Term.val_var_nat r6) hk hβ u.2
  have eR := val_letterTerm (σ := σ₂) hin₂ hinv₂ hb
    (Term.val_var_nat ((r 2 (by decide) (by decide)).trans h2))
    (Term.val_var_nat ((r 4 (by decide) (by decide)).trans h4)) (Term.val_var_nat r7) hk' hβ' v.2
  have hframe : ((PointFrame s y σ₂ ∧ σ₂.arrays 1 1 = k) ∧ σ₂.arrays 1 2 = k') ∧
      σ₂.arrays 1 3 = β := ⟨⟨⟨⟨hin₂, hinv₂, (r 0 (by decide) (by decide)).trans h0⟩,
    (r 1 (by decide) (by decide)).trans h1⟩, (r 2 (by decide) (by decide)).trans h2⟩,
    (r 3 (by decide) (by decide)).trans h3⟩
  have hf₂ : IsFlag (σ₂.arrays 1 5) B := hf.of_eq (r 5 (by decide) (by decide))
  have hexec : defectInner.exec Q base σ = commutatorTest.exec Q base σ₂ := by
    rw [defectInner, Command.exec_seq, Command.exec_assign, e6, ← hσ₁, Command.exec_seq,
      Command.exec_assign, e7, ← hσ₂]
  have hviol : Violation s y k k' β β' ↔
      ¬ (((letter s (⟨k, hk⟩, decide (β = 1)) u : Fin n) : ℕ) : ℤ) =
        ((letter s (⟨k', hk'⟩, decide (β' = 1)) v : Fin n) : ℕ) := by
    rw [hu, hv]
    constructor
    · rintro ⟨_, _, _, hne⟩ he
      exact hne (Fin.ext (by exact_mod_cast he))
    · intro hne
      exact ⟨hy, hk, hk', fun he => hne (by rw [he])⟩
  refine ⟨?_, ?_⟩
  · rw [hexec, commutatorTest, Command.exec_cond, Term.val_eq, eL, eR]
    by_cases heq : (((letter s (⟨k, hk⟩, decide (β = 1)) u : Fin n) : ℕ) : ℤ) =
        ((letter s (⟨k', hk'⟩, decide (β' = 1)) v : Fin n) : ℕ)
    · rw [ite_eq_left heq, ite_eq_left (one_ne_zero : (1 : ℤ) ≠ 0), Command.exec_skip]
      exact ⟨hframe, isFlag_keep_or hf₂ (fun h => hviol.1 h heq)⟩
    · rw [ite_eq_right heq, ite_eq_right (not_not.2 rfl : ¬ ((0 : ℤ) ≠ 0)),
        Command.exec_assign]
      obtain ⟨⟨⟨a0, a4⟩, a5⟩, a6⟩ := hframe
      refine ⟨⟨⟨⟨a0.write (by decide) _,
        (write_var_ne (show (1 : ℕ) ≠ 5 by decide) _).trans a4⟩,
        (write_var_ne (show (2 : ℕ) ≠ 5 by decide) _).trans a5⟩,
        (write_var_ne (show (3 : ℕ) ≠ 5 by decide) _).trans a6⟩, ?_⟩
      rw [write_var_self]
      exact isFlag_set_or (hviol.2 heq)
  · rw [defectInner, Command.cost_seq, Command.cost_seq, commutatorTest, Command.cost_cond]
    simp only [Command.cost, letterTerm, inputPerm, inputSize, Term.toExpression_add,
      Term.toExpression_mul, Term.toExpression_sub, Term.toExpression_eq, Term.toExpression_var,
      Term.toExpression_input, Term.toExpression_get, Term.toExpression_ofNat, Expression.length,
      length_wrapExpression, length_systemCell]
    split_ifs <;> omega

theorem val_two_toNat (σ : State) : ((2 : Term).val Q base σ).toNat = 2 := by simp

theorem triple_defectBit (hb : Sizes d n Q base) {y k k' β : ℕ} (hy : y < n) (hk : k < d)
    (hk' : k' < d) (hβ : β < 2) (A : Prop) :
    Triple Q base (.loop 4 2 defectInner)
      (fun σ => (((PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ σ.arrays 1 2 = k') ∧
        σ.arrays 1 3 = β) ∧ IsFlag (σ.arrays 1 5) A)
      (fun σ => (((PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ σ.arrays 1 2 = k') ∧
        σ.arrays 1 3 = β) ∧ IsFlag (σ.arrays 1 5) (A ∨ ∃ i < 2, Violation s y k k' β i))
      5000 :=
  (Triple.loop_flag (by decide) (fun σ _ => val_two_toNat σ)
    (fun σ i ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨⟨⟨h0.write (by decide) _,
      (write_var_ne (by decide) _).trans h1⟩, (write_var_ne (by decide) _).trans h2⟩,
      (write_var_ne (by decide) _).trans h3⟩)
    fun i hi B => (triple_defectInner hb hy hk hk' hβ hi B).mono
      (fun σ ⟨hF, h4, hfl⟩ => ⟨hF.1, hF.2, h4, hfl⟩) (fun _ h => h) le_rfl).mono
    (fun _ h => h) (fun _ h => h) (by simp [Expression.length])

theorem triple_defectPair (hb : Sizes d n Q base) {y k k' : ℕ} (hy : y < n) (hk : k < d)
    (hk' : k' < d) (A : Prop) :
    Triple Q base defectPair
      (fun σ => ((PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ σ.arrays 1 2 = k') ∧
        IsFlag (σ.arrays 1 5) A)
      (fun σ => ((PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ σ.arrays 1 2 = k') ∧
        IsFlag (σ.arrays 1 5) (A ∨ ∃ i < 2, ∃ i' < 2, Violation s y k k' i i')) 11000 :=
  (Triple.loop_flag (by decide) (fun σ _ => val_two_toNat σ)
    (fun σ i ⟨⟨h0, h1⟩, h2⟩ => ⟨⟨h0.write (by decide) _,
      (write_var_ne (by decide) _).trans h1⟩, (write_var_ne (by decide) _).trans h2⟩)
    fun i hi B => (triple_defectBit hb hy hk hk' hi B).mono
      (fun σ ⟨hF, h3, hfl⟩ => ⟨⟨hF, h3⟩, hfl⟩) (fun σ ⟨hF, hfl⟩ => ⟨hF.1, hfl⟩) le_rfl).mono
    (fun _ h => h) (fun _ h => h) (by simp [Expression.length])

theorem triple_defectColumn (hb : Sizes d n Q base) {y k k' : ℕ} (hy : y < n) (hk : k < d)
    (hk' : k' < d) (B : Prop) :
    Triple Q base (.cond (.lt (.var 1) (.var 2)) defectPair .skip)
      (fun σ => (PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ σ.arrays 1 2 = k' ∧
        IsFlag (σ.arrays 1 5) B)
      (fun σ => (PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧
        IsFlag (σ.arrays 1 5) (B ∨ (k < k' ∧ ∃ i < 2, ∃ i' < 2, Violation s y k k' i i')))
      12000 := by
  have hval : ∀ σ : State, σ.arrays 1 1 = k → σ.arrays 1 2 = k' →
      (Term.lt (.var 1) (.var 2)).val Q base σ = if (k : ℤ) < k' then 1 else 0 := by
    intro σ h1 h2
    rw [Term.val_lt, Term.val_var, Term.val_var, h1, h2]
  refine (Triple.cond (T₁ := 11000) (T₂ := 0) ?_ ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  · by_cases hkk : k < k'
    · exact (triple_defectPair hb hy hk hk' B).mono (fun σ ⟨⟨hF, h2, hfl⟩, _⟩ => ⟨⟨hF, h2⟩, hfl⟩)
        (fun σ ⟨hF, hfl⟩ => ⟨hF.1, hfl.congr (or_congr_right ⟨fun h => ⟨hkk, h⟩,
          fun h => h.2⟩)⟩) le_rfl
    · intro σ ⟨⟨hF, h2, _⟩, hv⟩
      exfalso
      rw [hval σ hF.2 h2, ite_eq_right (show ¬ ((k : ℤ) < k') by exact_mod_cast hkk)] at hv
      exact hv rfl
  · by_cases hkk : k < k'
    · intro σ ⟨⟨hF, h2, _⟩, hv⟩
      exfalso
      rw [hval σ hF.2 h2, ite_eq_left (show ((k : ℤ) < k') by exact_mod_cast hkk)] at hv
      exact one_ne_zero hv
    · exact Triple.skip.mono (fun σ h => h)
        (fun σ ⟨⟨hF, _, hfl⟩, _⟩ => ⟨hF, isFlag_keep_or hfl (fun h => hkk h.1)⟩) le_rfl

theorem triple_defectColumns (hb : Sizes d n Q base) {y k : ℕ} (hy : y < n) (hk : k < d)
    (A : Prop) :
    Triple Q base (.loop 2 inputDim (.cond (.lt (.var 1) (.var 2)) defectPair .skip))
      (fun σ => (PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ IsFlag (σ.arrays 1 5) A)
      (fun σ => (PointFrame s y σ ∧ σ.arrays 1 1 = k) ∧ IsFlag (σ.arrays 1 5)
        (A ∨ ∃ i < d, (k < i ∧ ∃ j < 2, ∃ j' < 2, Violation s y k i j j')))
      (100 + d * 13000) :=
  (Triple.loop_flag (by decide) (fun σ ⟨⟨hin, _⟩, _⟩ => by
      rw [val_inputDim hin hb, Int.toNat_natCast])
    (fun σ i ⟨h0, h1⟩ => ⟨h0.write (by decide) _, (write_var_ne (by decide) _).trans h1⟩)
    fun i hi B => triple_defectColumn hb hy hk hi B).mono (fun _ h => h) (fun _ h => h) (by
      simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega)

theorem triple_defectRows (hb : Sizes d n Q base) {y : ℕ} (hy : y < n) (A : Prop) :
    Triple Q base defectRows (fun σ => PointFrame s y σ ∧ IsFlag (σ.arrays 1 5) A)
      (fun σ => PointFrame s y σ ∧ IsFlag (σ.arrays 1 5)
        (A ∨ ∃ k < d, ∃ i < d, (k < i ∧ ∃ j < 2, ∃ j' < 2, Violation s y k i j j')))
      (100 + d * (200 + d * 13000)) :=
  (Triple.loop_flag (by decide) (fun σ ⟨hin, _⟩ => by
      rw [val_inputDim hin hb, Int.toNat_natCast])
    (fun σ i h0 => h0.write (by decide) _)
    fun i hi B => (triple_defectColumns hb hy hi B).mono (fun σ ⟨h0, h1, hfl⟩ => ⟨⟨h0, h1⟩, hfl⟩)
      (fun σ ⟨⟨h0, _⟩, hfl⟩ => ⟨h0, hfl⟩) le_rfl).mono (fun _ h => h) (fun _ h => h) (by
      simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      nlinarith)

theorem isDefect_iff_exists (y : Fin n) : IsDefect s y ↔
    (False ∨ ∃ k < d, ∃ i < d, (k < i ∧ ∃ j < 2, ∃ j' < 2, Violation s y.1 k i j j')) := by
  have hb : ∀ b : Bool, decide ((if b then 1 else 0 : ℕ) = 1) = b := by decide
  constructor
  · rintro ⟨k, k', hkk, b, b', hne⟩
    refine Or.inr ⟨k.1, k.2, k'.1, k'.2, hkk, if b then 1 else 0, by split_ifs <;> omega,
      if b' then 1 else 0, by split_ifs <;> omega, y.2, k.2, k'.2, ?_⟩
    rw [hb, hb]
    exact hne
  · rintro (h | ⟨k, hk, k', hk', hkk, j, hj, j', hj', _, _, _, hne⟩)
    · exact h.elim
    · exact ⟨⟨k, hk⟩, ⟨k', hk'⟩, hkk, decide (j = 1), decide (j' = 1), hne⟩

def DefectPartial (s : Fin d → Equiv.Perm (Fin n)) (y : ℕ) (σ : State) : Prop :=
  ∀ (y' : Fin n), y'.1 < y → IsFlag (σ.arrays 3 y'.1) (IsDefect s y')

def DefectTable (s : Fin d → Equiv.Perm (Fin n)) (σ : State) : Prop :=
  ∀ y' : Fin n, IsFlag (σ.arrays 3 y'.1) (IsDefect s y')

theorem defectPartial_write_var {y k : ℕ} {σ : State} (h : DefectPartial s y σ) (v : ℤ) :
    DefectPartial s y (σ.write 1 k v) := fun y' hy' => by
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h y' hy'

theorem defectRows_writesArray : defectRows.writesArray 1 = false := by decide

theorem triple_defectPoint (hb : Sizes d n Q base) {y : ℕ} (hy : y < n) :
    Triple Q base defectPoint (fun σ => PointFrame s y σ ∧ DefectPartial s y σ)
      (fun σ => (Input s σ ∧ InverseTable s σ) ∧ DefectPartial s (y + 1) σ)
      (200 + d * (200 + d * 13000)) := by
  have h1 : Triple Q base (.assign 5 0) (fun σ => PointFrame s y σ ∧ DefectPartial s y σ)
      (fun σ => (PointFrame s y σ ∧ IsFlag (σ.arrays 1 5) False) ∧ DefectPartial s y σ) 8 :=
    (Triple.assign fun σ ⟨h0, hp⟩ => ⟨⟨h0.write (by decide) _, by
      rw [write_var_self]; exact isFlag_zero.of_eq (by simp)⟩, defectPartial_write_var hp _⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have h2 := (triple_defectRows (s := s) hb hy False).frame (F := DefectPartial s y) fun σ hp y'
        hy' => by
    rw [Command.exec_array_eq defectRows 1 defectRows_writesArray σ]
    exact hp y' hy'
  have h3 : Triple Q base (.put 1 (.var 0) (.var 5))
      (fun σ => (PointFrame s y σ ∧ IsFlag (σ.arrays 1 5)
        (False ∨ ∃ k < d, ∃ i < d, (k < i ∧ ∃ j < 2, ∃ j' < 2, Violation s y k i j j')))
        ∧ DefectPartial s y σ)
      (fun σ => (Input s σ ∧ InverseTable s σ) ∧ DefectPartial s (y + 1) σ) 28 := by
    refine (Triple.put fun σ ⟨⟨⟨hin, hinv, h0⟩, hfl⟩, hp⟩ => ?_).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
    rw [Term.val_var, h0, emod_nat (show y < Q by have := hb.q; omega)]
    refine ⟨⟨hin.write _ _ _, fun i y' => ?_⟩, fun y' hy' => ?_⟩
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact hinv i y'
    · rw [State.write_arrays]
      by_cases hyy : y'.1 = y
      · rw [ite_eq_left ⟨rfl, hyy⟩, Term.val_var]
        have e : y' = ⟨y, hy⟩ := Fin.ext hyy
        subst e
        exact hfl.congr (isDefect_iff_exists (s := s) ⟨y, hy⟩).symm
      · rw [ite_eq_right (fun h => hyy h.2)]
        exact hp y' (by omega)
  exact (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) (by omega)

theorem triple_defectCommand (hb : Sizes d n Q base) :
    Triple Q base defectCommand (fun σ => Input s σ ∧ InverseTable s σ)
      (fun σ => (Input s σ ∧ InverseTable s σ) ∧ DefectTable s σ)
      (100 + n * (300 + d * (200 + d * 13000))) := by
  refine (Triple.loop (N := n) (I := fun y σ => (Input s σ ∧ InverseTable s σ) ∧
    DefectPartial s y σ) (T := 200 + d * (200 + d * 13000))
    (fun σ ⟨hin, _⟩ => by rw [val_inputSize hin hb, Int.toNat_natCast])
    (fun σ h => ⟨h, fun y' hy' => absurd hy' (Nat.not_lt_zero _)⟩) fun y hy => ?_).mono
    (fun _ h => h) (fun σ ⟨h, hp⟩ => ⟨h, fun y' => hp y' y'.2⟩) (by
      simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      nlinarith)
  refine (triple_defectPoint hb hy).mono (fun σ ⟨τ, ⟨⟨hin, hinv⟩, hp⟩, hσ⟩ => ?_)
    (fun _ h => h) le_rfl
  subst hσ
  exact ⟨⟨hin.write _ _ _, inverseTable_write_var hinv _ _, write_var_self _ _ _⟩,
    defectPartial_write_var hp _⟩

end B0180.Ram
