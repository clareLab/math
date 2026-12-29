module

public import B0180.Ram.Language
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {w : ℕ} {P : List Instruction} {c : Configuration}

theorem run_one (w : ℕ) (P : List Instruction) (c : Configuration) :
    run w P 1 c = step w P c := rfl

theorem placed_append {p : ℕ} {l₁ l₂ : List Instruction} :
    Placed P p (l₁ ++ l₂) ↔ Placed P p l₁ ∧ Placed P (p + l₁.length) l₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by rw [List.length_append]; omega), List.getElem?_append_left hi]
    · rw [Nat.add_assoc, h (l₁.length + i) (by rw [List.length_append]; omega),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  · rintro ⟨h₁, h₂⟩ i hi
    rw [List.length_append] at hi
    by_cases hi' : i < l₁.length
    · rw [h₁ i hi', List.getElem?_append_left hi']
    · rw [List.getElem?_append_right (by omega), ← h₂ (i - l₁.length) (by omega)]
      congr 1
      omega

theorem Placed.get {p : ℕ} {code : List Instruction} (h : Placed P p code) {i : ℕ}
    {ins : Instruction} (hi : code[i]? = some ins) : P[p + i]? = some ins := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hi
  rw [h i hl, hi]

theorem Placed.of_eq {p q : ℕ} {code : List Instruction} (h : Placed P p code) (e : p = q) :
    Placed P q code := e ▸ h

theorem placed_self (P : List Instruction) : Placed P 0 P := fun i _ => by rw [Nat.zero_add]

theorem Expression.length_compile (A : ℕ) (e : Expression) :
    ∀ t, (e.compile A t).length = e.length := by
  induction e with
  | const v => intro t; rfl
  | cell j e ih => intro t; simp [Expression.compile, Expression.length, ih]
  | memory e ih => intro t; simp [Expression.compile, Expression.length, ih]
  | op o e₁ e₂ ih₁ ih₂ =>
    intro t; simp [Expression.compile, Expression.length, ih₁, ih₂]; omega

theorem Statement.length_compile (A : ℕ) (s : Statement) :
    ∀ p, (s.compile A p).length = s.length := by
  induction s with
  | skip => intro p; rfl
  | write j e₁ e₂ =>
    intro p; simp [Statement.compile, Statement.length, Expression.length_compile]; omega
  | writeMemory e₁ e₂ =>
    intro p; simp [Statement.compile, Statement.length, Expression.length_compile]; omega
  | seq s₁ s₂ ih₁ ih₂ => intro p; simp [Statement.compile, Statement.length, ih₁, ih₂]
  | ite e s₁ s₂ ih₁ ih₂ =>
    intro p; simp [Statement.compile, Statement.length, ih₁, ih₂, Expression.length_compile]
    omega
  | loop e s ih =>
    intro p; simp [Statement.compile, Statement.length, ih, Expression.length_compile]; omega

theorem register_val {t : ℕ} (h : t < 16) : (register t : ℕ) = t := Nat.mod_eq_of_lt h

theorem register_ne {a b : ℕ} (ha : a < 16) (hb : b < 16) (h : a ≠ b) :
    register a ≠ register b := by
  intro e
  apply h
  have := congrArg Fin.val e
  rwa [register_val ha, register_val hb] at this

theorem ne_register {a : Fin 16} {b : ℕ} (hb : b < 16) (h : (a : ℕ) ≠ b) :
    a ≠ register b := by
  intro e
  apply h
  rw [e, register_val hb]

theorem register_ne_fifteen {a : ℕ} (ha : a < 15) : register a ≠ 15 := by
  intro e
  have h := congrArg Fin.val e
  rw [register_val (by omega)] at h
  have h15 : ((15 : Fin 16) : ℕ) = 15 := rfl
  omega

theorem register_zero : register 0 = 0 := rfl

theorem register_one : register 1 = 1 := rfl

theorem step_const_fields {a : Fin 16} {v : ℤ} (hs : c.status = .run)
    (hp : P[c.pc]? = some (.const a v)) (hv : |v| < 2 ^ (w - 1)) :
    (step w P c).status = .run ∧ (step w P c).pc = c.pc + 1 ∧
      (step w P c).registers = Function.update c.registers a v ∧
      (step w P c).memory = c.memory := by
  rw [step_const hs hp, setRegister_of_lt hv]
  exact ⟨hs, rfl, rfl, rfl⟩

theorem step_op_fields {o : Operation} {a b b' : Fin 16} {v : ℤ} (hs : c.status = .run)
    (hp : P[c.pc]? = some (.op o a b b')) (he : o.eval (c.registers b) (c.registers b') = some v)
    (hv : |v| < 2 ^ (w - 1)) :
    (step w P c).status = .run ∧ (step w P c).pc = c.pc + 1 ∧
      (step w P c).registers = Function.update c.registers a v ∧
      (step w P c).memory = c.memory := by
  rw [step_op hs hp he, setRegister_of_lt hv]
  exact ⟨hs, rfl, rfl, rfl⟩

theorem step_load_fields {a b : Fin 16} (hs : c.status = .run)
    (hp : P[c.pc]? = some (.load a b)) (hb : 0 ≤ c.registers b)
    (hv : |c.memory (c.registers b).toNat| < 2 ^ (w - 1)) :
    (step w P c).status = .run ∧ (step w P c).pc = c.pc + 1 ∧
      (step w P c).registers = Function.update c.registers a (c.memory (c.registers b).toNat) ∧
      (step w P c).memory = c.memory := by
  rw [step_load hs hp hb, setRegister_of_lt hv]
  exact ⟨hs, rfl, rfl, rfl⟩

theorem step_store_fields {a b : Fin 16} (hs : c.status = .run)
    (hp : P[c.pc]? = some (.store a b)) (ha : 0 ≤ c.registers a) :
    (step w P c).status = .run ∧ (step w P c).pc = c.pc + 1 ∧
      (step w P c).registers = c.registers ∧
      (step w P c).memory = Function.update c.memory (c.registers a).toNat (c.registers b) := by
  rw [step_store hs hp ha]
  exact ⟨hs, rfl, rfl, rfl⟩

theorem step_jmp_fields {k : ℕ} (hs : c.status = .run) (hp : P[c.pc]? = some (.jmp k)) :
    (step w P c).status = .run ∧ (step w P c).pc = k ∧
      (step w P c).registers = c.registers ∧ (step w P c).memory = c.memory := by
  rw [step_jmp hs hp]
  exact ⟨hs, rfl, rfl, rfl⟩

theorem step_jnz_fields {a : Fin 16} {k : ℕ} (hs : c.status = .run)
    (hp : P[c.pc]? = some (.jnz a k)) :
    (step w P c).status = .run ∧
      (step w P c).pc = (if c.registers a = 0 then c.pc + 1 else k) ∧
      (step w P c).registers = c.registers ∧ (step w P c).memory = c.memory := by
  rw [step_jnz hs hp]
  exact ⟨hs, rfl, rfl, rfl⟩

theorem Represents.congr {A base : ℕ} {σ : State} {c' : Configuration}
    (h : Represents A base σ c) (h15 : c'.registers 15 = c.registers 15)
    (hm : c'.memory = c.memory) : Represents A base σ c' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h15.trans h1, fun a ha => by rw [hm]; exact h2 a ha,
    fun j hj i => by rw [hm]; exact h3 j hj i⟩

theorem address_injective {base A i i' j j' : ℕ} (hj : j < A) (hj' : j' < A)
    (h : base + i * A + j = base + i' * A + j') : i = i' ∧ j = j' := by
  have h' : i * A + j = i' * A + j' := by omega
  have hii : i = i' := by
    rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
    · have := Nat.mul_le_mul_right A (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
    · exact heq
    · have := Nat.mul_le_mul_right A (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at this
      omega
  subst hii
  exact ⟨rfl, by omega⟩

section Bounds

variable {A M base : ℕ}

theorem bound_value (hw : (base : ℤ) + (M + 1) * (A + 1) < 2 ^ (w - 1)) {x : ℤ}
    (h : |x| ≤ M) : |x| < 2 ^ (w - 1) := by
  have h1 : (0 : ℤ) ≤ base := by positivity
  have h2 : (0 : ℤ) ≤ (M : ℤ) * A := by positivity
  have h3 : (0 : ℤ) ≤ A := by positivity
  have : (M : ℤ) < base + (M + 1) * (A + 1) := by nlinarith
  linarith

theorem bound_address (hw : (base : ℤ) + (M + 1) * (A + 1) < 2 ^ (w - 1)) {m j : ℕ}
    (hm : m ≤ M) (hj : j < A) :
    |(m : ℤ) * A| < 2 ^ (w - 1) ∧ |(m : ℤ) * A + j| < 2 ^ (w - 1) ∧
      |(m : ℤ) * A + j + base| < 2 ^ (w - 1) ∧ |(A : ℤ)| < 2 ^ (w - 1) ∧
      |(j : ℤ)| < 2 ^ (w - 1) := by
  have hmA : (m : ℤ) * A ≤ M * A := by exact_mod_cast Nat.mul_le_mul_right A hm
  have hj' : (j : ℤ) + 1 ≤ A := by exact_mod_cast hj
  have h0 : (0 : ℤ) ≤ (m : ℤ) * A := by positivity
  have h1 : (0 : ℤ) ≤ base := by positivity
  have h2 : (0 : ℤ) ≤ j := by positivity
  have h3 : (0 : ℤ) ≤ M := by positivity
  have key : (m : ℤ) * A + j + base < base + (M + 1) * (A + 1) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg h0]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; nlinarith
  · rw [abs_of_nonneg h2]; linarith

theorem toNat_address (m A j base : ℕ) :
    ((m : ℤ) * A + j + base).toNat = base + m * A + j := by
  rw [show ((m : ℤ) * A + j + base) = ((base + m * A + j : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

end Bounds

end B0180.Ram
