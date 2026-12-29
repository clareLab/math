module

public import B0180.Ram.Compile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {w : ℕ} {P : List Instruction} {A M base : ℕ} {σ : State}

theorem Expression.one_le_depth (e : Expression) : 1 ≤ e.depth := by
  induction e with
  | const v => exact le_rfl
  | cell j e ih => exact le_trans (by omega) (le_max_right e.depth 2)
  | memory e ih => exact ih
  | op o e₁ e₂ ih₁ ih₂ => exact le_trans ih₁ (le_max_left _ _)

theorem compile_expression (hw : (base : ℤ) + (M + 1) * (A + 1) < 2 ^ (w - 1))
    (e : Expression) :
    ∀ (t : ℕ) (v : ℤ) (p : ℕ) (c : Configuration), e.eval A M base σ = some v →
      t + e.depth ≤ 15 → Placed P p (e.compile A t) → c.status = .run → c.pc = p →
      Represents A base σ c →
      (run w P e.length c).status = .run ∧ (run w P e.length c).pc = p + e.length ∧
      (run w P e.length c).registers (register t) = v ∧
      (∀ a : Fin 16, (a : ℕ) < t ∨ (a : ℕ) = 15 →
        (run w P e.length c).registers a = c.registers a) ∧
      (run w P e.length c).memory = c.memory := by
  induction e with
  | const u =>
    intro t v p c hv ht hP hs hp hr
    simp only [Expression.eval, Option.ite_none_right_eq_some, Option.some.injEq] at hv
    obtain ⟨hu, rfl⟩ := hv
    simp only [Expression.depth] at ht
    have h0 : P[c.pc]? = some (Instruction.const (register t) u) := by
      rw [hp]; exact hP.get (i := 0) rfl
    obtain ⟨f1, f2, f3, f4⟩ := step_const_fields (w := w) hs h0 (bound_value hw hu)
    simp only [Expression.length, run_one]
    refine ⟨f1, by omega, by rw [f3, Function.update_self], fun a ha => ?_, f4⟩
    rw [f3, Function.update_of_ne (ne_register (by omega) (by omega))]
  | cell j e ih =>
    intro t v p c hv ht hP hs hp hr
    simp only [Expression.eval, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨i, hi, ⟨hj, hi0, hiM, hval⟩, rfl⟩ := hv
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    simp only [Int.toNat_natCast] at hval ⊢
    have hmM : m ≤ M := by exact_mod_cast hiM
    simp only [Expression.depth] at ht
    have hd₁ := le_max_left e.depth 2
    have hd₂ := le_max_right e.depth 2
    simp only [Expression.compile] at hP
    obtain ⟨hP₁, hP₂⟩ := placed_append.mp hP
    rw [Expression.length_compile] at hP₂
    obtain ⟨s1, p1, k1, r1, m1⟩ := ih t m p c hi (by omega) hP₁ hs hp hr
    obtain ⟨hmA, hmAj, hmAjb, hAw, hjw⟩ := bound_address hw hmM hj
    have hne : (register t) ≠ (register (t + 1)) := register_ne (by omega) (by omega) (by omega)
    have ht15 : (register t) ≠ 15 := register_ne_fifteen (by omega)
    have hu15 : (register (t + 1)) ≠ 15 := register_ne_fifteen (by omega)
    set c₁ := run w P e.length c with hc₁
    obtain ⟨s2, p2, r2, m2⟩ := step_const_fields s1
      (by rw [p1]; exact hP₂.get (i := 0) rfl) hAw
    set c₂ := step w P c₁ with hc₂
    have v2t : c₂.registers (register t) = m := by rw [r2, Function.update_of_ne hne, k1]
    have v2u : c₂.registers (register (t + 1)) = A := by rw [r2, Function.update_self]
    obtain ⟨s3, p3, r3, m3⟩ := step_op_fields s2
      (by rw [p2, p1]; exact hP₂.get (i := 1) rfl) (by rw [v2t, v2u]; rfl) hmA
    set c₃ := step w P c₂ with hc₃
    obtain ⟨s4, p4, r4, m4⟩ := step_const_fields s3
      (by rw [p3, p2, p1]; exact hP₂.get (i := 2) rfl) hjw
    set c₄ := step w P c₃ with hc₄
    have v4t : c₄.registers (register t) = m * A := by
      rw [r4, Function.update_of_ne hne, r3, Function.update_self]
    have v4u : c₄.registers (register (t + 1)) = j := by rw [r4, Function.update_self]
    obtain ⟨s5, p5, r5, m5⟩ := step_op_fields s4
      (by rw [p4, p3, p2, p1]; exact hP₂.get (i := 3) rfl) (by rw [v4t, v4u]; rfl) hmAj
    set c₅ := step w P c₄ with hc₅
    have v5t : c₅.registers (register t) = m * A + j := by rw [r5, Function.update_self]
    have v515 : c₅.registers 15 = base := by
      rw [r5, Function.update_of_ne ht15.symm, r4, Function.update_of_ne hu15.symm, r3,
        Function.update_of_ne ht15.symm, r2, Function.update_of_ne hu15.symm,
        r1 15 (Or.inr rfl), hr.1]
    obtain ⟨s6, p6, r6, m6⟩ := step_op_fields s5
      (by rw [p5, p4, p3, p2, p1]; exact hP₂.get (i := 4) rfl) (by rw [v5t, v515]; rfl) hmAjb
    set c₆ := step w P c₅ with hc₆
    have v6t : c₆.registers (register t) = m * A + j + base := by rw [r6, Function.update_self]
    have hmem : c₆.memory (c₆.registers (register t)).toNat = σ.arrays j m := by
      rw [v6t, toNat_address, m6, m5, m4, m3, m2, m1, hr.2.2 j hj m]
    obtain ⟨s7, p7, r7, m7⟩ := step_load_fields s6
      (by rw [p6, p5, p4, p3, p2, p1]; exact hP₂.get (i := 5) rfl)
      (by rw [v6t]; positivity) (by rw [hmem]; exact bound_value hw hval)
    have hrun : run w P (e.length + 6) c = step w P c₆ := by
      rw [show e.length + 6 = e.length + 1 + 1 + 1 + 1 + 1 + 1 by omega, run_succ', run_succ',
        run_succ', run_succ', run_succ', run_succ', hc₆, hc₅, hc₄, hc₃, hc₂, hc₁]
    simp only [Expression.length]
    rw [hrun]
    refine ⟨s7, by omega, by rw [r7, Function.update_self, hmem], fun a ha => ?_,
      by rw [m7, m6, m5, m4, m3, m2, m1]⟩
    have h1 : a ≠ (register t) := ne_register (by omega) (by omega)
    have h2 : a ≠ (register (t + 1)) := ne_register (by omega) (by omega)
    rw [r7, Function.update_of_ne h1, r6, Function.update_of_ne h1, r5, Function.update_of_ne h1,
      r4, Function.update_of_ne h2, r3, Function.update_of_ne h1, r2, Function.update_of_ne h2,
      r1 a ha]
  | memory e ih =>
    intro t v p c hv ht hP hs hp hr
    simp only [Expression.eval, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨i, hi, ⟨hi0, hib, hval⟩, rfl⟩ := hv
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    simp only [Int.toNat_natCast] at hval ⊢
    have hmb : m < base := by exact_mod_cast hib
    simp only [Expression.depth] at ht
    have hd₁ := Expression.one_le_depth e
    simp only [Expression.compile] at hP
    obtain ⟨hP₁, hP₂⟩ := placed_append.mp hP
    rw [Expression.length_compile] at hP₂
    obtain ⟨s1, p1, k1, r1, m1⟩ := ih t m p c hi ht hP₁ hs hp hr
    set c₁ := run w P e.length c with hc₁
    have hmem : c₁.memory (c₁.registers (register t)).toNat = σ.memory m := by
      rw [k1, Int.toNat_natCast, m1, hr.2.1 m hmb]
    obtain ⟨s2, p2, r2, m2⟩ := step_load_fields s1
      (by rw [p1]; exact hP₂.get (i := 0) rfl) (by rw [k1]; positivity)
      (by rw [hmem]; exact bound_value hw hval)
    simp only [Expression.length]
    rw [run_succ', ← hc₁]
    refine ⟨s2, by omega, by rw [r2, Function.update_self, hmem], fun a ha => ?_,
      by rw [m2, m1]⟩
    rw [r2, Function.update_of_ne (ne_register (by omega) (by omega)), r1 a ha]
  | op o e₁ e₂ ih₁ ih₂ =>
    intro t v p c hv ht hP hs hp hr
    simp only [Expression.eval, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨x, hx, y, hy, u, hu, hvM, rfl⟩ := hv
    simp only [Expression.depth] at ht
    have hd₁ := le_max_left e₁.depth (e₂.depth + 1)
    have hd₂ := le_max_right e₁.depth (e₂.depth + 1)
    simp only [Expression.compile] at hP
    obtain ⟨hP₁₂, hP₃⟩ := placed_append.mp hP
    obtain ⟨hP₁, hP₂⟩ := placed_append.mp hP₁₂
    rw [Expression.length_compile] at hP₂
    rw [List.length_append, Expression.length_compile, Expression.length_compile] at hP₃
    obtain ⟨s1, p1, k1, r1, m1⟩ := ih₁ t x p c hx (by omega) hP₁ hs hp hr
    have hr1 : Represents A base σ (run w P e₁.length c) := hr.congr (r1 15 (Or.inr rfl)) m1
    obtain ⟨s2, p2, k2, r2, m2⟩ := ih₂ (t + 1) y (p + e₁.length) _ hy (by omega) hP₂ s1 p1 hr1
    set c₂ := run w P e₂.length (run w P e₁.length c) with hc₂
    have k2t : c₂.registers (register t) = x := by
      have ht' : ((register t : Fin 16) : ℕ) < t + 1 :=
        lt_of_eq_of_lt (register_val (by omega)) (Nat.lt_succ_self t)
      rw [r2 (register t) (Or.inl ht'), k1]
    have hq : c₂.pc = p + (e₁.length + e₂.length) := by omega
    obtain ⟨s3, p3, r3, m3⟩ := step_op_fields s2
      (by rw [hq]; exact hP₃.get (i := 0) rfl) (by rw [k2t, k2]; exact hu) (bound_value hw hvM)
    simp only [Expression.length]
    rw [run_succ', run_add, ← hc₂]
    refine ⟨s3, by omega, by rw [r3, Function.update_self], fun a ha => ?_,
      by rw [m3, m2, m1]⟩
    rw [r3, Function.update_of_ne (ne_register (by omega) (by omega)), r2 a (by omega),
      r1 a ha]

end B0180.Ram
