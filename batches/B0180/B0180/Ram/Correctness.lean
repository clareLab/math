module

public import B0180.Ram.Simulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {w : ℕ} {P : List Instruction} {A M base : ℕ}

theorem compile_statement (hw : (base : ℤ) + (M + 1) * (A + 1) < 2 ^ (w - 1))
    {s : Statement} {σ σ' : State} {k : ℕ} (h : BigStep A M base s σ k σ') :
    ∀ (p : ℕ) (c : Configuration), Placed P p (s.compile A p) → c.status = .run → c.pc = p →
      Represents A base σ c →
      (run w P k c).status = .run ∧ (run w P k c).pc = p + s.length ∧
        Represents A base σ' (run w P k c) := by
  have h02 : (0 : Fin 16) ≠ 2 := by decide
  have h10 : (1 : Fin 16) ≠ 0 := by decide
  have h12 : (1 : Fin 16) ≠ 2 := by decide
  have h150 : (15 : Fin 16) ≠ 0 := by decide
  have h152 : (15 : Fin 16) ≠ 2 := by decide
  induction h with
  | skip σ =>
    intro p c _ hs hp hr
    exact ⟨hs, by simp [run_zero, hp, Statement.length], hr⟩
  | @write j e₁ e₂ σ i v h₁ h₂ d₁ d₂ hj hi hiM =>
    intro p c hP hs hp hr
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    simp only [Int.toNat_natCast]
    have hmM : m ≤ M := by exact_mod_cast hiM
    simp only [Statement.compile] at hP
    obtain ⟨hP₁₂, hP₃⟩ := placed_append.mp hP
    obtain ⟨hP₁, hP₂⟩ := placed_append.mp hP₁₂
    rw [Expression.length_compile] at hP₂
    rw [List.length_append, Expression.length_compile, Expression.length_compile] at hP₃
    obtain ⟨s1, p1, k1, r1, m1⟩ := compile_expression hw e₁ 0 m p c h₁ (by omega) hP₁ hs hp hr
    have hr1 := hr.congr (r1 15 (Or.inr rfl)) m1
    obtain ⟨s2, p2, k2, r2, m2⟩ :=
      compile_expression hw e₂ 1 v (p + e₁.length) _ h₂ (by omega) hP₂ s1 p1 hr1
    rw [register_zero] at k1
    rw [register_one] at k2
    set c₂ := run w P e₂.length (run w P e₁.length c) with hc₂
    have v20 : c₂.registers 0 = m := by rw [r2 0 (Or.inl (by decide)), k1]
    have v215 : c₂.registers 15 = base := by rw [r2 15 (Or.inr rfl), r1 15 (Or.inr rfl), hr.1]
    obtain ⟨hmA, hmAj, hmAjb, hAw, hjw⟩ := bound_address hw hmM hj
    have hq : c₂.pc = p + (e₁.length + e₂.length) := by omega
    obtain ⟨s3, p3, r3, m3⟩ := step_const_fields s2
      (by rw [hq]; exact hP₃.get (i := 0) rfl) hAw
    set c₃ := step w P c₂ with hc₃
    have v30 : c₃.registers 0 = m := by rw [r3, Function.update_of_ne h02, v20]
    have v32 : c₃.registers 2 = A := by rw [r3, Function.update_self]
    obtain ⟨s4, p4, r4, m4⟩ := step_op_fields s3
      (by rw [p3, hq]; exact hP₃.get (i := 1) rfl) (by rw [v30, v32]; rfl) hmA
    set c₄ := step w P c₃ with hc₄
    obtain ⟨s5, p5, r5, m5⟩ := step_const_fields s4
      (by rw [p4, p3, hq]; exact hP₃.get (i := 2) rfl) hjw
    set c₅ := step w P c₄ with hc₅
    have v50 : c₅.registers 0 = m * A := by
      rw [r5, Function.update_of_ne h02, r4, Function.update_self]
    have v52 : c₅.registers 2 = j := by rw [r5, Function.update_self]
    obtain ⟨s6, p6, r6, m6⟩ := step_op_fields s5
      (by rw [p5, p4, p3, hq]; exact hP₃.get (i := 3) rfl) (by rw [v50, v52]; rfl) hmAj
    set c₆ := step w P c₅ with hc₆
    have v60 : c₆.registers 0 = m * A + j := by rw [r6, Function.update_self]
    have v615 : c₆.registers 15 = base := by
      rw [r6, Function.update_of_ne h150, r5, Function.update_of_ne h152, r4,
        Function.update_of_ne h150, r3, Function.update_of_ne h152, v215]
    obtain ⟨s7, p7, r7, m7⟩ := step_op_fields s6
      (by rw [p6, p5, p4, p3, hq]; exact hP₃.get (i := 4) rfl) (by rw [v60, v615]; rfl) hmAjb
    set c₇ := step w P c₆ with hc₇
    have v70 : c₇.registers 0 = m * A + j + base := by rw [r7, Function.update_self]
    have v71 : c₇.registers 1 = v := by
      rw [r7, Function.update_of_ne h10, r6, Function.update_of_ne h10, r5,
        Function.update_of_ne h12, r4, Function.update_of_ne h10, r3, Function.update_of_ne h12,
        k2]
    have v715 : c₇.registers 15 = base := by rw [r7, Function.update_of_ne h150, v615]
    obtain ⟨s8, p8, r8, m8⟩ := step_store_fields (w := w) s7
      (by rw [p7, p6, p5, p4, p3, hq]; exact hP₃.get (i := 5) rfl) (by rw [v70]; positivity)
    have hrun : run w P (e₁.length + e₂.length + 6) c = step w P c₇ := by
      rw [show e₁.length + e₂.length + 6 = e₁.length + e₂.length + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        run_succ', run_succ', run_succ', run_succ', run_succ', run_succ', run_add, hc₇, hc₆, hc₅,
        hc₄, hc₃, hc₂]
    simp only [Statement.length]
    rw [hrun]
    refine ⟨s8, by omega, by rw [r8, v715], fun a ha => ?_, fun j' hj' i' => ?_⟩
    · have hne : a ≠ base + m * A + j := by omega
      rw [m8, v70, toNat_address, Function.update_of_ne hne, m7, m6, m5, m4, m3, m2, m1]
      exact hr.2.1 a ha
    · rw [m8, v70, toNat_address, v71]
      show _ = Function.update σ.arrays j (Function.update (σ.arrays j) m v) j' i'
      by_cases he : i' = m ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := he
        rw [Function.update_self, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (fun e => he (address_injective hj' hj e)), m7, m6, m5, m4, m3,
          m2, m1, hr.2.2 j' hj' i']
        by_cases hjj : j' = j
        · subst hjj
          rw [Function.update_self, Function.update_of_ne (fun e => he ⟨e, rfl⟩)]
        · rw [Function.update_of_ne hjj]
  | @writeMemory e₁ e₂ σ i v h₁ h₂ d₁ d₂ hi hb =>
    intro p c hP hs hp hr
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    simp only [Int.toNat_natCast]
    have hmb : m < base := by exact_mod_cast hb
    simp only [Statement.compile] at hP
    obtain ⟨hP₁₂, hP₃⟩ := placed_append.mp hP
    obtain ⟨hP₁, hP₂⟩ := placed_append.mp hP₁₂
    rw [Expression.length_compile] at hP₂
    rw [List.length_append, Expression.length_compile, Expression.length_compile] at hP₃
    obtain ⟨s1, p1, k1, r1, m1⟩ := compile_expression hw e₁ 0 m p c h₁ (by omega) hP₁ hs hp hr
    have hr1 := hr.congr (r1 15 (Or.inr rfl)) m1
    obtain ⟨s2, p2, k2, r2, m2⟩ :=
      compile_expression hw e₂ 1 v (p + e₁.length) _ h₂ (by omega) hP₂ s1 p1 hr1
    rw [register_zero] at k1
    rw [register_one] at k2
    set c₂ := run w P e₂.length (run w P e₁.length c) with hc₂
    have v20 : c₂.registers 0 = m := by rw [r2 0 (Or.inl (by decide)), k1]
    have hq : c₂.pc = p + (e₁.length + e₂.length) := by omega
    obtain ⟨s3, p3, r3, m3⟩ := step_store_fields (w := w) s2
      (by rw [hq]; exact hP₃.get (i := 0) rfl) (by rw [v20]; positivity)
    simp only [Statement.length]
    rw [run_succ', run_add, ← hc₂]
    refine ⟨s3, by omega, by rw [r3, r2 15 (Or.inr rfl), r1 15 (Or.inr rfl), hr.1],
      fun a ha => ?_, fun j' hj' i' => ?_⟩
    · rw [m3, v20, Int.toNat_natCast, k2, m2, m1]
      show _ = Function.update σ.memory m v a
      by_cases ham : a = m
      · subst ham
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne ham, Function.update_of_ne ham]
        exact hr.2.1 a ha
    · have hne : base + i' * A + j' ≠ m := by omega
      rw [m3, v20, Int.toNat_natCast, Function.update_of_ne hne, m2, m1]
      exact hr.2.2 j' hj' i'
  | @seq s₁ s₂ σ σ₁ σ₂ k₁ k₂ h₁ h₂ ih₁ ih₂ =>
    intro p c hP hs hp hr
    simp only [Statement.compile] at hP
    obtain ⟨hP₁, hP₂⟩ := placed_append.mp hP
    rw [Statement.length_compile] at hP₂
    obtain ⟨s1, p1, r1⟩ := ih₁ p c hP₁ hs hp hr
    obtain ⟨s2, p2, r2⟩ := ih₂ (p + s₁.length) _ hP₂ s1 p1 r1
    rw [run_add]
    exact ⟨s2, by simp only [Statement.length]; omega, r2⟩
  | @iteTrue e s₁ s₂ σ σ' v k he hv de h ih =>
    intro p c hP hs hp hr
    simp only [Statement.compile] at hP
    obtain ⟨h4, hS1⟩ := placed_append.mp hP
    obtain ⟨h3, -⟩ := placed_append.mp h4
    obtain ⟨h2, -⟩ := placed_append.mp h3
    obtain ⟨hE, hJ1⟩ := placed_append.mp h2
    have hS1' := hS1.of_eq (q := p + e.length + 1 + s₂.length + 1) (by
      simp only [List.length_append, Expression.length_compile, Statement.length_compile,
        List.length_singleton]
      omega)
    rw [Expression.length_compile] at hJ1
    obtain ⟨s1, p1, k1, r1, m1⟩ := compile_expression hw e 0 v p c he (by omega) hE hs hp hr
    rw [register_zero] at k1
    set c₁ := run w P e.length c with hc₁
    obtain ⟨s2, p2, r2, m2⟩ := step_jnz_fields (w := w) s1 (by rw [p1]; exact hJ1.get (i := 0) rfl)
    rw [k1, ite_eq_right hv] at p2
    obtain ⟨s3, p3, r3⟩ := ih _ (step w P c₁) hS1' s2 p2
      (hr.congr (by rw [r2, r1 15 (Or.inr rfl)]) (by rw [m2, m1]))
    rw [run_add, run_add, run_one, ← hc₁]
    exact ⟨s3, by simp only [Statement.length]; omega, r3⟩
  | @iteFalse e s₁ s₂ σ σ' k he de h ih =>
    intro p c hP hs hp hr
    simp only [Statement.compile] at hP
    obtain ⟨h4, -⟩ := placed_append.mp hP
    obtain ⟨h3, hJ2⟩ := placed_append.mp h4
    obtain ⟨h2, hS2⟩ := placed_append.mp h3
    obtain ⟨hE, hJ1⟩ := placed_append.mp h2
    have hS2' := hS2.of_eq (q := p + e.length + 1) (by
      simp only [List.length_append, Expression.length_compile, List.length_singleton]
      omega)
    have hJ2' := hJ2.of_eq (q := p + e.length + 1 + s₂.length) (by
      simp only [List.length_append, Expression.length_compile, Statement.length_compile,
        List.length_singleton]
      omega)
    rw [Expression.length_compile] at hJ1
    obtain ⟨s1, p1, k1, r1, m1⟩ := compile_expression hw e 0 0 p c he (by omega) hE hs hp hr
    rw [register_zero] at k1
    set c₁ := run w P e.length c with hc₁
    obtain ⟨s2, p2, r2, m2⟩ := step_jnz_fields (w := w) s1 (by rw [p1]; exact hJ1.get (i := 0) rfl)
    rw [k1, ite_eq_left rfl] at p2
    have p2' : (step w P c₁).pc = p + e.length + 1 := by omega
    obtain ⟨s3, p3, r3⟩ := ih _ (step w P c₁) hS2' s2 p2'
      (hr.congr (by rw [r2, r1 15 (Or.inr rfl)]) (by rw [m2, m1]))
    obtain ⟨s4, p4, r4, m4⟩ := step_jmp_fields (w := w) s3 (by rw [p3]; exact hJ2'.get (i := 0) rfl)
    rw [run_succ', run_add, run_add, run_one, ← hc₁]
    exact ⟨s4, by simp only [Statement.length]; omega, r3.congr (by rw [r4]) (by rw [m4])⟩
  | @loopExit e s σ he de =>
    intro p c hP hs hp hr
    simp only [Statement.compile] at hP
    obtain ⟨h3, -⟩ := placed_append.mp hP
    obtain ⟨h2, -⟩ := placed_append.mp h3
    obtain ⟨hE, hJ⟩ := placed_append.mp h2
    rw [Expression.length_compile] at hJ
    obtain ⟨s1, p1, k1, r1, m1⟩ := compile_expression hw e 0 0 p c he (by omega) hE hs hp hr
    rw [register_zero] at k1
    set c₁ := run w P e.length c with hc₁
    obtain ⟨s2, p2, r2, m2⟩ := step_jnz_fields (w := w) s1 (by rw [p1]; exact hJ.get (i := 0) rfl)
    rw [k1, ite_eq_left rfl] at p2
    obtain ⟨s3, p3, r3, m3⟩ :=
      step_jmp_fields (w := w) s2 (by rw [p2, p1]; exact hJ.get (i := 1) rfl)
    rw [show e.length + 2 = e.length + 1 + 1 by omega, run_succ', run_succ', ← hc₁]
    exact ⟨s3, by simp only [Statement.length]; omega,
      hr.congr (by rw [r3, r2, r1 15 (Or.inr rfl)]) (by rw [m3, m2, m1])⟩
  | @loopStep e s σ σ₁ σ₂ v k k' he hv de h₁ h₂ ih₁ ih₂ =>
    intro p c hP hs hp hr
    have hP₀ := hP
    simp only [Statement.compile] at hP
    obtain ⟨h3, hB⟩ := placed_append.mp hP
    obtain ⟨h2, hS⟩ := placed_append.mp h3
    obtain ⟨hE, hJ⟩ := placed_append.mp h2
    have hS' := hS.of_eq (q := p + e.length + 2) (by
      simp only [List.length_append, Expression.length_compile, List.length_cons,
        List.length_nil]
      omega)
    have hB' := hB.of_eq (q := p + e.length + 2 + s.length) (by
      simp only [List.length_append, Expression.length_compile, Statement.length_compile,
        List.length_cons, List.length_nil]
      omega)
    rw [Expression.length_compile] at hJ
    obtain ⟨s1, p1, k1, r1, m1⟩ := compile_expression hw e 0 v p c he (by omega) hE hs hp hr
    rw [register_zero] at k1
    set c₁ := run w P e.length c with hc₁
    obtain ⟨s2, p2, r2, m2⟩ := step_jnz_fields (w := w) s1 (by rw [p1]; exact hJ.get (i := 0) rfl)
    rw [k1, ite_eq_right hv] at p2
    obtain ⟨s3, p3, r3⟩ := ih₁ _ (step w P c₁) hS' s2 p2
      (hr.congr (by rw [r2, r1 15 (Or.inr rfl)]) (by rw [m2, m1]))
    obtain ⟨s4, p4, r4, m4⟩ := step_jmp_fields (w := w) s3 (by rw [p3]; exact hB'.get (i := 0) rfl)
    obtain ⟨s5, p5, r5⟩ := ih₂ p _ hP₀ s4 p4 (r3.congr (by rw [r4]) (by rw [m4]))
    rw [run_add, run_succ', run_add, run_add, run_one, ← hc₁]
    exact ⟨s5, p5, r5⟩

theorem run_program {d n k : ℕ} {s : Statement} {σ' : State} {c : Configuration}
    (hw : ((2 + 2 * d * n : ℕ) : ℤ) + (M + 1) * (A + 1) < 2 ^ (w - 1))
    (hd : (d : ℤ) < 2 ^ (w - 1)) (hn : (n : ℤ) < 2 ^ (w - 1))
    (hs : c.status = .run) (hp : c.pc = 0) (h0 : c.memory 0 = d) (h1 : c.memory 1 = n)
    (hz : ∀ a, 2 + d * n ≤ a → c.memory a = 0)
    (h : BigStep A M (2 + 2 * d * n) s ⟨c.memory, fun _ _ => 0⟩ k σ') :
    (run w (program A s) (8 + k + 1) c).status = .halt ∧
      ∀ a < 2 + 2 * d * n, (run w (program A s) (8 + k + 1) c).memory a = σ'.memory a := by
  have hpl : Placed (program A s) 0 ([.const 0 0, .load 0 0, .const 1 1, .load 1 1,
      .op .mul 0 0 1, .const 1 2, .op .mul 0 0 1, .op .add 15 0 1] ++ s.compile A 8 ++
      [.halt]) := placed_self _
  obtain ⟨h12, hH⟩ := placed_append.mp hpl
  obtain ⟨hPro, hS⟩ := placed_append.mp h12
  have hS' := hS.of_eq (q := 8) rfl
  have hH' := hH.of_eq (q := 8 + s.length) (by
    simp only [List.length_append, Statement.length_compile, List.length_cons,
      List.length_nil]
    omega)
  have hdn : (0 : ℤ) ≤ (d : ℤ) * n := by positivity
  have hw0 : ((2 + 2 * d * n : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : (0 : ℤ) ≤ (M + 1) * (A + 1) := by positivity
    linarith
  push_cast at hw0
  have b0 : |(0 : ℤ)| < 2 ^ (w - 1) := by rw [abs_zero]; positivity
  have b1 : |(1 : ℤ)| < 2 ^ (w - 1) := by rw [abs_one]; nlinarith
  have b2 : |(2 : ℤ)| < 2 ^ (w - 1) := by rw [abs_two]; nlinarith
  have bd : |(d : ℤ)| < 2 ^ (w - 1) := by rw [abs_of_nonneg (by positivity)]; exact hd
  have bn : |(n : ℤ)| < 2 ^ (w - 1) := by rw [abs_of_nonneg (by positivity)]; exact hn
  have bdn : |(d : ℤ) * n| < 2 ^ (w - 1) := by rw [abs_of_nonneg hdn]; nlinarith
  have bdn2 : |(d : ℤ) * n * 2| < 2 ^ (w - 1) := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have bdn22 : |(d : ℤ) * n * 2 + 2| < 2 ^ (w - 1) := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have n01 : (0 : Fin 16) ≠ 1 := by decide
  have n10 : (1 : Fin 16) ≠ 0 := by decide
  have n150 : (15 : Fin 16) ≠ 0 := by decide
  have n151 : (15 : Fin 16) ≠ 1 := by decide
  obtain ⟨s1, p1, r1, m1⟩ := step_const_fields (w := w) hs
    (by rw [hp]; exact hPro.get (i := 0) rfl) b0
  set c₁ := step w (program A s) c with hc₁
  have hl1 : c₁.memory (c₁.registers 0).toNat = d := by
    rw [r1, Function.update_self, m1]; exact h0
  obtain ⟨s2, p2, r2, m2⟩ := step_load_fields s1
    (by rw [p1, hp]; exact hPro.get (i := 1) rfl)
    (le_of_eq (by rw [r1, Function.update_self])) (by rw [hl1]; exact bd)
  set c₂ := step w (program A s) c₁ with hc₂
  obtain ⟨s3, p3, r3, m3⟩ := step_const_fields s2
    (by rw [p2, p1, hp]; exact hPro.get (i := 2) rfl) b1
  set c₃ := step w (program A s) c₂ with hc₃
  have hl3 : c₃.memory (c₃.registers 1).toNat = n := by
    rw [r3, Function.update_self, m3, m2, m1]; exact h1
  obtain ⟨s4, p4, r4, m4⟩ := step_load_fields s3
    (by rw [p3, p2, p1, hp]; exact hPro.get (i := 3) rfl)
    (by rw [r3, Function.update_self]; decide) (by rw [hl3]; exact bn)
  set c₄ := step w (program A s) c₃ with hc₄
  have v40 : c₄.registers 0 = d := by
    rw [r4, Function.update_of_ne n01, r3, Function.update_of_ne n01, r2, Function.update_self,
      hl1]
  have v41 : c₄.registers 1 = n := by rw [r4, Function.update_self, hl3]
  obtain ⟨s5, p5, r5, m5⟩ := step_op_fields s4
    (by rw [p4, p3, p2, p1, hp]; exact hPro.get (i := 4) rfl) (by rw [v40, v41]; rfl) bdn
  set c₅ := step w (program A s) c₄ with hc₅
  obtain ⟨s6, p6, r6, m6⟩ := step_const_fields s5
    (by rw [p5, p4, p3, p2, p1, hp]; exact hPro.get (i := 5) rfl) b2
  set c₆ := step w (program A s) c₅ with hc₆
  have v60 : c₆.registers 0 = d * n := by
    rw [r6, Function.update_of_ne n01, r5, Function.update_self]
  have v61 : c₆.registers 1 = 2 := by rw [r6, Function.update_self]
  obtain ⟨s7, p7, r7, m7⟩ := step_op_fields s6
    (by rw [p6, p5, p4, p3, p2, p1, hp]; exact hPro.get (i := 6) rfl) (by rw [v60, v61]; rfl)
    bdn2
  set c₇ := step w (program A s) c₆ with hc₇
  have v70 : c₇.registers 0 = d * n * 2 := by rw [r7, Function.update_self]
  have v71 : c₇.registers 1 = 2 := by rw [r7, Function.update_of_ne n10, v61]
  obtain ⟨s8, p8, r8, m8⟩ := step_op_fields s7
    (by rw [p7, p6, p5, p4, p3, p2, p1, hp]; exact hPro.get (i := 7) rfl)
    (by rw [v70, v71]; rfl) bdn22
  set c₈ := step w (program A s) c₇ with hc₈
  have hm8 : c₈.memory = c.memory := by rw [m8, m7, m6, m5, m4, m3, m2, m1]
  have hr8 : Represents A (2 + 2 * d * n) ⟨c.memory, fun _ _ => 0⟩ c₈ := by
    refine ⟨?_, fun a _ => congrFun hm8 a, fun j _ i => ?_⟩
    · rw [r8, Function.update_self]
      push_cast
      ring
    · rw [hm8]
      exact hz _ (by nlinarith)
  have hpc8 : c₈.pc = 8 := by omega
  obtain ⟨t1, t2, t3⟩ := compile_statement hw h 8 c₈ hS' s8 hpc8 hr8
  have hrun8 : run w (program A s) 8 c = c₈ := by
    rw [hc₈, hc₇, hc₆, hc₅, hc₄, hc₃, hc₂, hc₁]
    rfl
  have hhalt := step_halt (w := w) t1 (by rw [t2]; exact hH'.get (i := 0) rfl)
  rw [run_succ', run_add, hrun8, hhalt]
  exact ⟨rfl, fun a ha => t3.2.1 a ha⟩

end B0180.Ram
