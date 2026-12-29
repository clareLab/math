module

public import B0180.Ram.Correctness

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {A M base : ℕ}

def Spec (A M base : ℕ) (s : Statement) (P Q : State → Prop) (T : ℕ) : Prop :=
  ∀ σ, P σ → ∃ k σ', BigStep A M base s σ k σ' ∧ k ≤ T ∧ Q σ'

def Expression.var (k : ℕ) : Expression := .cell 0 (.const k)

def Statement.assign (k : ℕ) (e : Expression) : Statement := .write 0 (.const k) e

namespace Spec

variable {s s₁ s₂ : Statement} {P P' Q Q' R : State → Prop} {T T' T₁ T₂ : ℕ}

theorem consequence (h : Spec A M base s P Q T) (hP : ∀ σ, P' σ → P σ)
    (hQ : ∀ σ, Q σ → Q' σ) (hT : T ≤ T') : Spec A M base s P' Q' T' := by
  intro σ hσ
  obtain ⟨k, σ', hk, hkT, hq⟩ := h σ (hP σ hσ)
  exact ⟨k, σ', hk, hkT.trans hT, hQ σ' hq⟩

theorem skip : Spec A M base .skip P P 0 := fun σ h => ⟨0, σ, .skip σ, le_rfl, h⟩

theorem seq (h₁ : Spec A M base s₁ P R T₁) (h₂ : Spec A M base s₂ R Q T₂) :
    Spec A M base (.seq s₁ s₂) P Q (T₁ + T₂) := by
  intro σ hσ
  obtain ⟨k₁, σ₁, hk₁, hT₁, hR⟩ := h₁ σ hσ
  obtain ⟨k₂, σ₂, hk₂, hT₂, hQ⟩ := h₂ σ₁ hR
  exact ⟨k₁ + k₂, σ₂, .seq hk₁ hk₂, by omega, hQ⟩

theorem write {j : ℕ} {e₁ e₂ : Expression} (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14)
    (hj : j < A)
    (h : ∀ σ, P σ → ∃ i v, e₁.eval A M base σ = some i ∧ e₂.eval A M base σ = some v ∧ 0 ≤ i ∧
      i ≤ M ∧
      Q { σ with arrays := Function.update σ.arrays j (Function.update (σ.arrays j) i.toNat v) }) :
    Spec A M base (.write j e₁ e₂) P Q (e₁.length + e₂.length + 6) := by
  intro σ hσ
  obtain ⟨i, v, h₁, h₂, hi, hiM, hQ⟩ := h σ hσ
  exact ⟨_, _, .write h₁ h₂ d₁ d₂ hj hi hiM, le_rfl, hQ⟩

theorem writeMemory {e₁ e₂ : Expression} (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14)
    (h : ∀ σ, P σ → ∃ i v, e₁.eval A M base σ = some i ∧ e₂.eval A M base σ = some v ∧ 0 ≤ i ∧
      i < base ∧ Q { σ with memory := Function.update σ.memory i.toNat v }) :
    Spec A M base (.writeMemory e₁ e₂) P Q (e₁.length + e₂.length + 1) := by
  intro σ hσ
  obtain ⟨i, v, h₁, h₂, hi, hib, hQ⟩ := h σ hσ
  exact ⟨_, _, .writeMemory h₁ h₂ d₁ d₂ hi hib, le_rfl, hQ⟩

theorem ite {e : Expression} (de : e.depth ≤ 15)
    (hev : ∀ σ, P σ → ∃ v, e.eval A M base σ = some v)
    (h₁ : Spec A M base s₁ (fun σ => P σ ∧ e.eval A M base σ ≠ some 0) Q T₁)
    (h₂ : Spec A M base s₂ (fun σ => P σ ∧ e.eval A M base σ = some 0) Q T₂) :
    Spec A M base (.ite e s₁ s₂) P Q (e.length + 1 + max T₁ T₂ + 1) := by
  intro σ hσ
  obtain ⟨v, hv⟩ := hev σ hσ
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨k, σ', hk, hkT, hq⟩ := h₂ σ ⟨hσ, hv⟩
    have := le_max_right T₁ T₂
    exact ⟨_, σ', .iteFalse hv de hk, by omega, hq⟩
  · obtain ⟨k, σ', hk, hkT, hq⟩ :=
      h₁ σ ⟨hσ, by rw [hv]; exact fun e => h0 (Option.some.inj e)⟩
    have := le_max_left T₁ T₂
    exact ⟨_, σ', .iteTrue hv h0 de hk, by omega, hq⟩

theorem loop {e : Expression} {I : State → Prop} {μ : State → ℕ} (de : e.depth ≤ 15)
    (hev : ∀ σ, I σ → ∃ v, e.eval A M base σ = some v)
    (hbody : ∀ m, Spec A M base s (fun σ => I σ ∧ e.eval A M base σ ≠ some 0 ∧ μ σ = m)
      (fun σ => I σ ∧ μ σ < m) T) :
    ∀ m, Spec A M base (.loop e s) (fun σ => I σ ∧ μ σ ≤ m)
      (fun σ => I σ ∧ e.eval A M base σ = some 0) (m * (e.length + 2 + T) + e.length + 2) := by
  intro m
  induction m with
  | zero =>
    rintro σ ⟨hI, hμ⟩
    obtain ⟨v, hv⟩ := hev σ hI
    by_cases h0 : v = 0
    · subst h0
      exact ⟨_, σ, .loopExit hv de, by omega, hI, hv⟩
    · exfalso
      obtain ⟨k, σ', -, -, -, hlt⟩ :=
        hbody (μ σ) σ ⟨hI, by rw [hv]; exact fun e => h0 (Option.some.inj e), rfl⟩
      omega
  | succ m ih =>
    rintro σ ⟨hI, hμ⟩
    obtain ⟨v, hv⟩ := hev σ hI
    by_cases h0 : v = 0
    · subst h0
      exact ⟨_, σ, .loopExit hv de, by rw [Nat.succ_mul]; omega, hI, hv⟩
    · obtain ⟨k, σ₁, hk, hkT, hI₁, hlt⟩ :=
        hbody (μ σ) σ ⟨hI, by rw [hv]; exact fun e => h0 (Option.some.inj e), rfl⟩
      obtain ⟨k', σ₂, hk', hk'T, hQ⟩ := ih σ₁ ⟨hI₁, by omega⟩
      exact ⟨_, σ₂, .loopStep hv h0 de hk hk', by rw [Nat.succ_mul]; omega, hQ⟩

end Spec

section Evaluation

variable {σ : State}

theorem eval_const {v : ℤ} (h : |v| ≤ M) : (Expression.const v).eval A M base σ = some v := by
  simp [Expression.eval, h]

theorem eval_cell {j : ℕ} {e : Expression} {i : ℕ} (he : e.eval A M base σ = some (i : ℤ))
    (hj : j < A) (hi : i ≤ M) (hv : |σ.arrays j i| ≤ M) :
    (Expression.cell j e).eval A M base σ = some (σ.arrays j i) := by
  simp [Expression.eval, he, hj, hi, hv]

theorem eval_memory {e : Expression} {i : ℕ} (he : e.eval A M base σ = some (i : ℤ))
    (hi : i < base)
    (hv : |σ.memory i| ≤ M) : (Expression.memory e).eval A M base σ = some (σ.memory i) := by
  simp [Expression.eval, he, hi, hv]

theorem eval_op {o : Operation} {e₁ e₂ : Expression} {x y v : ℤ}
    (h₁ : e₁.eval A M base σ = some x) (h₂ : e₂.eval A M base σ = some y)
    (ho : o.eval x y = some v) (hv : |v| ≤ M) :
    (Expression.op o e₁ e₂).eval A M base σ = some v := by
  simp [Expression.eval, h₁, h₂, ho, hv]

theorem eval_var {k : ℕ} (hA : 0 < A) (hk : k ≤ M) (hv : |σ.arrays 0 k| ≤ M) :
    (Expression.var k).eval A M base σ = some (σ.arrays 0 k) :=
  eval_cell (eval_const (by rw [abs_of_nonneg (Int.natCast_nonneg k)]; exact_mod_cast hk)) hA hk hv

end Evaluation

theorem run_program_of_spec {w d n T : ℕ} {s : Statement} {c : Configuration}
    {Q : State → Prop}
    (hw : ((2 + 2 * d * n : ℕ) : ℤ) + (M + 1) * (A + 1) < 2 ^ (w - 1))
    (hd : (d : ℤ) < 2 ^ (w - 1)) (hn : (n : ℤ) < 2 ^ (w - 1))
    (hs : c.status = .run) (hp : c.pc = 0) (h0 : c.memory 0 = d) (h1 : c.memory 1 = n)
    (hz : ∀ a, 2 + d * n ≤ a → c.memory a = 0)
    (h : Spec A M (2 + 2 * d * n) s (fun σ => σ = ⟨c.memory, fun _ _ => 0⟩) Q T) :
    ∃ k ≤ T + 9, (run w (program A s) k c).status = .halt ∧
      ∃ σ', Q σ' ∧ ∀ a < 2 + 2 * d * n, (run w (program A s) k c).memory a = σ'.memory a := by
  obtain ⟨k, σ', hk, hkT, hq⟩ := h _ rfl
  obtain ⟨h₁, h₂⟩ := run_program hw hd hn hs hp h0 h1 hz hk
  exact ⟨8 + k + 1, by omega, h₁, σ', hq, h₂⟩

end B0180.Ram
