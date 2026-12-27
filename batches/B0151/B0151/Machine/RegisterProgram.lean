module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace B0151

inductive RegisterProgram : Type
  | increment (r : ℕ)
  | decrement (r : ℕ)
  | seq (p q : RegisterProgram)
  | whileNonzero (r : ℕ) (p : RegisterProgram)

namespace RegisterProgram

inductive Exec : RegisterProgram → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | increment (r : ℕ) (σ : ℕ → ℕ) : Exec (increment r) σ (Function.update σ r (σ r + 1))
  | decrement (r : ℕ) (σ : ℕ → ℕ) : Exec (decrement r) σ (Function.update σ r (σ r - 1))
  | seq {p q : RegisterProgram} {σ τ ρ : ℕ → ℕ} : Exec p σ τ → Exec q τ ρ → Exec (seq p q) σ ρ
  | whileZero {r : ℕ} {p : RegisterProgram} {σ : ℕ → ℕ} : σ r = 0 → Exec (whileNonzero r p) σ σ
  | whileStep {r : ℕ} {p : RegisterProgram} {σ τ ρ : ℕ → ℕ} : σ r ≠ 0 → Exec p σ τ →
      Exec (whileNonzero r p) τ ρ → Exec (whileNonzero r p) σ ρ

def registers : RegisterProgram → Finset ℕ
  | increment r => {r}
  | decrement r => {r}
  | seq p q => p.registers ∪ q.registers
  | whileNonzero r p => insert r p.registers

def size : RegisterProgram → ℕ
  | increment _ => 0
  | decrement _ => 0
  | seq p q => p.size + q.size + 1
  | whileNonzero _ p => p.size + 1

theorem exec_increment {r : ℕ} {σ τ : ℕ → ℕ} :
    Exec (increment r) σ τ ↔ τ = Function.update σ r (σ r + 1) := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Exec.increment r σ

theorem exec_decrement {r : ℕ} {σ τ : ℕ → ℕ} :
    Exec (decrement r) σ τ ↔ τ = Function.update σ r (σ r - 1) := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Exec.decrement r σ

theorem exec_seq {p q : RegisterProgram} {σ ρ : ℕ → ℕ} :
    Exec (seq p q) σ ρ ↔ ∃ τ, Exec p σ τ ∧ Exec q τ ρ := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 => exact ⟨_, h1, h2⟩
  · rintro ⟨τ, h1, h2⟩
    exact Exec.seq h1 h2

theorem exec_whileNonzero {r : ℕ} {p : RegisterProgram} {σ ρ : ℕ → ℕ} :
    Exec (whileNonzero r p) σ ρ ↔
      (σ r = 0 ∧ ρ = σ) ∨ (σ r ≠ 0 ∧ ∃ τ, Exec p σ τ ∧ Exec (whileNonzero r p) τ ρ) := by
  constructor
  · intro h
    cases h with
    | whileZero h => exact Or.inl ⟨h, rfl⟩
    | whileStep h h1 h2 => exact Or.inr ⟨h, _, h1, h2⟩
  · rintro (⟨h, rfl⟩ | ⟨h, τ, h1, h2⟩)
    · exact Exec.whileZero h
    · exact Exec.whileStep h h1 h2

theorem Exec.determ {p : RegisterProgram} {σ τ τ' : ℕ → ℕ} (h : Exec p σ τ)
    (h' : Exec p σ τ') : τ = τ' := by
  induction h generalizing τ' with
  | increment r σ => exact (exec_increment.mp h').symm
  | decrement r σ => exact (exec_decrement.mp h').symm
  | seq _ _ ih1 ih2 =>
    obtain ⟨_, h1, h2⟩ := exec_seq.mp h'
    exact ih2 ((ih1 h1).symm ▸ h2)
  | whileZero h0 =>
    rcases exec_whileNonzero.mp h' with ⟨_, rfl⟩ | ⟨h1, -⟩
    · rfl
    · exact absurd h0 h1
  | whileStep h0 _ _ ih1 ih2 =>
    rcases exec_whileNonzero.mp h' with ⟨h1, -⟩ | ⟨_, _, h1, h2⟩
    · exact absurd h1 h0
    · exact ih2 ((ih1 h1).symm ▸ h2)

theorem Exec.frame {p : RegisterProgram} {σ τ : ℕ → ℕ} (h : Exec p σ τ) {r : ℕ}
    (hr : r ∉ p.registers) : τ r = σ r := by
  induction h with
  | increment s σ =>
    exact Function.update_of_ne (fun e => hr (by rw [e]; exact Finset.mem_singleton_self s)) _ _
  | decrement s σ =>
    exact Function.update_of_ne (fun e => hr (by rw [e]; exact Finset.mem_singleton_self s)) _ _
  | seq _ _ ih1 ih2 =>
    simp only [registers, Finset.mem_union, not_or] at hr
    rw [ih2 hr.2, ih1 hr.1]
  | whileZero _ => rfl
  | whileStep _ _ _ ih1 ih2 =>
    rw [ih2 hr, ih1 fun h => hr (Finset.mem_insert_of_mem h)]

end RegisterProgram

end B0151
