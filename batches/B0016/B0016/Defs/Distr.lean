module

public import B0016.Statements.Basic
public import B0016.Statements.Sampler
public import B0016.Defs.Basic

@[expose] public section

namespace B0016

open B0016.Statements

def marg₁ {α β : Type} [Fintype β] (p : α × β → ℝ) : α → ℝ := fun a => ∑ b, p (a, b)

def marg₂ {α β : Type} [Fintype α] (p : α × β → ℝ) : β → ℝ := fun b => ∑ a, p (a, b)

noncomputable def mi {α β : Type} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  entropy (marg₁ p) + entropy (marg₂ p) - entropy p

noncomputable def tvd {α : Type} [Fintype α] (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

def IsDistr {α : Type} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def prodDistr {α β : Type} (p : α → ℝ) (q : β → ℝ) : α × β → ℝ := fun x => p x.1 * q x.2

noncomputable def fid {α : Type} [Fintype α] (p q : α → ℝ) : ℝ := ∑ a, √(p a * q a)

noncomputable def uniform (α : Type) [Fintype α] : α → ℝ := fun _ => 1 / Fintype.card α

noncomputable def outDistr (A : Approximator) (C : Sampler) : (Fin C.out.length → Bool) → ℝ :=
  fun y => prob A C (List.ofFn y)

noncomputable def sEnt (A : Approximator) (C : Sampler) : ℝ := entropy (outDistr A C)

end B0016
