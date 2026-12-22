module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0017.Statements

noncomputable section

abbrev Cube := Fin 4 × Fin 4 × Fin 4

def logIndex {I G : Type} [AddCommGroup G] (p : ℕ) (H : I → AddSubgroup G) (s : Finset I) : ℝ :=
  (Real.log (Nat.card G) - Real.log (Nat.card ↥(s.inf H))) / Real.log p

def IsRepresentable {I : Type} (p : ℕ) (h : Finset I → ℝ) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M) (_ : Module (ZMod p) M)
    (U : I → Submodule (ZMod p) M), h = logIndex p fun i => (U i).toAddSubgroup

abbrev Bits3 := Fin 2 × Fin 2 × Fin 2

def GF2Linearizable {I E : Type} [AddCommGroup E] (H : I → AddSubgroup (Cube × E)) : Prop :=
  ∃ (_ : Module (ZMod 2) ((Bits3 × Bits3) × E)) (f : Cube × E ≃ (Bits3 × Bits3) × E)
    (U : I → Submodule (ZMod 2) ((Bits3 × Bits3) × E)), ∀ i x, f x ∈ U i ↔ x ∈ H i

end

end B0017.Statements
