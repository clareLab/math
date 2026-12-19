module

public import B0023.Statements.Basic
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace B0027.Statements
open Finset B0023.Statements

structure StrongCompression {Z H : Type} (I : Type) [Fintype I] (test : Z → H → Prop) (k : ℕ)
    extends Compression I test k where
  fixed : ∀ s t, (∃ h, Agrees test s h) → (∀ i, keep s i ⊆ t i) → (∀ i, t i ⊆ s i) →
    keep t = keep s

variable {D H : Type}

def fitsOf (eval : H → D → Bool) (z : D × Bool) (h : H) : Prop := eval h z.1 = z.2

def family [Fintype D] [DecidableEq D] [Fintype H] (eval : H → D → Bool) : Finset (Finset D) :=
  univ.image fun h => univ.filter fun x => eval h x = true

def vcDimOf [Fintype D] [DecidableEq D] [Fintype H] (eval : H → D → Bool) : ℕ :=
  (family eval).vcDim

def Realisable (eval : H → D → Bool) {k : ℕ} (S : Fin k → D × Bool) : Prop :=
  ∃ h, ∀ j, fitsOf eval (S j) h

def Neighbour {k : ℕ} (S T : Fin k → D × Bool) : Prop :=
  (∀ j, (T j).1 = (S j).1) ∧ ∃ j, (T j).2 ≠ (S j).2 ∧ ∀ l, l ≠ j → (T l).2 = (S l).2

def IsHollowStar (eval : H → D → Bool) {k : ℕ} (S : Fin k → D × Bool) : Prop :=
  ¬ Realisable eval S ∧ ∀ T, Neighbour S T → Realisable eval T

def HollowStarNumber (eval : H → D → Bool) (m : ℕ) : Prop :=
  (∃ S : Fin m → D × Bool, IsHollowStar eval S) ∧
    ∀ (k : ℕ) (S : Fin k → D × Bool), IsHollowStar eval S → k ≤ m

def tupleEval {ι : Type} (size : ι → ℕ) (h : ∀ i, Fin (size i)) (x : Σ i, Fin (size i)) :
    Bool :=
  decide (x.2 = h x.1)

abbrev sizeA (m : ℕ) : Fin m → ℕ := fun _ => m

abbrev evalA (m : ℕ) := tupleEval (sizeA m)

abbrev sizeB (m : ℕ) : Fin 1 ⊕ Fin (m - 1) → ℕ := Sum.elim (fun _ => m) (fun _ => 2)

abbrev evalB (m : ℕ) := tupleEval (sizeB m)

end B0027.Statements
