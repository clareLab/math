module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace B0017.Statements

open Finset Module

noncomputable section

section Rank

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

def dim (X : Submodule K V) : ℝ := finrank K X

def condDim (X Y : Submodule K V) : ℝ := dim (X ⊔ Y) - dim Y

def mutualDim (X Y : Submodule K V) : ℝ := dim X + dim Y - dim (X ⊔ Y)

def splitSlack (X U C : Submodule K V) : ℝ :=
  condDim X U + condDim X C - dim X + mutualDim U C

def triangleSlack (G X S : Submodule K V) : ℝ := condDim G X + condDim X S - condDim G S

def others {I : Type*} (A : I → Submodule K V) (i : I) : Submodule K V :=
  ⨆ j, ⨆ _ : j ≠ i, A j

end Rank

abbrev Subsets := Finset (Fin 8)

abbrev SetFunction := Subsets → ℝ

def ineqT {L : Type*} [SemilatticeSup L] {R : Type*} [AddCommGroup R]
    (h : L → R) (a b c d e f g x : L) : R :=
  let m := fun u v => h (u ⊔ v) - h v
  let i := fun u v => h u + h v - h (u ⊔ v)
  let s := d ⊔ e ⊔ f
  let u := a ⊔ b
  let v := a ⊔ c
  let w := b ⊔ c
  m x (g ⊔ c) - (
    (m x u + m x c - h x + i u c) + m x s + (m g x + m x s - m g s) +
    m d u + m e v + m f w + (h v + h w - h (u ⊔ c) - h c) +
    m d (g ⊔ c) + m e (g ⊔ b) + m f (g ⊔ a) + i g u +
    m g (d ⊔ c) + m g (e ⊔ b) + m g (f ⊔ a) +
    i x a + i g c + i b v + m b (g ⊔ v))

def setIneqT {R : Type*} [AddCommGroup R] (r : Subsets → R) : R :=
  ineqT r {0} {1} {2} {3} {4} {5} {6} {7}

def closedCone (P : SetFunction → Prop) : Set SetFunction :=
  closure {r | ∃ n : ℕ, ∃ a : Fin n → ℝ, ∃ h : Fin n → SetFunction,
    (∀ i, 0 ≤ a i ∧ P (h i)) ∧ r = ∑ i, a i • h i}

def IsRankFunction (r : SetFunction) : Prop :=
  ∃ (K V : Type) (_ : DivisionRing K) (_ : AddCommGroup V) (_ : Module K V)
    (_ : FiniteDimensional K V) (v : Fin 8 → Submodule K V),
    r = fun s => dim (s.sup v)

def entropy {Ω Y : Type} [Fintype Ω] [DecidableEq Y] (U : Ω → Y) : ℝ :=
  ∑ ω, (1 / Fintype.card Ω : ℝ) *
    (-Real.log ((univ.filter fun ω' => U ω' = U ω).card / Fintype.card Ω) / Real.log 2)

abbrev Cube := Fin 4 × Fin 4 × Fin 4

def witnessVar (i : Fin 8) (x : Cube) : Fin 4 × Fin 4 :=
  let (a, b, c) := x
  ![(a, 0), (b, 0), (c, 0), (a + b, 0), (a + c, 0), (b + c, 0), (a + b + c, 0),
    (a - b, c + c)] i

def witnessEntropy (s : Subsets) : ℝ :=
  entropy fun (x : Cube) (i : Fin 8) => if i ∈ s then witnessVar i x else 0

def atom (i : Fin 8) : SetFunction := fun s => if i ∈ s then 1 else 0

def balancedIneqT (g : SetFunction) : ℝ :=
  setIneqT g - ∑ i, setIneqT (atom i) * (g univ - g (univ.erase i))

def shiftedCone : Set SetFunction :=
  closure {v | ∃ (h : SetFunction) (d : Fin 8 → ℝ),
    h ∈ closedCone IsRankFunction ∧ v = h - ∑ i, d i • atom i}

def logIndex {I G : Type} [AddCommGroup G] (p : ℕ) (H : I → AddSubgroup G) (s : Finset I) : ℝ :=
  (Real.log (Nat.card G) - Real.log (Nat.card ↥(s.inf H))) / Real.log p

def IsFqCharacterizable (r : SetFunction) : Prop :=
  ∃ (K V : Type) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : FiniteDimensional K V) (_ : Finite V)
    (W : Fin 8 → Submodule K V), r = logIndex 2 fun i => (W i).toAddSubgroup

def IsAbelianCharacterizable (r : SetFunction) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (H : Fin 8 → AddSubgroup G),
    r = logIndex 2 H

def IsRepresentable {I : Type} (p : ℕ) (h : Finset I → ℝ) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M) (_ : Module (ZMod p) M)
    (U : I → Submodule (ZMod p) M), h = logIndex p fun i => (U i).toAddSubgroup

def IsMixedRepresentable {I : Type} (h : Finset I → ℝ) : Prop :=
  IsRepresentable 2 h ∨
    ∃ f g, IsRepresentable 2 f ∧ (IsRepresentable 2 g ∨ IsRepresentable 7 g) ∧ h = f + g

abbrev Bits3 := Fin 2 × Fin 2 × Fin 2

def GF2Linearizable {I E : Type} [AddCommGroup E] (H : I → AddSubgroup (Cube × E)) : Prop :=
  ∃ (_ : Module (ZMod 2) ((Bits3 × Bits3) × E)) (f : Cube × E ≃ (Bits3 × Bits3) × E)
    (U : I → Submodule (ZMod 2) ((Bits3 × Bits3) × E)), ∀ i x, f x ∈ U i ↔ x ∈ H i

def kernelPart {I G : Type} [AddCommGroup G] (bit : G →+ Fin 2) (H : I → AddSubgroup G)
    (i : I) : AddSubgroup bit.ker :=
  (H i).comap bit.ker.subtype

open scoped Classical in
def kernelIndicator {I G : Type} [AddCommGroup G] (bit : G →+ Fin 2) (H : I → AddSubgroup G)
    (s : Finset I) : ℝ :=
  if ∃ x ∈ s.inf H, bit x = 1 then 0 else 1

section Torsion

variable {I M : Type*} [AddCommGroup M]

def omitSum [Fintype I] (x : I → M) (i : I) : M := (∑ j, x j) - x i

def differences [DecidableEq I] (a l : I) (m : ℕ) (x : I → M) : (I → M) × M :=
  (fun i => if i = l then 0 else x i - x a, m • x l)

def sumValues [Fintype I] {Y : Type*} [Zero Y] (f : (I → M) → Y) : Set M :=
  {g | ∃ x, f x = 0 ∧ ∑ i, x i = g}

def nsmulRange (m : ℕ) : AddSubgroup M := (nsmulAddMonoidHom (α := M) m).range

def nsmulKernel (m : ℕ) : AddSubgroup M := (nsmulAddMonoidHom (α := M) m).ker

end Torsion

end

end B0017.Statements
