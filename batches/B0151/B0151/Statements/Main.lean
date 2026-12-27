module

public import B0040.Statements.Basic
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

open scoped Kronecker Matrix ComplexOrder

namespace B0151

open B0040

inductive Constraint (m : ℕ) : Type where
  | zero (x : ℕ)
  | tri (x y z : ℕ) (c : Fin m)
  deriving DecidableEq

namespace Constraint

variable {m : ℕ}

def vars : Constraint m → List ℕ
  | zero x => [x]
  | tri x y z _ => [x, y, z]

def toSum : Constraint m → ℕ ⊕ (ℕ × ℕ × ℕ × Fin m)
  | zero x => .inl x
  | tri x y z c => .inr (x, y, z, c)

def ofSum : ℕ ⊕ (ℕ × ℕ × ℕ × Fin m) → Constraint m
  | .inl x => zero x
  | .inr (x, y, z, c) => tri x y z c

def equivSum (m : ℕ) : Constraint m ≃ ℕ ⊕ (ℕ × ℕ × ℕ × Fin m) where
  toFun := toSum
  invFun := ofSum
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with x | ⟨x, y, z, c⟩ <;> rfl

instance (m : ℕ) : Primcodable (Constraint m) := Primcodable.ofEquiv _ (equivSum m)

def Sat : (c : Constraint m) → (Fin c.vars.length → Fin m) → Prop
  | zero _, y => (y ⟨0, by simp [vars]⟩).val = 0
  | tri _ _ _ b, y =>
      ((y ⟨0, by simp [vars]⟩).val + (y ⟨1, by simp [vars]⟩).val +
        (y ⟨2, by simp [vars]⟩).val) % m = b.val

def Loses (c : Constraint m) (x : ℕ) (y : Fin c.vars.length → Fin m) (a : Fin m) : Prop :=
  ¬ c.Sat y ∨ ∃ i, c.vars.get i = x ∧ y i ≠ a

end Constraint

abbrev Instance (m : ℕ) := List (Constraint m)

namespace Instance

variable {m : ℕ}

def vars (X : Instance m) : Finset ℕ := (X.flatMap Constraint.vars).toFinset

theorem mem_vars {X : Instance m} {c : Constraint m} (hc : c ∈ X) {x : ℕ} (hx : x ∈ c.vars) :
    x ∈ X.vars := by
  simp only [vars, List.mem_toFinset, List.mem_flatMap]
  exact ⟨c, hc, hx⟩

def toLinCons (X : Instance m) : (c : Constraint m) → c ∈ X → LinCons X.vars m
  | .zero x, hc => .zero ⟨x, mem_vars hc (by simp [Constraint.vars])⟩
  | .tri x y z b, hc => .tri ⟨x, mem_vars hc (by simp [Constraint.vars])⟩
      ⟨y, mem_vars hc (by simp [Constraint.vars])⟩
      ⟨z, mem_vars hc (by simp [Constraint.vars])⟩ ((b.val : ℕ) : ZMod m)

def toLin (X : Instance m) : LinList m where
  V := X.vars
  cons := X.attach.map fun c => X.toLinCons c.1 c.2

end Instance

structure FinDimStrategy {m : ℕ} (X : Instance m) where
  dA : ℕ
  dB : ℕ
  ψ : Fin dA × Fin dB → ℂ
  norm_ψ : ∑ k, Complex.normSq (ψ k) = 1
  A : (i : Fin X.length) → (Fin (X.get i).vars.length → Fin m) → Matrix (Fin dA) (Fin dA) ℂ
  B : X.vars → Fin m → Matrix (Fin dB) (Fin dB) ℂ
  A_psd : ∀ i y, (A i y).PosSemidef
  A_sum : ∀ i, ∑ y, A i y = 1
  B_psd : ∀ x a, (B x a).PosSemidef
  B_sum : ∀ x, ∑ a, B x a = 1

namespace FinDimStrategy

variable {m : ℕ} {X : Instance m}

def prob (S : FinDimStrategy X) (i : Fin X.length) (y : Fin (X.get i).vars.length → Fin m)
    (x : X.vars) (a : Fin m) : ℂ :=
  star S.ψ ⬝ᵥ ((S.A i y ⊗ₖ S.B x a) *ᵥ S.ψ)

def Perfect (S : FinDimStrategy X) : Prop :=
  ∀ i y x a, (X.get i).Loses x.1 y a → S.prob i y x a = 0

def MaxEntangled (S : FinDimStrategy X) : Prop :=
  S.dA = S.dB ∧ 0 < S.dA ∧
    ∀ k : Fin S.dA × Fin S.dB, S.ψ k = if (k.1 : ℕ) = k.2 then ((Real.sqrt S.dA)⁻¹ : ℂ) else 0

def Projective (S : FinDimStrategy X) : Prop :=
  (∀ i y, IsStarProjection (S.A i y)) ∧ ∀ x a, IsStarProjection (S.B x a)

end FinDimStrategy

def HasPerfectFinDimStrategy {m : ℕ} (X : Instance m) : Prop :=
  ∃ S : FinDimStrategy X, S.Perfect

def HasPerfectMaxEntangledStrategy {m : ℕ} (X : Instance m) : Prop :=
  ∃ S : FinDimStrategy X, S.MaxEntangled ∧ S.Projective ∧ S.Perfect

def HasPerfectCommutingStrategy {m : ℕ} (X : Instance m) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (ψ : H) (A : (i : Fin X.length) → (Fin (X.get i).vars.length → Fin m) → H →L[ℂ] H)
    (B : X.vars → Fin m → H →L[ℂ] H),
    ‖ψ‖ = 1 ∧ (∀ i y, IsStarProjection (A i y)) ∧ (∀ i, ∑ y, A i y = 1) ∧
    (∀ x a, IsStarProjection (B x a)) ∧ (∀ x, ∑ a, B x a = 1) ∧
    (∀ i y x a, Commute (A i y) (B x a)) ∧
    ∀ i y x a, (X.get i).Loses x.1 y a → inner ℂ ψ (A i y (B x a ψ)) = 0

namespace Statements

/-- R0367 Recursive inseparability for linear system games: for each integer m ≥ 2, let X range
  over finite lists of constraints x = 0 or x + y + z = c over ℤ/m, coded by x and (x, y, z, c) in
  disjoint summands, with variables indexed by natural numbers and repetitions allowed. The first
  player receives a constraint index and gives one residue per position. The second receives a
  variable occurring in X and gives one residue. Perfect play requires that for every question
  pair, with probability one the tuple satisfies the constraint and agrees with the second answer
  at every occurrence of that variable. Let F be the set of X admitting a perfect finite-dimensional
  quantum strategy. Then F is recursively enumerable and every decidable superset of F contains a
  list with no perfect commuting-operator strategy with projective measurements. For every X,
  X ∈ F if and only if X admits a perfect finite-dimensional strategy with a maximally entangled
  state and projective measurements, equivalently if and only if X has a finite-dimensional
  operator solution as in R0135 -/
def FinDimStrategiesUndecidable : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    REPred (fun X : Instance m => HasPerfectFinDimStrategy X) ∧
    (∀ p : Instance m → Prop, ComputablePred p → (∀ X, HasPerfectFinDimStrategy X → p X) →
      ∃ X, p X ∧ ¬ HasPerfectCommutingStrategy X) ∧
    (∀ X : Instance m, HasPerfectFinDimStrategy X ↔ HasPerfectMaxEntangledStrategy X) ∧
    (∀ X : Instance m, HasPerfectFinDimStrategy X ↔ X.toLin.HasFinOpSol)

/-- R0368 coRE-completeness of deciding whether a linear system game admits a perfect
  commuting-operator strategy: for each integer m ≥ 2, let X range over the lists of R0367, with
  the same game, and let C consist of those admitting a perfect commuting-operator strategy with
  projective measurements. For every X, X ∈ C if and only if X has an operator solution as in
  R0135. The complement of C is recursively enumerable and every recursively enumerable predicate
  on a type with a primitive recursive coding is computably many-one reducible to that complement.
  C is undecidable -/
def CommutingStrategiesCoREComplete : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ X : Instance m, HasPerfectCommutingStrategy X ↔ X.toLin.HasOpSol) ∧
    REPred (fun X : Instance m => ¬ HasPerfectCommutingStrategy X) ∧
    (∀ (α : Type) [Primcodable α] (p : α → Prop), REPred p →
        ManyOneReducible p (fun X : Instance m => ¬ HasPerfectCommutingStrategy X)) ∧
    ¬ ComputablePred (fun X : Instance m => HasPerfectCommutingStrategy X)

end Statements

end B0151
