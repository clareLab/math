module

public import B0206.Defs.Couple
public import Mathlib.Analysis.Normed.Module.DoubleDual

@[expose] public section

namespace B0206

noncomputable section

def sgn (b : Bool) : ℝ := if b then 1 else -1
def rademacherMean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (x : Fin n → X) : ℝ :=
  Real.sqrt ((∑ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • x i‖ ^ 2) / 2 ^ n)
def TypeConst (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (a T : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), rademacherMean x ≤ T * (∑ i, ‖x i‖ ^ a) ^ (1 / a)
def CotypeConst (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (b C : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), (∑ i, ‖x i‖ ^ b) ^ (1 / b) ≤ C * rademacherMean x
def HasType (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℝ) : Prop :=
  ∃ T, TypeConst X a T
def HasCotype (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (b : ℝ) : Prop :=
  ∃ C, CotypeConst X b C
def LocalEuclideanLE (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) (D : ℝ) :
    Prop :=
  ∀ F : Submodule ℝ X, 1 ≤ Module.finrank ℝ F → Module.finrank ℝ F ≤ n →
    ∃ T : F →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)), ∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * ‖x‖
def MatrixBound (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (r s K : ℝ) : Prop :=
  MatrixBoundFun (fun z : Z => ‖z‖) r s K
def OrthoBound (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ) (K : ℝ) : Prop :=
  OrthoBoundFun (fun z : Z => ‖z‖) n K
def FinitelyRepresentable (Z X : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ E : Submodule ℝ Z, FiniteDimensional ℝ E → ∀ η : ℝ, 0 < η →
    ∃ T : E →ₗ[ℝ] X, ∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + η) * ‖x‖
def IsReflexive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)
def SuperReflexive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
    FinitelyRepresentable Z X → IsReflexive Z
def IsBiLipschitz {α X : Type*} [NormedAddCommGroup X] (δ : α → α → ℝ) (f : α → X) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x y, c * δ x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ C * δ x y
def IsMetricFn {A : Type*} (δ : A → A → ℝ) : Prop :=
  (∀ x, δ x x = 0) ∧ (∀ x y, δ x y = δ y x) ∧ (∀ x y z, δ x z ≤ δ x y + δ y z) ∧
  ∀ x y, x ≠ y → 0 < δ x y
def IsLocallyFiniteFn {A : Type*} (δ : A → A → ℝ) : Prop :=
  ∀ x (r : ℝ), {y | δ x y ≤ r}.Finite
def PowerTypeInequality (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (p K : ℝ) : Prop :=
  ∀ x y : Z, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p ≤
    (‖x‖ ^ p + ‖y‖ ^ p) / 2 - (K⁻¹ * ‖(2 : ℝ)⁻¹ • (x - y)‖) ^ p

end

end B0206
