module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace B0206

noncomputable section

open Matrix

structure IsNormFun {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) : Prop where
  nonneg : ∀ f, 0 ≤ N f
  add_le : ∀ f g, N (f + g) ≤ N f + N g
  smul : ∀ (c : ℝ) f, N (c • f) = |c| * N f
  eq_zero : ∀ f, N f = 0 → f = 0

def conj (p : ℝ) : ℝ := p / (p - 1)
def kFun {E : Type*} [AddCommGroup E] (A B : E → ℝ) (t : ℝ) (f : E) : ℝ :=
  ⨅ g : E, (A g + t * B (f - g))
def jFun {E : Type*} (A B : E → ℝ) (t : ℝ) (f : E) : ℝ := max (A f) (t * B f)
def kNorm {E : Type*} [AddCommGroup E] (A B : E → ℝ) (p : ℝ) (f : E) : ℝ :=
  (∑' j : ℤ, ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f) ^ p) ^ (1 / p)
def jSum {E : Type*} (A B : E → ℝ) (p : ℝ) (s : Finset ℤ) (f : ℤ → E) : ℝ :=
  (∑ j ∈ s, ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j)) ^ p) ^
    (1 / p)
def dualOf {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) (μ : Module.Dual ℝ E) : ℝ :=
  sSup ((fun f => μ f) '' {f | N f ≤ 1})

def kappa (p : ℝ) : ℝ := (1 - (2 : ℝ) ^ (-1 / p))⁻¹ + ((2 : ℝ) ^ (1 - 1 / p) - 1)⁻¹
def cCirc (r : ℝ) : ℝ := 2 * (10 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r))
def cRP (r p : ℝ) : ℝ :=
  3 * ((1 - (2 : ℝ) ^ (-1 / p))⁻¹ + 16 * kappa r / ((2 : ℝ) ^ (1 / r - 1 / p) - 1))
def cCircRP (r p : ℝ) : ℝ :=
  3 * ((1 - (2 : ℝ) ^ (-1 / p))⁻¹ + 4 * cCirc r * kappa r / ((2 : ℝ) ^ (1 / r - 1 / p) - 1))
def cRPS (r p s : ℝ) : ℝ := 3 * kappa p * cRP r p * cCircRP (conj s) (conj p)
def cCircRPS (r p s : ℝ) : ℝ := 3 * kappa p * cCircRP r p * cRP (conj s) (conj p)

def lpNormFin (r : ℝ) {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := (∑ i, |x i| ^ r) ^ (1 / r)
def MatrixNormLE (r s : ℝ) {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) : Prop :=
  ∀ α : Fin m → ℝ, lpNormFin s (T *ᵥ α) ≤ c * lpNormFin r α
def MatrixBoundFun {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V → ℝ) (r s K : ℝ) : Prop :=
  ∀ (m n : ℕ) (T : Matrix (Fin n) (Fin m) ℝ) (c : ℝ), MatrixNormLE r s T c →
    ∀ x : Fin m → V,
      (∑ i, N (∑ j, T i j • x j) ^ s) ^ (1 / s) ≤ K * c * (∑ j, N (x j) ^ r) ^ (1 / r)
def OrthoBoundFun {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V → ℝ) (n : ℕ) (K : ℝ) : Prop :=
  ∀ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ x : Fin n → V,
    (∑ i, N (∑ j, U i j • x j) ^ 2) ^ (1 / 2 : ℝ) ≤ K * (∑ j, N (x j) ^ 2) ^ (1 / 2 : ℝ)
def quotNormOn {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) (Y Z : Submodule ℝ E)
    (x : Y ⧸ Z.comap Y.subtype) : ℝ :=
  ⨅ y : {y : Y // Submodule.Quotient.mk y = x}, N (y.1 : E)
def SubquotientEuclideanLE {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ)
    (D : ℕ → ℝ) : Prop :=
  ∀ (Y Z : Submodule ℝ E), Z ≤ Y → ∀ F : Submodule ℝ (Y ⧸ Z.comap Y.subtype),
    1 ≤ Module.finrank ℝ F → ∃ L : F →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)), ∀ x : F,
      quotNormOn N Y Z x ≤ ‖L x‖ ∧ ‖L x‖ ≤ D (Module.finrank ℝ F) * quotNormOn N Y Z x

end

end B0206
