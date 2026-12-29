module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0058

def IsDiscreteCubeMorphism {ι κ : Type*} [Fintype ι] (φ : (ι → Fin 2) → κ → Fin 2) : Prop :=
  ∃ (A : κ → ι → ℤ) (t : κ → ℤ), ∀ v i, ((φ v i : ℕ) : ℤ) = t i + ∑ j, A i j * ((v j : ℕ) : ℤ)

structure CubeStructure (X : Type*) where
  cube : (n : ℕ) → Set ((Fin n → Fin 2) → X)

namespace CubeStructure

def IsMorphism {X Y : Type*} (S : CubeStructure X) (T : CubeStructure Y) (f : X → Y) : Prop :=
  ∀ (n : ℕ), ∀ c ∈ S.cube n, f ∘ c ∈ T.cube n

def degree (k : ℕ) (A : Type*) [AddCommGroup A] : CubeStructure A where
  cube n := {c | ∃ a : Finset (Fin n) → A, (∀ S, k < S.card → a S = 0) ∧
    ∀ v, c v = ∑ S, if ∀ i ∈ S, v i = 1 then a S else 0}

end CubeStructure

structure Nilspace (X : Type*) extends CubeStructure X where
  comp_mem : ∀ {m n : ℕ} (φ : (Fin m → Fin 2) → Fin n → Fin 2), IsDiscreteCubeMorphism φ →
    ∀ c ∈ cube n, c ∘ φ ∈ cube m
  ergodic : ∀ c : (Fin 1 → Fin 2) → X, c ∈ cube 1
  corner_completion : ∀ (n : ℕ) (c : (Fin (n + 1) → Fin 2) → X),
    (∀ i : Fin (n + 1), (fun w => c (Fin.insertNth i 0 w)) ∈ cube n) →
      ∃ c' ∈ cube (n + 1), ∀ v, v ≠ 1 → c' v = c v

namespace Nilspace

variable {X : Type*}

def IsStep (N : Nilspace X) (k : ℕ) : Prop :=
  ∀ c ∈ N.cube (k + 1), ∀ c' ∈ N.cube (k + 1), (∀ v, v ≠ 1 → c v = c' v) → c = c'

def IsHomogeneous (N : Nilspace X) (p : ℕ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℤ) → X),
    (CubeStructure.degree 1 (Fin n → ℤ)).IsMorphism N.toCubeStructure f →
      (CubeStructure.degree 1 (Fin n → ZMod p)).IsMorphism N.toCubeStructure
        fun x => f fun i => (ZMod.val (x i) : ℤ)

def IsWeaklyHomogeneousInDimension (N : Nilspace X) (p n : ℕ) : Prop :=
  ∀ c ∈ N.cube n, ∃ f : (Fin n → ZMod p) → X,
    (CubeStructure.degree 1 (Fin n → ZMod p)).IsMorphism N.toCubeStructure f ∧
      ∀ v, f (fun i => ((v i : ℕ) : ZMod p)) = c v

def IsWeaklyHomogeneous (N : Nilspace X) (p : ℕ) : Prop :=
  ∀ n, N.IsWeaklyHomogeneousInDimension p n

end Nilspace

namespace Statements

universe u

/-- R0122 Weakly p-homogeneous nilspaces are p-homogeneous: for every prime p, every weakly
  p-homogeneous nilspace is p-homogeneous -/
def WeaklyHomogeneousNilspaces : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (X : Type u) (N : Nilspace X), N.IsWeaklyHomogeneous p →
    N.IsHomogeneous p

/-- R0123 Homogeneity of k-step nilspaces is decided by their k-cubes: for every prime p and every
  natural number k, a k-step nilspace X is p-homogeneous if and only if every k-cube of X is the
  restriction to {0, 1}^k of a morphism D_1(F_p^k) → X -/
def HomogeneousStepNilspaces : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : ℕ) (X : Type u) (N : Nilspace X), N.IsStep k →
    (N.IsHomogeneous p ↔ N.IsWeaklyHomogeneousInDimension p k)

end Statements

end B0058
