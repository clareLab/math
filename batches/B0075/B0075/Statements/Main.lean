module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0075

def IsCubeMorphism {ι κ : Type*} [Fintype ι] (φ : (ι → Fin 2) → κ → Fin 2) : Prop :=
  ∃ (A : κ → ι → ℤ) (t : κ → ℤ),
    ∀ v i, ((φ v i : ℕ) : ℤ) = t i + ∑ j, A i j * ((v j : ℕ) : ℤ)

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
  comp_mem : ∀ {m n : ℕ} (φ : (Fin m → Fin 2) → Fin n → Fin 2), IsCubeMorphism φ →
    ∀ c ∈ cube n, c ∘ φ ∈ cube m
  cube_zero : ∀ c : (Fin 0 → Fin 2) → X, c ∈ cube 0
  ergodic : ∀ c : (Fin 1 → Fin 2) → X, c ∈ cube 1
  corner_completion : ∀ (n : ℕ) (c : (Fin (n + 1) → Fin 2) → X),
    (∀ i : Fin (n + 1), (fun w => c (Fin.insertNth i 0 w)) ∈ cube n) →
      ∃ c' ∈ cube (n + 1), ∀ v, v ≠ 1 → c' v = c v

namespace Nilspace

def IsStep {X : Type*} (N : Nilspace X) (k : ℕ) : Prop :=
  ∀ c ∈ N.cube (k + 1), ∀ c' ∈ N.cube (k + 1), (∀ v, v ≠ 1 → c v = c' v) → c = c'

end Nilspace

namespace Statements

universe u v

/-- R0161 Morphisms from abelian groups into finite nilspaces of p-power order are functions of
  polynomial maps of bounded degree: for every prime p and all k and N there is D such that for
  every abelian group Z, every k-step nilspace X with |X| = p^r ≤ N for some r and every morphism φ:
  D_1(Z) → X there are m, e ≤ D, a morphism g: D_1(Z) → D_D((ℤ/p^e)^m) and a map h: (ℤ/p^e)^m → X
  with φ = h ∘ g -/
def PolynomialFactorisationOfMorphisms : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k N : ℕ), ∃ D : ℕ, ∀ (Z : Type u) [AddCommGroup Z] (X : Type v)
    (S : Nilspace X), S.IsStep k → (∃ r, Nat.card X = p ^ r) → Nat.card X ≤ N →
    ∀ φ : Z → X, (CubeStructure.degree 1 Z).IsMorphism S.toCubeStructure φ →
      ∃ (m e : ℕ) (g : Z → Fin m → ZMod (p ^ e)) (h : (Fin m → ZMod (p ^ e)) → X),
        m ≤ D ∧ e ≤ D ∧
          (CubeStructure.degree 1 Z).IsMorphism (CubeStructure.degree D (Fin m → ZMod (p ^ e)))
            g ∧ φ = h ∘ g

/-- R0162 Morphisms from F_p^n into finite nilspaces of p-power order are functions of polynomial
  maps of degree at most the step into abelian groups of bounded order: for every prime p and all k
  and N there is C such that for every n, every k-step nilspace X with |X| = p^r ≤ N for some r and
  every morphism φ: D_1(F_p^n) → X there are m, e ≤ C, a morphism g: D_1(F_p^n) → D_k((ℤ/p^e)^m) and
  a map h: (ℤ/p^e)^m → X with φ = h ∘ g -/
def ExactFactorisationOfMorphisms : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k N : ℕ), ∃ C : ℕ, ∀ (n : ℕ) (X : Type u) (S : Nilspace X), S.IsStep k →
    (∃ r, Nat.card X = p ^ r) → Nat.card X ≤ N → ∀ φ : (Fin n → ZMod p) → X,
      (CubeStructure.degree 1 (Fin n → ZMod p)).IsMorphism S.toCubeStructure φ →
      ∃ (m e : ℕ) (g : (Fin n → ZMod p) → Fin m → ZMod (p ^ e))
        (h : (Fin m → ZMod (p ^ e)) → X), m ≤ C ∧ e ≤ C ∧
          (CubeStructure.degree 1 (Fin n → ZMod p)).IsMorphism
            (CubeStructure.degree k (Fin m → ZMod (p ^ e))) g ∧ φ = h ∘ g

end Statements

end B0075
