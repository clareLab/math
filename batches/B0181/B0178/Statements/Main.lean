module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

@[expose] public section

noncomputable section

namespace B0178

variable {α : Type}

def primes : Set ℕ := {p | p.Prime}

def linearCharacteristicSet (M : Matroid α) : Set ℕ :=
  {c | ∃ (K : Type) (_ : Field K) (m : ℕ) (v : α → Fin m → K), ringChar K = c ∧
    ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i)}

def IsAlgebraicOver (M : Matroid α) (K : Type) [Field K] : Prop :=
  ∃ (H : Type) (_ : Field H) (_ : Algebra K H) (x : α → H),
    ∀ I : Set α, M.Indep I ↔ AlgebraicIndependent K (fun i : I => x i)

def algebraicCharacteristicSet (M : Matroid α) : Set ℕ :=
  {c | ∃ (K : Type) (_ : Field K), ringChar K = c ∧ IsAlgebraicOver M K}

def zeroAt [DecidableEq α] (K : Type) [Field K] (i : α) : (α → K) →ₗ[K] (α → K) :=
  LinearMap.pi fun j => if j = i then 0 else LinearMap.proj j

def IsFrobeniusFlock [Fintype α] [DecidableEq α] (K : Type) [Field K] (p r : ℕ)
    (V : (α → ℤ) → Submodule K (α → K)) : Prop :=
  (∀ a, Module.finrank K (V a) = r) ∧
    (∀ a i, V a ⊓ LinearMap.ker (LinearMap.proj i) = (V (a + Pi.single i 1)).map (zeroAt K i)) ∧
    ∀ a w, w ∈ V (a + 1) ↔ (fun j => w j ^ p) ∈ V a

def flockCharacteristicSet [Fintype α] [DecidableEq α] (M : Matroid α) : Set ℕ :=
  {p | p.Prime ∧ ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p) (r : ℕ)
    (V : (α → ℤ) → Submodule K (α → K)), IsFrobeniusFlock K p r V ∧
      ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective fun w : V a => fun j : B => (w : α → K) j}

def HasCharacteristicSets [Fintype α] [DecidableEq α] (M : Matroid α) (l s t f : Set ℕ) :
    Prop :=
  linearCharacteristicSet M = l ∧ algebraicCharacteristicSet M = s ∧
    algebraicCharacteristicSet M.dual = t ∧ flockCharacteristicSet M = f

def IsSimpleRankThree (M : Matroid α) : Prop :=
  M.eRank = 3 ∧ ∀ I : Set α, I.encard ≤ 2 → M.Indep I

def IsMatroidValuation [DecidableEq α] {R : Type} [AddCommGroup R] [LinearOrder R]
    (M : Matroid α) (ν : Finset α → R) : Prop :=
  ∀ B C : Finset α, M.IsBase ↑B → M.IsBase ↑C → ∀ i ∈ B \ C, ∃ j ∈ C \ B,
    M.IsBase ↑(insert j (B.erase i)) ∧ M.IsBase ↑(insert i (C.erase j)) ∧
      ν (insert j (B.erase i)) + ν (insert i (C.erase j)) ≤ ν B + ν C

def initialBases {R : Type} [AddCommGroup R] [LinearOrder R] (M : Matroid α)
    (ν : Finset α → R) (a : α → R) : Set (Finset α) :=
  {B | M.IsBase ↑B ∧ ∀ C : Finset α, M.IsBase ↑C → ν B - ∑ i ∈ B, a i ≤ ν C - ∑ i ∈ C, a i}

def linearCharacteristicSetOfBases (𝓑 : Set (Finset α)) : Set ℕ :=
  {c | ∃ (K : Type) (_ : Field K) (m : ℕ) (v : α → Fin m → K), ringChar K = c ∧
    ∀ B : Finset α, B ∈ 𝓑 ↔ LinearIndependent K (fun i : (B : Set α) => v i) ∧
      Submodule.span K (v '' ↑B) = Submodule.span K (Set.range v)}

namespace Statements

/-- R0457 Finite characteristic sets and initial matroids in rank three: a set C is the linear,
  algebraic and Frobenius flock characteristic set of a matroid M on a finite set and the algebraic
  characteristic set of its dual only if C is a finite set of primes, and for every finite set C of
  primes there is a simple rank-3 matroid M on a finite set E, with |E| = 102 if C is empty, such
  that these four sets all equal C and, for every linearly ordered abelian group R and every
  R-valued matroid valuation ν on M (min convention), there is a weight a : E → R for which the
  initial matroid for the basis weights ν(B) − Σ_{i ∈ B} a(i) has linear characteristic set
  contained in C -/
def FiniteJointCharacteristicSets : Prop :=
  (∀ (c : Set ℕ) (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    HasCharacteristicSets M c c c c → c.Finite ∧ c ⊆ primes) ∧
  ∀ c : Set ℕ, c.Finite → c ⊆ primes →
    ∃ (n : ℕ) (M : Matroid (Fin n)), (c = ∅ → n = 102) ∧ M.E = Set.univ ∧
      IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
            ∃ a : Fin n → R, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c

end Statements

end B0178
