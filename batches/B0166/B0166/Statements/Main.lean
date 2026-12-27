module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace B0166

open Module

abbrev BilinearProduct (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :=
  A →ₗ[R] A →ₗ[R] A

def positivePower {A : Type*} (m : A → A → A) (n : ℕ) (x : A) : A :=
  (List.replicate (n - 1) x).foldr m x

def ProductsVanish {A : Type*} [Zero A] (m : A → A → A) (k : ℕ) : Prop :=
  0 < k ∧ ∀ (xs : List A) (z : A), xs.length + 1 = k → xs.foldr m z = 0

def IsNilpotentProduct {A : Type*} [Zero A] (m : A → A → A) : Prop :=
  ∃ k : ℕ, ProductsVanish m k

section

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

def binaryProduct (μ : BilinearProduct R A) (x y : A) : A := μ x y

def power (μ : BilinearProduct R A) (n : ℕ) : A → A := positivePower (binaryProduct μ) n

def IsAssociativeProduct (μ : BilinearProduct R A) : Prop :=
  ∀ x y z : A, μ (μ x y) z = μ x (μ y z)

def IsCommAssocProduct (μ : BilinearProduct R A) : Prop :=
  IsAssociativeProduct μ ∧ ∀ x y : A, μ x y = μ y x

def NonzeroPowers (μ : BilinearProduct R A) (n : ℕ) (V : Submodule R A) : Prop :=
  ∀ v ∈ V, v ≠ 0 → power μ n v ≠ 0

def ConsistsOfPowers (μ : BilinearProduct R A) (n : ℕ) (W : Submodule R A) : Prop :=
  ∀ w ∈ W, ∃ r : A, power μ n r = w

def HasRootsWithNonzeroPower (μ : BilinearProduct R A) (m n : ℕ) (U : Submodule R A) : Prop :=
  ∀ w ∈ U, w ≠ 0 → ∃ r : A, power μ m r = w ∧ power μ n r ≠ 0

end

abbrev ContractedSemigroupAlgebra (K S : Type*) [Zero K] [Zero S] := {s : S // s ≠ 0} →₀ K

section

variable {S : Type*} [SemigroupWithZero S]

def semigroupPower (n : ℕ) : S → S := positivePower (fun x y : S => x * y) n

def InjectivePowers (n : ℕ) (X : Set S) : Prop :=
  Set.InjOn (semigroupPower n) X ∧ ∀ x ∈ X, x ≠ 0 → semigroupPower n x ≠ 0

open scoped Classical in
def contractedOf (K : Type*) [CommRing K] (x : S) : ContractedSemigroupAlgebra K S :=
  if hx : x = 0 then 0 else Finsupp.single ⟨x, hx⟩ 1

def contractedMul {K : Type*} [CommRing K] (f g : ContractedSemigroupAlgebra K S) :
    ContractedSemigroupAlgebra K S :=
  f.sum fun x a => g.sum fun y b => (a * b) • contractedOf K (x.val * y.val)

def contractedPow {K : Type*} [CommRing K] (n : ℕ) :
    ContractedSemigroupAlgebra K S → ContractedSemigroupAlgebra K S :=
  positivePower contractedMul n

def signedSum (K : Type*) [CommRing K] (X : Finset S) (ε : S → ℤ) :
    ContractedSemigroupAlgebra K S :=
  ∑ x ∈ X, (ε x : K) • contractedOf K x

end

def SpanPowersNonzero (F : Type) [Field F] (n : ℕ) : Prop :=
  ∀ (S : Type) [SemigroupWithZero S] [IsMulCommutative S] (X : Set S), InjectivePowers n X →
    ∀ f ∈ Submodule.span F (contractedOf F '' X), f ≠ 0 → contractedPow n f ≠ 0

def SignedZeroPowerExample (n d : ℕ) : Prop :=
  ∃ (S : Type) (_ : SemigroupWithZero S),
    IsMulCommutative S ∧ Finite S ∧ ProductsVanish (fun x y : S => x * y) (n + 1) ∧
    ∃ (X : Finset S) (ε : S → ℤ), X.card = d ∧ 0 ∉ X ∧ InjectivePowers n (X : Set S) ∧
      (∀ x ∈ X, ε x = 1 ∨ ε x = -1) ∧
      ∀ (K : Type) [CommRing K] [Nontrivial K],
        signedSum K X ε ≠ 0 ∧ contractedPow n (signedSum K X ε) = 0

def PowerSubspaceInequality (F : Type) [Field F] (n : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (μ : BilinearProduct F A), IsCommAssocProduct μ → IsNilpotentProduct (binaryProduct μ) →
    ∀ V : Submodule F A, NonzeroPowers μ n V → n * finrank F V ≤ finrank F A

namespace Statements

/-- R0413 Dimension bounds for subspaces with nonvanishing n-th powers: for a field F and an integer
  n ≥ 1, let B(F, n) mean that n dim V ≤ dim A for every finite-dimensional nilpotent commutative
  associative F-algebra A and every subspace V ⊆ A with v^n ≠ 0 for all nonzero v ∈ V. Algebras need
  not have an identity. For every algebraically closed field F and integer n ≥ 1, B(F, n) holds if
  char F = 0 or if char F is a prime p and n = p^a m for some integers a, m with a ≥ 0 and 1 ≤ m <
  p. For every algebraically closed field F and integer n ≥ 1, every finite-dimensional associative
  F-algebra A in which all products of n + 1 factors vanish and every subspace V ⊆ A with v^n ≠ 0
  for all nonzero v ∈ V satisfy n dim V ≤ dim A. For every field F of prime characteristic p and
  every positive integer a, B(F, p^a) holds if and only if F is perfect. For every field F and
  integer n ≥ 2, if some element of F is not an n-th power in F, then F^(2n−1) admits a commutative
  associative F-bilinear multiplication in which all products of n + 1 factors vanish and a
  2-dimensional subspace V with v^n ≠ 0 for all nonzero v ∈ V, so 2n − 1 < n dim V -/
def PowerSubspaceDimension : Prop :=
  (∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 0 < n →
    (CharZero F ∨ ∃ p a m : ℕ, p.Prime ∧ CharP F p ∧ n = p ^ a * m ∧ 1 ≤ m ∧ m < p) →
    PowerSubspaceInequality F n) ∧
  (∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 1 ≤ n →
    ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
      (μ : BilinearProduct F A), IsAssociativeProduct μ →
      ProductsVanish (binaryProduct μ) (n + 1) →
      ∀ V : Submodule F A, NonzeroPowers μ n V → n * finrank F V ≤ finrank F A) ∧
  (∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    ∀ a : ℕ, 0 < a →
      (PowerSubspaceInequality F (p ^ a) ↔ Function.Surjective (fun t : F => t ^ p))) ∧
  (∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n → (∃ a : F, ∀ b : F, b ^ n ≠ a) →
    ∃ (μ : BilinearProduct F (Fin (2 * n - 1) → F)) (V : Submodule F (Fin (2 * n - 1) → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 1) ∧ finrank F V = 2 ∧
      NonzeroPowers μ n V ∧ finrank F (Fin (2 * n - 1) → F) < n * finrank F V)

/-- R0414 Subspaces W of n-th powers with n dim W > dim A in nilpotent commutative algebras A: for
  every algebraically closed field F of characteristic different from 2, F^7 admits a commutative
  associative F-bilinear multiplication in which all products of four factors vanish and a
  4-dimensional subspace W consisting of squares, so 7 < 2 dim W. For every algebraically closed
  field F and integer n ≥ 3 with n · 1_F ≠ 0, F^(3n−1) admits a commutative associative F-bilinear
  multiplication in which all products of n + 2 factors vanish and a 3-dimensional subspace W
  consisting of n-th powers, so 3n − 1 < n dim W -/
def PowerSpacesAboveBound : Prop :=
  (∀ (F : Type) [Field F] [IsAlgClosed F], (2 : F) ≠ 0 →
    ∃ (μ : BilinearProduct F (Fin 7 → F)) (W : Submodule F (Fin 7 → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) 4 ∧ finrank F W = 4 ∧
      ConsistsOfPowers μ 2 W ∧ finrank F (Fin 7 → F) < 2 * finrank F W) ∧
  (∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 3 ≤ n → (n : F) ≠ 0 →
    ∃ (μ : BilinearProduct F (Fin (3 * n - 1) → F)) (W : Submodule F (Fin (3 * n - 1) → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 2) ∧ finrank F W = 3 ∧
      ConsistsOfPowers μ n W ∧ finrank F (Fin (3 * n - 1) → F) < n * finrank F W)

/-- R0415 Subspaces whose nonzero elements have m-th roots with nonvanishing n-th power: for every
  field F of prime characteristic p and all integers a, b, j with a, b ≥ 0 and 1 ≤ j < p, put m =
  p^a and n = m p^b j. If F is algebraically closed or (j = 1 and (b = 0 or F is perfect)), every
  finite-dimensional nilpotent commutative associative F-algebra A (no identity required) and every
  subspace U ⊆ A whose nonzero elements are each r^m for some r ∈ A with r^n ≠ 0 satisfy n dim U ≤
  dim A. For every algebraically closed field F of characteristic different from 2, F^7 admits a
  commutative associative F-bilinear multiplication in which all products of four factors vanish, a
  4-dimensional subspace W consisting of squares and a 3-dimensional subspace U ⊆ W whose nonzero
  elements are each r^2 for some r ∈ F^7 with r^3 ≠ 0, so 7 < 3 dim U -/
def RootSubspaceDimension : Prop :=
  (∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    ∀ a b j : ℕ, 1 ≤ j → j < p →
      (IsAlgClosed F ∨ (j = 1 ∧ (b = 0 ∨ Function.Surjective (fun t : F => t ^ p)))) →
      ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
        (μ : BilinearProduct F A), IsCommAssocProduct μ → IsNilpotentProduct (binaryProduct μ) →
        ∀ U : Submodule F A, HasRootsWithNonzeroPower μ (p ^ a) (p ^ a * (p ^ b * j)) U →
          p ^ a * (p ^ b * j) * finrank F U ≤ finrank F A) ∧
  (∀ (F : Type) [Field F] [IsAlgClosed F], (2 : F) ≠ 0 →
    ∃ (μ : BilinearProduct F (Fin 7 → F)) (W U : Submodule F (Fin 7 → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) 4 ∧ finrank F W = 4 ∧
      ConsistsOfPowers μ 2 W ∧ U ≤ W ∧ finrank F U = 3 ∧ HasRootsWithNonzeroPower μ 2 3 U ∧
      finrank F (Fin 7 → F) < 3 * finrank F U)

/-- R0416 Nonvanishing of n-th powers on spans in contracted semigroup algebras: for a field F and
  an integer n ≥ 1, let P(F, n) mean that for every commutative semigroup S with zero and every
  subset X ⊆ S on which x ↦ x^n is injective and sends no nonzero element to 0, every nonzero
  element of the span of X in the contracted semigroup algebra F₀S has nonzero n-th power. For every
  field F of characteristic 0 and integer n ≥ 1, P(F, n) holds if and only if n = 1 or n is a prime
  power. For every integer n > 1 that is not a prime power there are a finite commutative semigroup
  S with zero in which all products of n + 1 factors vanish, a set X of 2n nonzero elements of S on
  which x ↦ x^n is injective with nonzero values, and signs ε_x ∈ {1, −1} such that f = Σ_{x ∈ X}
  ε_x x satisfies f ≠ 0 and f^n = 0 in K₀S for every nontrivial commutative ring K. For every field
  F of prime characteristic p and integer n ≥ 1, P(F, n) holds if and only if n = p^a for some
  integer a ≥ 0. If n is no such power, there are a finite commutative semigroup S with zero in
  which all products of n + 1 factors vanish and a set X of 2p − 1 nonzero elements of S on which x
  ↦ x^n is injective with nonzero values such that f = Σ_{x ∈ X} x satisfies f ≠ 0 and f^n = 0 in
  F₀S. For n = 6 the signed example also exists with |X| = 4 in place of 2n. For every field F of
  characteristic 0, every commutative semigroup S with zero, every finite set X of nonzero elements
  of S on which x ↦ x^6 is injective with nonzero values and all signs ε_x ∈ {1, −1}, if f = Σ_{x ∈
  X} ε_x x satisfies f ≠ 0 and f^6 = 0 in F₀S then X has at least 4 elements -/
def SemigroupSpanPowers : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] (n : ℕ), 0 < n →
    (SpanPowersNonzero F n ↔ n = 1 ∨ IsPrimePow n)) ∧
  (∀ n : ℕ, 1 < n → ¬ IsPrimePow n → SignedZeroPowerExample n (2 * n)) ∧
  (∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    ∀ n : ℕ, 0 < n →
      (SpanPowersNonzero F n ↔ ∃ a : ℕ, n = p ^ a) ∧
      ((¬ ∃ a : ℕ, n = p ^ a) →
        ∃ (S : Type) (_ : SemigroupWithZero S),
          IsMulCommutative S ∧ Finite S ∧ ProductsVanish (fun x y : S => x * y) (n + 1) ∧
          ∃ X : Finset S, X.card = 2 * p - 1 ∧ 0 ∉ X ∧ InjectivePowers n (X : Set S) ∧
            (∑ x ∈ X, contractedOf F x) ≠ 0 ∧ contractedPow n (∑ x ∈ X, contractedOf F x) = 0)) ∧
  SignedZeroPowerExample 6 4 ∧
  (∀ (F : Type) [Field F] [CharZero F] (S : Type) [SemigroupWithZero S] [IsMulCommutative S]
    (X : Finset S) (ε : S → ℤ), 0 ∉ X → InjectivePowers 6 (X : Set S) →
    (∀ x ∈ X, ε x = 1 ∨ ε x = -1) →
    signedSum F X ε ≠ 0 → contractedPow 6 (signedSum F X ε) = 0 → 4 ≤ X.card)

end Statements

end B0166
