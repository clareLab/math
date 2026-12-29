module

public import B0178.Flock.Potential
public import B0178.Statements.Main
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

noncomputable section

namespace B0181

open B0178 NumberField

inductive DifferencePolynomial (m k : ℕ) : Type
  | var : Fin m → DifferencePolynomial m k
  | const : ℤ → DifferencePolynomial m k
  | add : DifferencePolynomial m k → DifferencePolynomial m k → DifferencePolynomial m k
  | mul : DifferencePolynomial m k → DifferencePolynomial m k → DifferencePolynomial m k
  | neg : DifferencePolynomial m k → DifferencePolynomial m k
  | apply : Fin k → DifferencePolynomial m k → DifferencePolynomial m k

def DifferencePolynomial.eval {m k : ℕ} {K : Type} [Field K] (σ : Fin k → K ≃+* K)
    (x : Fin m → K) : DifferencePolynomial m k → K
  | var i => x i
  | const c => c
  | add f g => f.eval σ x + g.eval σ x
  | mul f g => f.eval σ x * g.eval σ x
  | neg f => -f.eval σ x
  | apply j f => σ j (f.eval σ x)

structure DifferenceSystem where
  vars : ℕ
  automorphisms : ℕ
  equations : List (DifferencePolynomial vars automorphisms)
  inequations : List (DifferencePolynomial vars automorphisms)

def DifferenceSystem.spectrum (S : DifferenceSystem) : Set ℕ :=
  {p | p.Prime ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K p)
    (σ : Fin S.automorphisms → K ≃+* K) (x : Fin S.vars → K),
      (∀ f ∈ S.equations, f.eval σ x = 0) ∧ ∀ f ∈ S.inequations, f.eval σ x ≠ 0}

def IsExistentialSpectrum (S : Set ℕ) : Prop :=
  ∃ D : DifferenceSystem, D.spectrum = S

def oddOrderPrimes : Set ℕ :=
  {p | p.Prime ∧ p ≠ 2 ∧ Odd (orderOf (2 : ZMod p))}

def IsFrobeniusAt (K : Type) [Field K] [NumberField K] (p : ℕ) (σ : K ≃ₐ[ℚ] K) : Prop :=
  ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ (p : 𝓞 K) ∈ Q ∧ ∀ x : 𝓞 K, σ • x - x ^ p ∈ Q

def frobeniusCyclicSet (K : Type) [Field K] [NumberField K] (D : Set (K ≃ₐ[ℚ] K)) :
    Set ℕ :=
  {p | p.Prime ∧ ∃ σ, IsFrobeniusAt K p σ ∧ ∃ (n : ℕ) (h : K ≃ₐ[ℚ] K), h * σ ^ n * h⁻¹ ∈ D}

open DifferencePolynomial in
def oddOrderSystem (a : ℕ) : DifferenceSystem where
  vars := 2
  automorphisms := 2
  equations :=
    [.add (.apply 0 (.var 0)) (.neg (.mul (.const a) (.var 0))),
     .add (.apply 0 (.var 1)) (.neg (.var 1)),
     .add (.apply 1 (.var 0)) (.neg (.var 0)),
     .add (.apply 1 (.var 1)) (.var 1)]
  inequations := [.const 2, .const a, .var 0, .var 1]

def coprimeOrderSystem (a b : ℤ) : DifferenceSystem where
  vars := 2
  automorphisms := 2
  equations :=
    [.add (.apply 0 (.var 0)) (.neg (.mul (.const a) (.var 0))),
     .add (.apply 0 (.var 1)) (.neg (.var 1)),
     .add (.apply 1 (.var 0)) (.neg (.var 0)),
     .add (.apply 1 (.var 1)) (.neg (.mul (.const b) (.var 1)))]
  inequations := [.const a, .const b, .var 0, .var 1]

def HasRankThreeRealization (l s : Set ℕ) : Prop :=
  ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
    HasCharacteristicSets M l s s s

def RealizesFiniteChanges (s : Set ℕ) : Prop :=
  ∀ t : Set ℕ, t ⊆ primes → (s \ t).Finite → (t \ s).Finite →
    ∀ l : Set ℕ, l.Finite → l ⊆ t → HasRankThreeRealization l t

def FiniteFieldDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m k : ℕ) (n : Fin k → ℤ)
    (e : Set (DifferencePolynomial m k)) (d : List (DifferencePolynomial m k))
    (K : Type) [Field K] [CharP K p] (σ : K ≃+* K), (∀ z, σ z = z ^ p) →
    ∀ x : Fin m → K, (∀ f ∈ e, f.eval (fun i => σ ^ n i) x = 0) →
      (∀ f ∈ d, f.eval (fun i => σ ^ n i) x ≠ 0) →
      ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (τ : L ≃+* L)
        (y : Fin m → L), (∀ z, τ z = z ^ p) ∧
        (∀ f ∈ e, f.eval (fun i => τ ^ n i) y = 0) ∧
        ∀ f ∈ d, f.eval (fun i => τ ^ n i) y ≠ 0

def HasCommonBaseFields {n : ℕ} (M : Matroid (Fin n)) (s : Set ℕ) : Prop :=
  ∀ p ∈ s, ∃ (K : Type) (_ : Field K), ringChar K = p ∧
    IsAlgebraicOver M K ∧ IsAlgebraicOver M.dual K

def equivariantPrimes (K : Type) [Field K] [NumberField K] (D : Set (K ≃ₐ[ℚ] K)) : Set ℕ :=
  ⋃ g ∈ D, {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
    (φ : 𝓞 K →+* L) (σ : L ≃+* L), ∀ z, φ (g • z) = σ (φ z)}

namespace Statements

/-- R0463 Cofinite Frobenius flock characteristic sets: for every integer N ≥ 1 there is a simple
  rank-3 matroid M on 116(N − 1) + 47 elements with empty linear characteristic set such that the
  algebraic characteristic sets of M and its dual and the Frobenius flock characteristic set of M
  equal the set of primes not dividing N, and no field of characteristic dividing N admits a
  linear flock with support M or its dual even without the shift and constant-dimension axioms -/
def CofiniteFlockSets : Prop :=
  ∀ N : ℕ, 0 < N →
    ∃ M : Matroid (Fin (116 * (N - 1) + 47)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M ∅ {p | p.Prime ∧ ¬ p ∣ N} {p | p.Prime ∧ ¬ p ∣ N}
        {p | p.Prime ∧ ¬ p ∣ N} ∧
      ∀ Q, Q = M ∨ Q = M.dual →
      ∀ (K : Type) [Field K] (p : ℕ) [CharP K p]
        (V : (Fin (116 * (N - 1) + 47) → ℤ) →
          Submodule K (Fin (116 * (N - 1) + 47) → K)),
        (∀ a i, V a ⊓ LinearMap.ker (LinearMap.proj i) =
          (V (a + Pi.single i 1)).map (zeroAt K i)) →
        (∀ B, Q.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B)) → ¬ p ∣ N

/-- R0464 Frobenius flock characteristic sets and existential spectra (extending the realization in
  R0457): the Frobenius flock characteristic sets of finite matroids are exactly the sets S of
  primes p for which a fixed finite system of difference polynomial equations and inequations over ℤ
  is solvable in a finite field of characteristic p with finitely many existentially chosen
  automorphisms. Every such system has the same spectrum as one with one more variable, one more
  equation, the same number of automorphisms and no inequations. With finitely many variables and
  finitely many prescribed integral powers of Frobenius, a possibly infinite system of difference
  polynomial equations and finitely many inequations over ℤ solvable in a perfect field of
  characteristic p is solvable in a finite field of characteristic p with the same powers. The sets
  S are closed under finite unions, finite intersections and finite changes among primes. For each
  such S, let M range over finite matroids with Frobenius flock characteristic set S and write L
  for its linear characteristic set. Then L is a finite subset of S if 0 ∉ L or if M and its dual
  both have algebraic characteristic set S. In the latter case, for each p ∈ S both matroids admit
  algebraic representations over a common base field of characteristic p. Every finite L ⊆ S
  occurs in the latter case with M simple of rank 3 -/
def FlockSpectra : Prop :=
  (∀ (m k : ℕ) (e d : List (DifferencePolynomial m k)),
    ∃ f : List (DifferencePolynomial (m + 1) k), f.length = e.length + 1 ∧
      (DifferenceSystem.mk (m + 1) k f []).spectrum = (DifferenceSystem.mk m k e d).spectrum) ∧
  FiniteFieldDescent ∧
  IsExistentialSpectrum ∅ ∧ IsExistentialSpectrum primes ∧
  (∀ s, IsExistentialSpectrum s →
    (∀ t, t ⊆ primes → (s \ t).Finite → (t \ s).Finite → IsExistentialSpectrum t) ∧
    ∀ t, IsExistentialSpectrum t → IsExistentialSpectrum (s ∪ t) ∧
      IsExistentialSpectrum (s ∩ t)) ∧
  (∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ → 0 ∉ linearCharacteristicSet M →
    (linearCharacteristicSet M).Finite ∧ linearCharacteristicSet M ⊆ flockCharacteristicSet M) ∧
  (∀ (n : ℕ) (M : Matroid (Fin n)) (l s : Set ℕ), HasCharacteristicSets M l s s s →
    HasCommonBaseFields M s) ∧
  (∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    ∃ (m k : ℕ) (e : List (DifferencePolynomial m k)),
      (DifferenceSystem.mk m k e []).spectrum = flockCharacteristicSet M) ∧
  ∀ (s : Set ℕ), IsExistentialSpectrum s →
    ∀ l : Set ℕ,
      ((∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ HasCharacteristicSets M l s s s) →
        l.Finite ∧ l ⊆ s) ∧
      (l.Finite → l ⊆ s → HasRankThreeRealization l s)

/-- R0465 Multiplicative orders as characteristic sets: let S be either the set of odd primes p for
  which a fixed integer a is a unit of odd order modulo p or the set of primes p for which fixed
  integers b, c are units of coprime orders modulo p. For every set T of primes differing finitely
  from S and every finite L ⊆ T there is a finite simple rank-3 matroid with linear characteristic
  set L, algebraic and Frobenius flock characteristic sets T and dual algebraic characteristic set
  T -/
def OrderCharacteristicSets : Prop :=
  (∀ a : ℤ, RealizesFiniteChanges
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ a ∧ Odd (orderOf (a : ZMod p))}) ∧
  ∀ b c : ℤ, RealizesFiniteChanges
    {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ c ∧
      (orderOf (b : ZMod p)).Coprime (orderOf (c : ZMod p))}

/-- R0466 Frobenius cyclic subgroups and characteristic sets: for every finite Galois extension K/ℚ
  with group G and every D ⊆ G let S be the primes p for which some σ ∈ G inducing the pth power map
  modulo a prime above p generates a subgroup meeting a conjugate of D. Alternatively, for any
  number field K and D ⊆ Aut(K), let S be the primes p admitting a unital ring homomorphism from 𝓞 K
  to a finite field of characteristic p intertwining some g ∈ D with a field automorphism. For
  every set T of primes differing finitely from S and every finite L ⊆ T there is a finite simple
  rank-3 matroid with linear characteristic set L, algebraic and Frobenius flock characteristic
  sets T and dual algebraic characteristic set T -/
def CyclicCharacteristicSets : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (D : Set (K ≃ₐ[ℚ] K)),
    RealizesFiniteChanges (frobeniusCyclicSet K D)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (D : Set (K ≃ₐ[ℚ] K)),
    RealizesFiniteChanges (equivariantPrimes K D)

end Statements

end B0181
