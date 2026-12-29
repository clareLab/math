module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.Topology.Constructions

@[expose] public section

namespace B0187.Statements

noncomputable section

open Filter Topology

universe u v

abbrev RankFunction (R : Type u) : Type u :=
  (m n : ℕ) → Matrix (Fin m) (Fin n) R → ℝ

def directSum {R : Type u} [Zero R] {m n s t : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin s) (Fin t) R) : Matrix (Fin (m + s)) (Fin (n + t)) R :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def upperTriangular {R : Type u} [Zero R] {m n s t : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin m) (Fin t) R) (B : Matrix (Fin s) (Fin t) R) :
    Matrix (Fin (m + s)) (Fin (n + t)) R :=
  (Matrix.fromBlocks A C 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

structure IsSylvesterRank {R : Type u} [Ring R] (r : RankFunction R) : Prop where
  nonneg : ∀ m n (A : Matrix (Fin m) (Fin n) R), 0 ≤ r m n A
  zero : ∀ m n, r m n 0 = 0
  one : r 1 1 1 = 1
  mul_le_left : ∀ l m n (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R),
    r l n (A * B) ≤ r l m A
  mul_le_right : ∀ l m n (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R),
    r l n (A * B) ≤ r m n B
  rank_directSum : ∀ m n s t (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin s) (Fin t) R),
    r (m + s) (n + t) (directSum A B) = r m n A + r s t B
  le_rank_upperTriangular : ∀ m n s t (A : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin m) (Fin t) R)
    (B : Matrix (Fin s) (Fin t) R), r m n A + r s t B ≤ r (m + s) (n + t) (upperTriangular A C B)

abbrev SylvesterRankSpace (R : Type u) [Ring R] : Type u :=
  {r : RankFunction R // IsSylvesterRank r}

def RankFunction.comap {A : Type u} {D : Type v} [Ring A] [Ring D] (f : A →+* D)
    (r : RankFunction D) : RankFunction A :=
  fun m n X => r m n (X.map f)

def RankFunction.IsFaithful {R : Type u} [Ring R] (r : RankFunction R) : Prop :=
  ∀ a : R, r 1 1 (Matrix.of fun _ _ => a) = 0 → a = 0

def RankFunction.IsUnique {R : Type u} [Ring R] (r : RankFunction R) : Prop :=
  IsSylvesterRank r ∧ ∀ s : RankFunction R, IsSylvesterRank s → s = r

def expandedRank {k : Type v} [Field k] {n : ℕ → ℕ}
    (θ : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) (i : ℕ) : ℝ :=
  ((θ i).rank : ℝ) / n i

def expandMatrix {R : Type u} {k : Type v} {n : ℕ → ℕ}
    (θ : R → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) {m l : ℕ}
    (X : Matrix (Fin m) (Fin l) R) (i : ℕ) : Matrix (Fin m × Fin (n i)) (Fin l × Fin (n i)) k :=
  Matrix.of fun p q => θ (X p.1 q.1) i p.2 q.2

def IsMatrixRealizable (k : Type v) [Field k] {R : Type u} [Ring R] (r : RankFunction R) :
    Prop :=
  ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : R → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k),
    (∀ i, 0 < n i) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a + b) i - θ a i - θ b i) ω (𝓝 0)) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a * b) i - θ a i * θ b i) ω (𝓝 0)) ∧
    Tendsto (expandedRank fun i => θ 1 i - 1) ω (𝓝 0) ∧
    ∀ m l (X : Matrix (Fin m) (Fin l) R),
      Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (r m l X))

def IsAlgebraRealizable (k : Type v) [Field k] {R : Type u} [Ring R] [Algebra k R]
    (r : RankFunction R) : Prop :=
  ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : R → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k),
    (∀ i, 0 < n i) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a + b) i - θ a i - θ b i) ω (𝓝 0)) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a * b) i - θ a i * θ b i) ω (𝓝 0)) ∧
    (∀ (c : k) a, Tendsto (expandedRank fun i => θ (c • a) i - c • θ a i) ω (𝓝 0)) ∧
    Tendsto (expandedRank fun i => θ 1 i - 1) ω (𝓝 0) ∧
    ∀ m l (X : Matrix (Fin m) (Fin l) R),
      Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (r m l X))

def IsLinearSoficAlgebra (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A] : Prop :=
  ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k),
    (∀ i, 0 < n i) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a + b) i - θ a i - θ b i) ω (𝓝 0)) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a * b) i - θ a i * θ b i) ω (𝓝 0)) ∧
    (∀ (c : k) a, Tendsto (expandedRank fun i => θ (c • a) i - c • θ a i) ω (𝓝 0)) ∧
    Tendsto (expandedRank fun i => θ 1 i - 1) ω (𝓝 0) ∧
    ∀ a, a ≠ 0 → ¬ Tendsto (expandedRank (θ a)) ω (𝓝 0)

def IsLinearSoficNonUnital (k : Type v) [Field k] (A : Type u) [NonUnitalRing A] [Module k A] :
    Prop :=
  ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k),
    (∀ i, 0 < n i) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a + b) i - θ a i - θ b i) ω (𝓝 0)) ∧
    (∀ a b, Tendsto (expandedRank fun i => θ (a * b) i - θ a i * θ b i) ω (𝓝 0)) ∧
    (∀ (c : k) a, Tendsto (expandedRank fun i => θ (c • a) i - c • θ a i) ω (𝓝 0)) ∧
    ∀ a, a ≠ 0 → ¬ Tendsto (expandedRank (θ a)) ω (𝓝 0)

def HasCountableDimension (k : Type v) [Field k] (A : Type u) [AddCommGroup A] [Module k A] :
    Prop :=
  ∃ s : ℕ → A, Submodule.span k (Set.range s) = ⊤

def IsGeneratedAsRing (m : ℕ) (D : Type u) [Ring D] : Prop :=
  ∃ g : Fin m → D, Subring.closure (Set.range g) = ⊤

def IsGeneratedAsAlgebra (k : Type v) [Field k] (m : ℕ) (D : Type u) [Ring D] [Algebra k D] :
    Prop :=
  ∃ g : Fin m → D, Algebra.adjoin k (Set.range g) = ⊤

def HasLocallySubexponentialGrowth (k : Type v) [Field k] (A : Type u) [Ring A]
    [Algebra k A] : Prop :=
  ∀ W : Submodule k A, W.FG → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    (Module.finrank k ↥((1 ⊔ W) ^ n) : ℝ) ≤ C * Real.exp (ε * n)

def wordSpan {k : Type v} [Field k] {A : Type u} [NonUnitalRing A] [Module k A]
    (W : Submodule k A) : ℕ → Submodule k A
  | 0 => ⊥
  | n + 1 => W ⊔ Submodule.span k (Set.image2 (· * ·) (W : Set A) (wordSpan W n : Set A))

def HasLocallySubexponentialGrowthNonUnital (k : Type v) [Field k] (A : Type u)
    [NonUnitalRing A] [Module k A] : Prop :=
  ∀ W : Submodule k A, W.FG → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    (Module.finrank k ↥(wordSpan W n) : ℝ) ≤ C * Real.exp (ε * n)

def IsVonNeumannRegular (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ∃ b : R, a * b * a = a

def doubleDiagonal {R : Type u} [Zero R] {m : ℕ} (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) R :=
  Matrix.of fun i j =>
    if i.val / 2 ^ m = j.val / 2 ^ m then
      X ⟨i.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
        ⟨j.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    else 0

def blockExpand {R : Type u} {q a b : ℕ} (X : Matrix (Fin a) (Fin b) (Matrix (Fin q) (Fin q) R)) :
    Matrix (Fin (a * q)) (Fin (b * q)) R :=
  Matrix.of fun i j => X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

def IsDyadicMatrixCompletion {A : Type u} {D : Type v} [Ring A] [Ring D] (f : A →+* D) : Prop :=
  ∃ ι : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A →+* D,
    (∀ a, ι 0 (Matrix.of fun _ _ => a) = f a) ∧
    (∀ m X, ι (m + 1) (doubleDiagonal X) = ι m X) ∧
    (∀ m, Function.Injective (ι m)) ∧
    (∀ r : RankFunction D, IsSylvesterRank r →
      ∀ m a b (X : Matrix (Fin a) (Fin b) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A)),
        r a b (X.map (ι m)) =
          RankFunction.comap f r (a * 2 ^ m) (b * 2 ^ m) (blockExpand X) / 2 ^ m) ∧
    ∀ a b (X : Matrix (Fin a) (Fin b) D) (ε : ℝ), 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      ∃ Y : Matrix (Fin a) (Fin b) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A),
        ∀ r : RankFunction D, IsSylvesterRank r → r a b (X - Y.map (ι m)) < ε

def StrictRankComparison {R : Type*} [Ring R] (r : RankFunction R) : Prop :=
  ∀ {a b c d : ℕ} (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin c) (Fin d) R),
    r a b X < r c d Y →
      ∃ (P : Matrix (Fin a) (Fin c) R) (Q : Matrix (Fin d) (Fin b) R), P * Y * Q = X

def HasSameCentre {A : Type u} {D : Type v} [Ring A] [Ring D] (f : A →+* D) : Prop :=
  ∀ d : D, d ∈ Set.center D ↔ ∃ a ∈ Set.center A, f a = d

def IsRankHomeomorphism {A : Type u} {D : Type v} [Ring A] [Ring D] (f : A →+* D) : Prop :=
  ∃ e : SylvesterRankSpace D ≃ₜ SylvesterRankSpace A,
    (∀ r, (e r).1 = r.1.comap f) ∧
    ∀ (r s t : SylvesterRankSpace D) (a : ℝ),
      (∀ m n X, t.1 m n X = a * r.1 m n X + (1 - a) * s.1 m n X) →
      ∀ m n X, (e t).1 m n X = a * (e r).1 m n X + (1 - a) * (e s).1 m n X

end

end B0187.Statements
