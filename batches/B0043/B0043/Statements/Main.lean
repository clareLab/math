module

public import B0021.Statements.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0043.Statements

open Finset

universe u v w

abbrev Tensor (p : ℕ) (ι : Type u) (K : Type v) : Type (max u v) := (Fin p → ι) → K

section

variable {p : ℕ} {ι : Type u} {κ : Type w} {K : Type v}

def Restricts [CommSemiring K] [Fintype ι] (S : Tensor p ι K) (T : Tensor p κ K) : Prop :=
  ∃ A : Fin p → κ → ι → K, ∀ y, T y = ∑ x, (∏ i, A i (y i) (x i)) * S x

def tensorPower [CommMonoid K] (S : Tensor p ι K) (m : ℕ) : Tensor p (Fin m → ι) K :=
  fun x => ∏ k, S fun i => x i k

def RestrictsAfterMerging [CommSemiring K] [Fintype ι] (i j : Fin p) (S : Tensor p ι K)
    (T : Tensor p κ K) : Prop :=
  ∃ (H : κ × κ → ι × ι → K) (A : Fin p → κ → ι → K), ∀ y,
    T y = ∑ x, H (y i, y j) (x i, x j) *
      (∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, A k (y k) (x k)) * S x

noncomputable def flatteningRank [CommSemiring K] [Fintype ι] (k : Fin p) (S : Tensor p ι K) :
    ℕ :=
  (Matrix.of fun (a : ι) (r : {l // l ≠ k} → ι) => S ((Equiv.funSplitAt k ι).symm (a, r))).rank

noncomputable def conversionRate [CommSemiring K] [Fintype ι] (S : Tensor p ι K)
    (T : Tensor p κ K) : ENNReal :=
  ⨆ (m : ℕ) (h : ℕ) (_ : 0 < m) (_ : Restricts (tensorPower S m) (tensorPower T h)),
    (h : ENNReal) / (m : ENNReal)

end

/-- R0097 Conversion rate at least 1/(2p − 2) from a p-party tensor to any tensor it restricts to
  after every merging of two parties: for every p ≥ 3, every field K and all p-party tensors S and T
  over K with finite local index sets I and J such that, after any two of the parties are merged
  into one, S restricts to T, the ((2p − 2)n + p − 2)-th tensor power of S restricts to the n-th
  tensor power of T for every n ≥ 1, already the (2p − 2)n-th tensor power does if K has more
  elements than I, and the conversion rate from S to T is at least 1/(2p − 2) -/
def RatePairMerging : Prop :=
  ∀ (p : ℕ), 3 ≤ p → ∀ (K : Type v) [Field K] (I : Type u) (J : Type w) [Fintype I]
    [Fintype J] (S : Tensor p I K) (T : Tensor p J K),
    (∀ i j : Fin p, i < j → RestrictsAfterMerging i j S T) →
      (∀ n : ℕ, 0 < n →
        Restricts (tensorPower S ((2 * p - 2) * n + (p - 2))) (tensorPower T n)) ∧
      ((Fintype.card I : ℕ∞) < ENat.card K → ∀ n : ℕ, 0 < n →
        Restricts (tensorPower S ((2 * p - 2) * n)) (tensorPower T n)) ∧
      1 / ((2 * p - 2 : ℕ) : ENNReal) ≤ conversionRate S T

/-- R0098 Conversion with 6n + 2 copies between four-party tensors that no grouping distinguishes:
  for every field K and all four-party tensors S and T over K with a common finite local index set I
  that agree up to a permutation of each group's local basis under every merging of the four parties
  into fewer groups, the (6n + 2)-th tensor power of each of S and T restricts to the n-th tensor
  power of the other for every n ≥ 1, and already the 6n-th tensor power does if K has more elements
  than I -/
def FourPartyCopies : Prop :=
  ∀ (K : Type v) [Field K] (I : Type u) [Fintype I] (S T : B0021.Statements.Tensor I K),
    (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → B0021.Statements.GroupedEquivalent c S T) →
      (∀ n : ℕ, 0 < n →
        B0021.Statements.Restricts (B0021.Statements.tensorPower S (6 * n + 2))
            (B0021.Statements.tensorPower T n) ∧
          B0021.Statements.Restricts (B0021.Statements.tensorPower T (6 * n + 2))
            (B0021.Statements.tensorPower S n)) ∧
      ((Fintype.card I : ℕ∞) < ENat.card K → ∀ n : ℕ, 0 < n →
        B0021.Statements.Restricts (B0021.Statements.tensorPower S (6 * n))
            (B0021.Statements.tensorPower T n) ∧
          B0021.Statements.Restricts (B0021.Statements.tensorPower T (6 * n))
            (B0021.Statements.tensorPower S n))

/-- R0099 Conversion rate at least 1/4 from a three-party tensor to any tensor with no larger
  flattening ranks: for every field K and all three-party tensors S and T over K with finite local
  index sets I and J such that for each k the k-th flattening rank of T is at most that of S, the
  (4n + 1)-th tensor power of S restricts to the n-th tensor power of T for every n ≥ 1, already the
  4n-th tensor power does if K has more elements than I, and the conversion rate from S to T is at
  least 1/4 -/
def RateFlattening : Prop :=
  ∀ (K : Type v) [Field K] (I : Type u) (J : Type w) [Fintype I] [Fintype J]
    (S : Tensor 3 I K) (T : Tensor 3 J K),
    (∀ k : Fin 3, flatteningRank k T ≤ flatteningRank k S) →
      (∀ n : ℕ, 0 < n → Restricts (tensorPower S (4 * n + 1)) (tensorPower T n)) ∧
      ((Fintype.card I : ℕ∞) < ENat.card K → ∀ n : ℕ, 0 < n →
        Restricts (tensorPower S (4 * n)) (tensorPower T n)) ∧
      1 / 4 ≤ conversionRate S T

end B0043.Statements
