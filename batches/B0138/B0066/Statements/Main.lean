module

public import B0055.Statements.Main
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

namespace B0066.Statements

open Finset B0055.Statements

/-- R0141 Symmetric 4-linear forms that are sums of l products of type 1|3 and m of type 2|2 are, on
  the common kernel of at most l + 10m/3 linear forms, combinations of the three pairings of at most
  m/3 symmetric bilinear forms: for every field K, every vector space V over K and every symmetric
  4-linear form T: V^4 → K that is a sum of l products a(x_A)b(x_{A^c}) with |A| ≠ 2 and m with |A|
  = 2, where ∅ ≠ A ⊊ {1, 2, 3, 4} and a and b are multilinear forms on V^A and V^{A^c}, there are k
  linear forms on V with 3k ≤ 3l + 10m, t symmetric bilinear forms B_1, …, B_t on V with 3t ≤ m and
  an invertible symmetric t × t matrix (c_ij) over K such that T(x_1, x_2, x_3, x_4) = Σ_{i,j} c_ij
  (B_i(x_1, x_2)B_j(x_3, x_4) + B_i(x_1, x_3)B_j(x_2, x_4) + B_i(x_1, x_4)B_j(x_2, x_3)) for all
  x_1, x_2, x_3, x_4 in the common kernel of the linear forms -/
def QuarticSymmetricDecomposition : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : (Fin 4 → V) →ₘₗ[K] K) (r : ℕ)
    (A : Fin r → Finset (Fin 4)) (a : (j : Fin r) → (A j → V) →ₘₗ[K] K)
    (b : (j : Fin r) → (((A j)ᶜ : Finset (Fin 4)) → V) →ₘₗ[K] K),
    (∀ (σ : Equiv.Perm (Fin 4)) (h : Fin 4 → V), T (h ∘ σ) = T h) →
    (∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty) →
    (∀ h, T h = ∑ j, a j (fun i => h i) * b j (fun i => h i)) →
    ∃ (k t : ℕ) (ℓ : Fin k → Module.Dual K V) (B : Fin t → LinearMap.BilinForm K V)
      (c : Matrix (Fin t) (Fin t) K),
      3 * k ≤ 3 * (univ.filter fun j => (A j).card ≠ 2).card +
        10 * (univ.filter fun j => (A j).card = 2).card ∧
      3 * t ≤ (univ.filter fun j => (A j).card = 2).card ∧
      (∀ i x y, B i x y = B i y x) ∧ c.IsSymm ∧ IsUnit c.det ∧
      ∀ h : Fin 4 → V, (∀ j s, ℓ s (h j) = 0) →
        T h = ∑ i, ∑ j, c i j * (B i (h 0) (h 1) * B j (h 2) (h 3) +
          B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 0) (h 3) * B j (h 1) (h 2))

/-- R0142 Non-classical polynomials of degree at most 4 in odd characteristic whose top derivative
  has partition rank at most R are functions of at most (31R + 3)/3 non-classical polynomials of
  degree at most 3: R0117 holds for d = 3 and every odd prime p with (31R + 3)/3 in place of C(1 +
  R)^C -/
def QuarticRankBound : Prop :=
  ∀ (p n R : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin 4 → Fin n → ZMod p) → ZMod p),
    p.Prime → p ≠ 2 → IsNonclassicalPoly 4 P → PartitionRankLE T R →
    (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      3 * m ≤ 31 * R + 3 ∧ (∀ i, IsNonclassicalPoly 3 (Q i)) ∧ ∀ x, P x = F fun i => Q i x

end B0066.Statements
