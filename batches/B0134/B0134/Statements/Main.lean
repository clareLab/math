module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace B0134.Statements

open Matrix MvPolynomial Module
open scoped Kronecker

universe u

noncomputable def orderedEval {K : Type u} [Field K] {n s : ℕ}
    (T : Fin s → Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin s) K) :
    Matrix (Fin n) (Fin n) K :=
  ∑ a ∈ f.support, f.coeff a • (List.ofFn fun j => T j ^ a j).prod

def CommutingTuplesRankStable (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (X : Fin m → Matrix (Fin n) (Fin n) K),
    (∀ i j, ((X i * X j - X j * X i).rank : ℝ) < δ * n) →
      ∃ X' : Fin m → Matrix (Fin n) (Fin n) K, (∀ i j, X' i * X' j = X' j * X' i) ∧
        ∀ i, ((X i - X' i).rank : ℝ) < ε * n ∧ (IsUnit (X i) → IsUnit (X' i))

def CommutingApproximation {K : Type u} [Field K] {n m s : ℕ} (ε : ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) K) (T : Fin s → Matrix (Fin n) (Fin n) K)
    (A' : Fin m → Matrix (Fin n) (Fin n) K) (T' : Fin s → Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, A' i * A' j = A' j * A' i) ∧ (∀ i j, A' i * T' j = T' j * A' i) ∧
    (∀ i j, T' i * T' j = T' j * T' i) ∧
    (∀ i, ((A i - A' i).rank : ℝ) < ε * n ∧ (IsUnit (A i) → IsUnit (A' i))) ∧
    ∀ j, ((T j - T' j).rank : ℝ) < ε * n ∧ (IsUnit (T j) → IsUnit (T' j))

def ReducedRelationsRankStable (m s q : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) K)
    (T : Fin s → Matrix (Fin n) (Fin n) K) (I : Ideal (MvPolynomial (Fin s) K)),
    IsReduced (MvPolynomial (Fin s) K ⧸ I) →
    FiniteDimensional K (MvPolynomial (Fin s) K ⧸ I) →
    finrank K (MvPolynomial (Fin s) K ⧸ I) ≤ q →
    (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) →
    (∀ i j, ((A i * T j - T j * A i).rank : ℝ) < δ * n) →
    (∀ i j, ((T i * T j - T j * T i).rank : ℝ) < δ * n) →
    (∀ f ∈ I, f.totalDegree ≤ q → ((orderedEval T f).rank : ℝ) < δ * n) →
    ∃ A' T', CommutingApproximation ε A T A' T' ∧
      ((∀ i j, T i * T j = T j * T i) → (∀ f ∈ I, orderedEval T f = 0) → T' = T)

def MultiplicationTableRankStable (m s q : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) K)
    (T : Fin s → Matrix (Fin n) (Fin n) K) (I : Ideal (MvPolynomial (Fin s) K))
    (Δ : Finset (Fin s →₀ ℕ)),
    IsReduced (MvPolynomial (Fin s) K ⧸ I) → 0 ∈ Δ → Δ.card ≤ q →
    LinearIndependent K (fun a : Δ => Ideal.Quotient.mk I (monomial (a : Fin s →₀ ℕ) (1 : K))) →
    Submodule.span K (Set.range fun a : Δ =>
      Ideal.Quotient.mk I (monomial (a : Fin s →₀ ℕ) (1 : K))) = ⊤ →
    (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) →
    (∀ i j, ((A i * T j - T j * A i).rank : ℝ) < δ * n) →
    (∀ j, ∀ a ∈ Δ, ∀ p : MvPolynomial (Fin s) K, (p.support : Set (Fin s →₀ ℕ)) ⊆ Δ →
      X j * monomial a 1 - p ∈ I →
      ((T j * orderedEval T (monomial a 1) - orderedEval T p).rank : ℝ) < δ * n) →
    ∃ A' T', CommutingApproximation ε A T A' T' ∧
      ((∀ j, ∀ a ∈ Δ, ∀ p : MvPolynomial (Fin s) K, (p.support : Set (Fin s →₀ ℕ)) ⊆ Δ →
        X j * monomial a 1 - p ∈ I → T j * orderedEval T (monomial a 1) = orderedEval T p) →
        T' = T)

def IsCyclicSubmodule {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a y z : Matrix ι ι K) (C : Submodule K (ι → K)) : Prop :=
  ∃ v : ι → K, C = Submodule.span K
    (Set.range fun e : ℕ × ℕ × ℕ => (a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) *ᵥ v)

def IsCocyclicSubmodule {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a y z : Matrix ι ι K) (C : Submodule K (ι → K)) : Prop :=
  (∀ v ∈ C, a *ᵥ v ∈ C ∧ y *ᵥ v ∈ C ∧ z *ᵥ v ∈ C) ∧
    ∃ w : ι → K, ∀ v ∈ C,
      (∀ e : ℕ × ℕ × ℕ, w ⬝ᵥ ((a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) *ᵥ v) = 0) → v = 0

/-- R0327 Almost commuting matrices of which s almost satisfy the relations of a reduced algebra of
  vector space dimension at most q are close in rank to commuting matrices, keeping invertibility,
  with a modulus explicit in that for m matrices, extending R0087: for all natural numbers m, s, q
  and real numbers ε > 0 and 0 < δ ≤ 1 such that for every field F, every n and all n × n matrices
  X₁, …, X_m over F with rank(X_iX_l − X_lX_i) < δn for all i, l there are pairwise commuting
  n × n matrices X′₁, …, X′_m over F with rank(X_i − X′_i) < εn/2 and X′_i invertible if X_i is,
  put δ′ = εδ/(2 max(1, m(m − 1)/2)(1 + 5q(q + 1)²(1 + 2sq²))); then for every field F, every n,
  all n × n matrices A₁, …, A_m, T₁, …, T_s over F and every ideal I of F[t₁, …, t_s] with
  F[t₁, …, t_s]/I reduced of dimension at most q over F, if the commutator of any two of A₁, …, A_m,
  T₁, …, T_s has rank < δ′n and rank f(T) < δ′n for every f ∈ I of total degree at most q, where
  f(T) = Σ_a c_a T₁^{a₁} ⋯ T_s^{a_s} for f = Σ_a c_a t₁^{a₁} ⋯ t_s^{a_s}, there are pairwise
  commuting n × n matrices A′₁, …, A′_m, T′₁, …, T′_s over F with rank(X − X′) < εn and X′
  invertible if X is for each X among A₁, …, A_m, T₁, …, T_s, and with T′_j = T_j for all j if
  the T_j commute pairwise and f(T) = 0 for every f ∈ I; and for every ε > 0 and all s, q there
  is δ′ > 0 such that this holds for m = 2 -/
def ReducedRelationsStability : Prop :=
  (∀ (m s q : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
    CommutingTuplesRankStable.{u} m (ε / 2) δ →
    ReducedRelationsRankStable.{u} m s q ε
      (ε * δ / (2 * ((max 1 (m.choose 2) : ℕ) : ℝ) *
        (1 + 5 * ((q * (q + 1) ^ 2 * (1 + 2 * s * q ^ 2) : ℕ) : ℝ))))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ s q : ℕ, ∃ δ : ℝ, 0 < δ ∧ ReducedRelationsRankStable.{u} 2 s q ε δ

/-- R0328 Almost commuting matrices of which s almost satisfy the multiplication table of a
  monomial basis of a reduced algebra are close in rank to commuting matrices, keeping
  invertibility, with a modulus explicit in that for m matrices: for all natural numbers m, s, q
  and real numbers ε > 0 and 0 < δ ≤ 1 such that for every field F, every n and all n × n
  matrices X₁, …, X_m over F with rank(X_iX_l − X_lX_i) < δn for all i, l there are pairwise
  commuting n × n matrices X′₁, …, X′_m over F with rank(X_i − X′_i) < εn/2 and X′_i invertible
  if X_i is, put δ′ = εδ/(2 max(1, m(m − 1)/2)(1 + 5q(q + 1)²(1 + 2sq))); then for every field
  F, every n, all n × n matrices A₁, …, A_m, T₁, …, T_s over F, every ideal I of F[t₁, …, t_s]
  with F[t₁, …, t_s]/I reduced and every set Δ of at most q exponents with 0 ∈ Δ such that the
  classes of the monomials t^a = t₁^{a₁} ⋯ t_s^{a_s}, a ∈ Δ, form a basis of F[t₁, …, t_s]/I, if
  rank(A_iA_l − A_lA_i) < δ′n and rank(A_iT_j − T_jA_i) < δ′n for all i, l, j and
  rank(T_jT^a − Σ_{b ∈ Δ} c_b T^b) < δ′n whenever a ∈ Δ and t_j t^a ≡ Σ_{b ∈ Δ} c_b t^b modulo
  I, where T^a = T₁^{a₁} ⋯ T_s^{a_s}, there are pairwise commuting n × n matrices A′₁, …, A′_m,
  T′₁, …, T′_s over F with rank(X − X′) < εn and X′ invertible if X is for each X among A₁, …,
  A_m, T₁, …, T_s, and with T′_j = T_j for all j if all these relations T_jT^a = Σ_{b ∈ Δ} c_b T^b
  hold -/
def MultiplicationTableModulus : Prop :=
  ∀ (m s q : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
    CommutingTuplesRankStable.{u} m (ε / 2) δ →
    MultiplicationTableRankStable.{u} m s q ε
      (ε * δ / (2 * ((max 1 (m.choose 2) : ℕ) : ℝ) *
        (1 + 5 * ((q * (q + 1) ^ 2 * (1 + 2 * s * q) : ℕ) : ℝ))))

/-- R0329 Robust obstruction to cyclic and to co-cyclic decompositions of commuting triples near a
  square-zero pair, with the constant 9/10 attained near copies of the Kronecker module of
  dimension vector (2, 3): let y₀, z₀ be square matrices over a field F indexed by a finite set
  of size n with y₀² = y₀z₀ = z₀² = 0, let θ be the rank of the block matrix (y₀ z₀ 0; 0 y₀ z₀)
  minus n and Ξ = rank(y₀ z₀) − rank(y₀; z₀); for all pairwise commuting matrices a, y, z
  over F with the same index set, with r = rank(y − y₀) + rank(z − z₀), and every independent
  family of F[a, y, z]-submodules C₁, …, C_k of F^n with sum U of codimension w: if every C_i is
  cyclic then 2w ≥ θ − 5r and w ≥ −Ξ − 5r, and if every C_i is co-cyclic (an F[a, y, z]-submodule
  with a linear form λ such that every nonzero v ∈ C_i has λ(a^α y^β z^γ v) ≠ 0 for some α, β, γ)
  then 2w ≥ Ξ − 8r; for every natural number m, n = 5m, y₀ = 1_m ⊗ Y and z₀ = 1_m ⊗ Z, with Y, Z
  the 5 × 5 matrices over F sending e₁ ↦ e₃, e₂ ↦ e₄, respectively e₁ ↦ e₄, e₂ ↦ e₅, and e₃, e₄,
  e₅ ↦ 0, every such cyclic family has dim U ≤ 9n/10 + 5r/2, every such co-cyclic family has
  dim U ≤ 9n/10 + 4r, and for even m there is an independent family of cyclic
  F[y₀, z₀]-submodules of F^n with sum of dimension 9n/10 -/
def SquareZeroDecompositionBound : Prop :=
  (∀ (K : Type u) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (y₀ z₀ a y z : Matrix ι ι K),
    y₀ * y₀ = 0 → y₀ * z₀ = 0 → z₀ * z₀ = 0 → a * y = y * a → a * z = z * a → y * z = z * y →
    ∀ (k : ℕ) (C : Fin k → Submodule K (ι → K)), iSupIndep C →
      let r : ℤ := (y - y₀).rank + (z - z₀).rank
      let w : ℤ := (Fintype.card ι : ℤ) - finrank K ↥(⨆ i, C i)
      let θ : ℤ := ((fromRows (fromCols (fromCols y₀ z₀) 0) (fromCols (fromCols 0 y₀) z₀)).rank
        : ℤ) - Fintype.card ι
      let Ξ : ℤ := ((fromCols y₀ z₀).rank : ℤ) - (fromRows y₀ z₀).rank
      ((∀ i, IsCyclicSubmodule a y z (C i)) → θ - 5 * r ≤ 2 * w ∧ -Ξ - 5 * r ≤ w) ∧
        ((∀ i, IsCocyclicSubmodule a y z (C i)) → Ξ - 8 * r ≤ 2 * w)) ∧
  ∀ (K : Type u) [Field K] (m : ℕ),
    let y₀ : Matrix (Fin m × Fin 5) (Fin m × Fin 5) K := (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ
      !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0]
    let z₀ : Matrix (Fin m × Fin 5) (Fin m × Fin 5) K := (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ
      !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0]
    (∀ a y z : Matrix (Fin m × Fin 5) (Fin m × Fin 5) K,
      a * y = y * a → a * z = z * a → y * z = z * y →
      ∀ (k : ℕ) (C : Fin k → Submodule K (Fin m × Fin 5 → K)), iSupIndep C →
        let r := (y - y₀).rank + (z - z₀).rank
        ((∀ i, IsCyclicSubmodule a y z (C i)) →
          10 * finrank K ↥(⨆ i, C i) ≤ 45 * m + 25 * r) ∧
        ((∀ i, IsCocyclicSubmodule a y z (C i)) →
          10 * finrank K ↥(⨆ i, C i) ≤ 45 * m + 40 * r)) ∧
    (Even m → ∃ (k : ℕ) (C : Fin k → Submodule K (Fin m × Fin 5 → K)), iSupIndep C ∧
      (∀ i, IsCyclicSubmodule 0 y₀ z₀ (C i)) ∧ 2 * finrank K ↥(⨆ i, C i) = 9 * m)

/-- R0330 An operator commuting with y and almost commuting with z, on a module over
  F[y, z]/(y, z)², at rank distance at least n/4 from every module endomorphism: for every field
  F and every positive n divisible by 4 there are n × n matrices y, z, X over F with yz = zy,
  y² = yz = z² = 0, Xy = yX and rank(Xz − zX) = 1 such that rank(X − X′) ≥ n/4 for every n × n
  matrix X′ over F commuting with y and z -/
def SquareZeroCommutantDistance : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ), 0 < n → 4 ∣ n →
    ∃ y z X : Matrix (Fin n) (Fin n) K, y * z = z * y ∧ y * y = 0 ∧ y * z = 0 ∧ z * z = 0 ∧
      X * y = y * X ∧ (X * z - z * X).rank = 1 ∧
      ∀ X' : Matrix (Fin n) (Fin n) K, X' * y = y * X' → X' * z = z * X' →
        n ≤ 4 * (X - X').rank

end B0134.Statements
