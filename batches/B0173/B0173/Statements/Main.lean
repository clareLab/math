module

public import B0118.Statements.Main
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace B0173

open Matrix B0118
open scoped ComplexOrder Kronecker

abbrev TwoQubitMatrix : Type := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def pairOperator {n : ℕ} (M : TwoQubitMatrix) (i j : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun c c' => if ∀ k, k ≠ i → k ≠ j → c k = c' k then M (c i, c j) (c' i, c' j) else 0

noncomputable def hamiltonian {n : ℕ} (M : TwoQubitMatrix) (w : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ i, ∑ j, if i ≠ j then ((w i j : ℝ) : ℂ) • pairOperator M i j else 0

noncomputable def supportCount {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ w e.1 e.2 ≠ 0).card

def IsSparsifier {n : ℕ} (M : TwoQubitMatrix) (ε : ℝ) (w w' : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, i ≠ j → w i j = 0 → w' i j = 0) ∧
    (hamiltonian M w' - ((1 - ε : ℝ) : ℂ) • hamiltonian M w).PosSemidef ∧
    (((1 + ε : ℝ) : ℂ) • hamiltonian M w - hamiltonian M w').PosSemidef

noncomputable def minSparsifierSize {n : ℕ} (M : TwoQubitMatrix) (ε : ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sInf {k | ∃ w', IsSparsifier M ε w w' ∧ supportCount w' = k}

noncomputable def sparsificationNumber (M : TwoQubitMatrix) (n : ℕ) (ε : ℝ) : ℕ :=
  sSup {k | ∃ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) ∧ minSparsifierSize M ε w = k}

noncomputable def groundSpace {n : ℕ} (M : TwoQubitMatrix) (E : Finset (Fin n × Fin n)) :
    Submodule ℂ ((Fin n → Fin 2) → ℂ) :=
  ⨅ e ∈ E, LinearMap.ker (Matrix.toLin' (pairOperator M e.1 e.2))

def IsNonRedundant {n : ℕ} (M : TwoQubitMatrix) (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧ ∀ e ∈ E, groundSpace M (E.erase e) ≠ groundSpace M E

noncomputable def nonRedundancyNumber (M : TwoQubitMatrix) (n : ℕ) : ℕ :=
  sSup {k | ∃ E : Finset (Fin n × Fin n), IsNonRedundant M E ∧ E.card = k}

noncomputable def minEigenvalue {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  sInf (spectrum ℝ A)

noncomputable def maxEigenvalue {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  sSup (spectrum ℝ A)

noncomputable def conditionNumber {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ℝ :=
  maxEigenvalue A / minEigenvalue A

noncomputable def threshold (κ : ℝ) : ℝ :=
  (κ ^ 2 - 1) / (κ ^ 2 + 1)

noncomputable def biasedEnergy {n : ℕ} (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    ℝ :=
  ∑ c, if c i = 1 ∧ c j = 0 then
    ‖(s i : ℂ) * ψ c - (s j : ℂ) * ψ (c ∘ Equiv.swap i j)‖ ^ 2 else 0

noncomputable def comparisonConstant (K : ℝ) : ℝ :=
  164 * (9 / 4 : ℝ) ^ ⌈64 * K ^ 6 * Real.log K⌉₊

noncomputable section

open Finset

variable {n : ℕ}

def totalWeight (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then w i j else 0

def singleWeight (i₀ j₀ : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = i₀ ∧ j = j₀ then t else 0

def sideField (L : Finset (Fin n)) (α β : ℝ) : Fin n → ℝ := fun x => if x ∈ L then α else β

def bipartiteEnergy (s : Fin n → ℝ) (w : Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → Fin 2) → ℂ) :
    ℝ :=
  ∑ i, ∑ j, w i j * biasedEnergy s ψ i j

open scoped Classical in
def vertexSupport (w : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n) :=
  univ.filter fun x => ∃ y, w x y ≠ 0 ∨ w y x ≠ 0

def blockConstant (K : ℝ) : ℝ :=
  663552 * (16 * comparisonConstant K + 4) * comparisonConstant K * K ^ 2

def levelConstant (K : ℝ) (m : ℕ) : ℝ :=
  2 * (Real.log ⌈65536 * K ^ 2⌉₊ / Real.log 2 + 1 + (Nat.log 2 (2 * m) + 2)) + 8 / Real.log 2

def boundedRatioConstant (K : ℝ) (m : ℕ) : ℝ :=
  3 * (8192 * blockConstant K * levelConstant K m ^ 2 + 1)

def weightClassConstant (K : ℝ) (m : ℕ) : ℝ :=
  let A := 60000 * K ^ 2 * comparisonConstant K
  800 * boundedRatioConstant K m * ((Real.log (4 * A) + 9) / Real.log 2 + 1) + 1

def HasSimultaneousSparsifier {m : ℕ} (L : Finset (Fin n)) (α β : Fin m → ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) : Prop :=
  ∃ v : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ v i j) ∧ (∀ i j, w i j = 0 → v i j = 0) ∧
    (supportCount v : ℝ) ≤ t ∧
    ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ≤
        bipartiteEnergy (sideField L (α ν) (β ν)) v ψ ∧
      bipartiteEnergy (sideField L (α ν) (β ν)) v ψ ≤
        (1 + ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ

def supportFraction {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (ε : ℝ) : ℝ :=
  let a := minEigenvalue X
  let b := maxEigenvalue X
  let f := (1 - ε) * b ^ 2 - (1 + ε) * a ^ 2
  f / (f + 2 * ε * a * b)

def IsSeparationCoefficient (M : TwoQubitMatrix) (ε d : ℝ) : Prop :=
  (M.PosDef ∧ ε < threshold (conditionNumber M) ∧ d = supportFraction M ε / 3) ∨
    ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosDef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) ∧ ε < threshold (conditionNumber B) ∧
      d = 2 * supportFraction B ε / 9

end

namespace Statements

/-- R0435 Non-redundancy and sparsifier sizes for two-qubit terms, sharpening R0380: for n ∈ ℕ and 0
  ≤ ε < 1 let N(M) be the maximum non-redundant set size in R0381 and S(M) the maximum over
  nonnegative initial weights of the minimum ε-sparsifier size on their support in R0380. For X with
  extreme eigenvalues 0 < a ≤ b put f(X) = (1 − ε)b² − (1 + ε)a² and c(X) = f(X)/(f(X) + 2εab) when
  f(X) > 0. For nonzero singular positive semidefinite 4 × 4 complex M, N(M) ≥ ⌊n/2⌋. For rank-one
  positive semidefinite 2 × 2 matrices P, Q, N(P ⊗ Q) ≥ ⌊n²/4⌋. For M = P ⊗ B or B ⊗ P with 2 × 2
  matrices B positive definite and P positive semidefinite, f(B) ≤ 0 implies S(M) ≤ n. Now let n ≥
  2. For positive definite 4 × 4 complex M with extreme eigenvalues a ≤ b, N(M) = 1. If f(M) ≤ 0
  then S(M) = 1 and for any nonnegative input, retaining any one positive edge with weight (1 −
  ε)(b/a) times the total off-diagonal weight gives an ε-sparsifier. Otherwise S(M) ≥ ⌈c(M)⌊n/2⌋⌉.
  For rank-one P, Q as above, S(P ⊗ Q) < 4N(P ⊗ Q). For M = P ⊗ B or B ⊗ P with such P and positive
  definite B, N(M) = n ≤ S(M), with S(M) = n if f(B) ≤ 0 and S(M) ≥ ⌊n/2⌋⌈c(B)⌈n/2⌉⌉ otherwise -/
def ExactSizes : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε → ε < 1 →
    (∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ¬ M.PosDef →
      n / 2 ≤ nonRedundancyNumber M n) ∧
    (∀ P Q : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef → P.rank = 1 → Q.PosSemidef → Q.rank = 1 →
      n ^ 2 / 4 ≤ nonRedundancyNumber (P ⊗ₖ Q) n) ∧
    (∀ (M : TwoQubitMatrix) (P B : Matrix (Fin 2) (Fin 2) ℂ), P.PosSemidef → B.PosDef →
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) →
      (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 ≤ 0 →
      sparsificationNumber M n ε ≤ n) ∧
    (2 ≤ n →
      (∀ M : TwoQubitMatrix, M.PosDef →
        let a := minEigenvalue M
        let b := maxEigenvalue M
        let f := (1 - ε) * b ^ 2 - (1 + ε) * a ^ 2
        nonRedundancyNumber M n = 1 ∧
          (f ≤ 0 → sparsificationNumber M n ε = 1 ∧
            ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) → ∀ i j, i ≠ j → 0 < w i j →
              IsSparsifier M ε w (singleWeight i j ((1 - ε) * b / a * totalWeight w))) ∧
          (0 < f → ⌈f / (f + 2 * ε * a * b) * (n / 2 : ℕ)⌉₊ ≤ sparsificationNumber M n ε)) ∧
      (∀ P Q : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef → P.rank = 1 → Q.PosSemidef → Q.rank = 1 →
          sparsificationNumber (P ⊗ₖ Q) n ε < 4 * nonRedundancyNumber (P ⊗ₖ Q) n) ∧
      (∀ (M : TwoQubitMatrix) (P B : Matrix (Fin 2) (Fin 2) ℂ), P.PosSemidef → P.rank = 1 →
        B.PosDef → (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) →
          let a := minEigenvalue B
          let b := maxEigenvalue B
          let f := (1 - ε) * b ^ 2 - (1 + ε) * a ^ 2
          nonRedundancyNumber M n = n ∧ n ≤ sparsificationNumber M n ε ∧
            (f ≤ 0 → sparsificationNumber M n ε = n) ∧
            (0 < f → n / 2 * ⌈supportFraction B ε * (n - n / 2 : ℕ)⌉₊ ≤
              sparsificationNumber M n ε)))

/-- R0436 Weighted sparsification versus non-redundancy for two-qubit terms, extending R0381: let M
  be a positive semidefinite 4 × 4 complex matrix. For all n ∈ ℕ, ε ∈ ℝ, non-redundant sets E of
  ordered pairs of distinct qubits among n, w : E → ℝ and v : E → [0, ∞), v is an ε-sparsifier of w
  (R0380 with H = supp w, allowing signed w) exactly when (1 − ε)w ≤ v ≤ (1 + ε)w on E. With N and S
  defined as in R0435, N(M) ≤ S(M) for all n ∈ ℕ and 0 ≤ ε < 1. For M ≠ 0 and fixed 0 < ε < 1, some
  C satisfies S(M) ≤ C ln⁸(2n) N(M) for all n ≥ 2 exactly when (M, ε) is not below the threshold of
  R0381. Below it some d > 0 satisfies S(M) ≥ dn N(M) for all n ≥ 2, with d = c(M)/3 for positive
  definite M or 2c(B)/9 for a product representation as in R0435 with rank-one P and positive
  definite B -/
def WeightedSparsification : Prop :=
  (∀ M : TwoQubitMatrix, M.PosSemidef → ∀ (n : ℕ) (ε : ℝ),
    (∀ E : Finset (Fin n × Fin n), IsNonRedundant M E →
      ∀ w v : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ v i j) →
        (∀ i j, i ≠ j → (i, j) ∉ E → w i j = 0) →
        (∀ i j, i ≠ j → (i, j) ∉ E → v i j = 0) →
        (IsSparsifier M ε w v ↔ ∀ i j, (i, j) ∈ E →
          (1 - ε) * w i j ≤ v i j ∧ v i j ≤ (1 + ε) * w i j)) ∧
    (0 ≤ ε → ε < 1 → nonRedundancyNumber M n ≤ sparsificationNumber M n ε)) ∧
  (∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 →
    let T : Prop := (M.PosDef ∧ ε < threshold (conditionNumber M)) ∨
      ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosDef ∧
        (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) ∧ ε < threshold (conditionNumber B)
    ((∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
        (sparsificationNumber M n ε : ℝ) ≤ C * Real.log (2 * n) ^ 8 * nonRedundancyNumber M n) ↔
      ¬ T) ∧
    (T → ∃ c : ℝ, IsSeparationCoefficient M ε c ∧ 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * n * nonRedundancyNumber M n ≤ sparsificationNumber M n ε))

/-- R0437 Biased exchange energies on graphs and walks, supplementing R0382: for every K ≥ 1, a > 0,
  n ∈ ℕ, s ∈ [a, aK]ⁿ and ψ ∈ (ℂ²)^⊗n put d_ij = ⟨ψ, D_ij ψ⟩ with D_ij as in R0382 and d_ii = 0. For
  symmetric nonnegative zero-diagonal weights u, w with L_u ≤ L_w, Σ_{i<j} u_ij d_ij ≤ 146 · 2^⌈16K²
  ln K⌉ K⁴ Σ_{i<j} w_ij d_ij. For every sequence v₀,…,v_h of sites and m ∈ ℕ with h ≤ 2^m, d_{v₀v_h}
  ≤ (2K²)^m Σ_{i<h} d_{vᵢvᵢ₊₁} -/
def ExchangeEnergyBounds : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ a : ℝ, 0 < a → ∀ (n : ℕ) (s : Fin n → ℝ),
    (∀ i, a ≤ s i ∧ s i ≤ a * K) →
    ∀ ψ : (Fin n → Fin 2) → ℂ,
      (∀ u w : Matrix (Fin n) (Fin n) ℝ, IsWeight u → IsWeight w →
        (laplacian w - laplacian u).PosSemidef →
          ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0) ≤
            146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4 *
              ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0)) ∧
      (∀ (v : ℕ → Fin n) (h m : ℕ), h ≤ 2 ^ m →
        biasedEnergy s ψ (v 0) (v h) ≤
          (2 * K ^ 2) ^ m * ∑ i ∈ Finset.range h, biasedEnergy s ψ (v i) (v (i + 1)))

/-- R0438 Sparsifiers on directed cuts and for bounded weight ratios, extending R0380: for every
  positive semidefinite 4 × 4 complex M other than P ⊗ B or B ⊗ P with P, B positive semidefinite of
  order two and P of rank one, there are C, D > 0 such that for n ≥ 2, 0 < ε < 1 and nonnegative
  weights w on ordered pairs of distinct qubits, the minimum ε-sparsifier size on their support in
  R0380 is at most Cnℓ⁷/ε² on a directed cut L × Lᶜ, where ℓ = ln(2n). For θ > 0 and R ≥ 1 with all
  positive weights in [θ, Rθ], put q = 1 + ⌊log₂ R⌋ and let v count sites incident to positive
  edges. The size is at most 2(1 + ⌊log₂ n⌋)Dqnℓ⁶/ε² in general and Dqvℓ⁶/ε² on a directed cut. For
  K ≥ 1, m ∈ ℕ and any m fields in [1,K]ⁿ constant on each side of a directed cut, both cut bounds
  also hold for a common nonnegative reweighting supported on supp w preserving Σᵢⱼ w_ij d_ij of
  R0437 within 1 ± ε for all m fields and all ψ, with G = 164(9/4)^⌈64K⁶ ln K⌉, A = 60000K²G, T =
  2(log₂⌈65536K²⌉ + 3 + ⌊log₂ max(1,2m)⌋) + 8/ln 2, D = 3(8192 · 663552(16G + 4)GK²T² + 1) and C =
  800D((ln(4A) + 9)/ln 2 + 1) + 1 -/
def DirectedCutBounds : Prop :=
  (∀ M : TwoQubitMatrix, M.PosSemidef →
    (¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) → (∀ i, w i i = 0) →
        let cut := ∃ L : Finset (Fin n), ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L
        (cut → (minSparsifierSize M ε w : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2) ∧
        (∀ θ R : ℝ, 0 < θ → 1 ≤ R → (∀ i j, w i j ≠ 0 → θ ≤ w i j ∧ w i j ≤ R * θ) →
          let q : ℝ := Nat.log 2 ⌊R⌋₊ + 1
          (minSparsifierSize M ε w : ℝ) ≤
            ((Nat.log 2 n : ℝ) + 1) * 2 * (D * n * Real.log (2 * n) ^ 6 * q / ε ^ 2) ∧
          (cut → (minSparsifierSize M ε w : ℝ) ≤
            D * (vertexSupport w).card * Real.log (2 * n) ^ 6 * q / ε ^ 2))) ∧
  (∀ K : ℝ, 1 ≤ K → ∀ m n : ℕ, 2 ≤ n → ∀ (L : Finset (Fin n)) (α β : Fin m → ℝ),
    (∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) →
    ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) → (∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      HasSimultaneousSparsifier L α β w ε
        (weightClassConstant K m * n * Real.log (2 * n) ^ 7 / ε ^ 2) ∧
      ∀ θ R : ℝ, 0 < θ → 1 ≤ R → (∀ i j, w i j ≠ 0 → θ ≤ w i j ∧ w i j ≤ R * θ) →
        HasSimultaneousSparsifier L α β w ε (boundedRatioConstant K m * (vertexSupport w).card *
          Real.log (2 * n) ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) / ε ^ 2))

end Statements

end B0173
