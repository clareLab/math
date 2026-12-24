module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace B0088

open Matrix
open scoped ComplexOrder

noncomputable def connectivityParameter {r : ℕ} {n : Type*} [Fintype n] (α : ℝ)
    (A : Fin r → Matrix n n ℝ) : ℕ :=
  sInf {k : ℕ | ∀ T : Finset (Fin r), k ≤ T.card →
    ∃ i ∈ T, ((∑ j ∈ T.erase i, A j) - α • A i).PosSemidef}

noncomputable def connectivityThresholdConstant : ℝ :=
  (Real.sqrt (7 / 3) - 1) / 2

def matchingLaplacian {n : Type*} [DecidableEq n] (τ : Equiv.Perm n) : Matrix n n ℝ :=
  1 - Matrix.of fun x y => if τ x = y then 1 else 0

def swapOperator (n d : ℕ) (i j : Fin n) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y => if y = x ∘ Equiv.swap i j then 1 else 0

noncomputable def quantumCutHamiltonian (n d : ℕ) (w : Fin n → Fin n → ℝ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    (w p.1 p.2 : ℂ) • (1 - swapOperator n d p.1 p.2)

namespace Statements

/-- R0200 Logarithmic spectral sparsifiers of Cayley graphs on every finite group: for every finite
  group G of order N ≥ 2, all elements s_1, …, s_m of G, all weights w_i ≥ 0 and every ε ∈ (0, 1)
  there are weights w'_i ≥ 0, with w'_i = 0 whenever w_i = 0 and at most 2^76 ln N / ε² of them
  nonzero, such that (1 − ε) Σ_i w_i ‖π(s_i)v − v‖² ≤ Σ_i w'_i ‖π(s_i)v − v‖² ≤ (1 + ε) Σ_i w_i
  ‖π(s_i)v − v‖² for every unitary representation π of G on a complex Hilbert space and every vector
  v -/
def LogarithmicCayleySparsifiers : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    ∀ (m : ℕ) (s : Fin m → G) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((Finset.univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : G →* H ≃ₗᵢ[ℂ] H) (v : H),
        (1 - ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) ≤ ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ∧
        ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2)

/-- R0201 Quantum cut sparsifiers with n log n terms: for every n ≥ 2, all weights w_ij ≥ 0
  (1 ≤ i, j ≤ n) and every ε ∈ (0, 1) there are weights w'_ij ≥ 0, with w'_ij = 0 whenever w_ij = 0
  and at most 2^76 n ln n / ε² of the w'_ij with i < j nonzero, such that for every d the operators
  H = Σ_{i<j} w_ij (I − P_ij) and H' = Σ_{i<j} w'_ij (I − P_ij) on (ℂ^d)^{⊗n}, where P_ij exchanges
  the tensor factors i and j, satisfy (1 − ε)H ≤ H' ≤ (1 + ε)H in the Loewner order -/
def QuantumCutSparsifiers : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ w : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w i j) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ w' : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        2 ^ 76 * n * Real.log n / ε ^ 2 ∧
      ∀ d : ℕ,
        (quantumCutHamiltonian n d w' - (1 - ε) • quantumCutHamiltonian n d w).PosSemidef ∧
        ((1 + ε) • quantumCutHamiltonian n d w - quantumCutHamiltonian n d w').PosSemidef

/-- R0202 Total importance of the generators of a finite group is logarithmic: for every finite
  group G of order N ≥ 2, all elements s_1, …, s_m of G, all weights w_i ≥ 0, all unitary
  representations π_1, …, π_m of G on complex Hilbert spaces and all vectors v_1, …, v_m, v_i in the
  space of π_i, with E_i = Σ_j w_j ‖π_i(s_j)v_i − v_i‖², the sum of w_i ‖π_i(s_i)v_i − v_i‖² / E_i
  over the i with E_i > 0 is at most 256 ln N -/
def LogarithmicTotalImportance : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    ∀ (m : ℕ) (s : Fin m → G) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) →
    ∀ (H : Fin m → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
      [∀ i, CompleteSpace (H i)] (π : ∀ i, G →* H i ≃ₗᵢ[ℂ] H i) (v : ∀ i, H i),
      ∑ i, w i * ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2) ≤
        256 * Real.log (Fintype.card G)

/-- R0203 Sparsification is not bounded by the connectivity threshold: for every integer m ≥ 2 there
  are pairwise commuting real matrices A_1, …, A_m of size 4(m + 1), each the Laplacian of a perfect
  matching, whose connectivity threshold N*(A_1, …, A_m) = N((√(7/3) − 1)/2; A_1, …, A_m) is 3,
  while for every ε ∈ (0, 1) every family of weights μ_i ≥ 0 with (1 − ε) Σ_i A_i ≤ Σ_i μ_i A_i ≤
  (1 + ε) Σ_i A_i in the Loewner order has at least log m / log(2/(1 − ε)) nonzero members -/
def ConnectivityThresholdFails : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ A : Fin m → Matrix (Fin (4 * (m + 1))) (Fin (4 * (m + 1))) ℝ,
    (∀ i, ∃ τ : Equiv.Perm (Fin (4 * (m + 1))), (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      A i = matchingLaplacian τ) ∧
    (∀ i j, A i * A j = A j * A i) ∧ connectivityParameter connectivityThresholdConstant A = 3 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) →
      ((∑ i, μ i • A i) - (1 - ε) • (∑ i, A i)).PosSemidef →
      ((1 + ε) • (∑ i, A i) - ∑ i, μ i • A i).PosSemidef →
      Real.log m / Real.log (2 / (1 - ε)) ≤ ((Finset.univ.filter fun i => μ i ≠ 0).card : ℝ)

end Statements

end B0088
