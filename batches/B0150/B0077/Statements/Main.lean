module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sum
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace B0077

open Filter Topology

noncomputable def vonNeumannEntropy {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix κ κ ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ k, Real.negMulLog (h.eigenvalues k) / Real.log 2 else 0

noncomputable def shannonEntropy {κ : Type*} [Fintype κ] (p : κ → ℝ) : ℝ :=
  ∑ k, Real.negMulLog (p k) / Real.log 2

noncomputable def euclideanNorm {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ :=
  Real.sqrt (∑ k, ‖v k‖ ^ 2)

noncomputable def frobeniusNorm {κ μ : Type*} [Fintype κ] [Fintype μ] (M : Matrix κ μ ℂ) : ℝ :=
  Real.sqrt (∑ x, ∑ y, ‖M x y‖ ^ 2)

section States

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

noncomputable def reducedState (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    Matrix (∀ i : {i // i ∈ A}, Fin (D i)) (∀ i : {i // i ∈ A}, Fin (D i)) ℂ :=
  fun x y => ∑ z : (∀ i : {i // i ∉ A}, Fin (D i)),
    ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i))).symm (x, z)) *
      star (ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i))).symm (y, z)))

noncomputable def averageEntanglementEntropy (ψ : (∀ i, Fin (D i)) → ℂ) : ℝ :=
  (∑ A : Finset ι, vonNeumannEntropy (reducedState ψ A)) / 2 ^ Fintype.card ι

def productVector (u : ∀ i, Fin (D i) → ℂ) : (∀ i, Fin (D i)) → ℂ :=
  fun x => ∏ i, u i (x i)

end States

noncomputable def permutationMatrixState (r : ℕ) : (Fin r × Fin r → Fin 2) → ℂ :=
  fun x => ∑ σ : Equiv.Perm (Fin r),
    if x = (fun p => if σ p.1 = p.2 then 1 else 0) then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) / (Real.sqrt r.factorial : ℂ)
    else 0

noncomputable def choiVector {n q : ℕ} (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    (Fin n ⊕ Fin n → Fin q) → ℂ :=
  fun w => U (fun i => w (Sum.inr i)) (fun i => w (Sum.inl i)) / (Real.sqrt (q ^ n) : ℂ)

def productOperator {n q : ℕ} (V : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
  fun x y => ∏ i, V i (x i) (y i)

def permutationOperator {n q : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
  fun x y => if y = x ∘ π then 1 else 0

namespace Statements

/-- R0166 Orthonormal product bases of small coefficient entropy for states of small average
  entanglement entropy: for all natural numbers n ≥ 1 and d ≥ 2, all d_1, …, d_n in {1, …, d} and
  every unit vector ψ in ℂ^(d_1) ⊗ ⋯ ⊗ ℂ^(d_n), with E the average over all sets A ⊆ {1, …, n} of
  the von Neumann entropy in bits of the reduced state of ψ on A, there is an orthonormal basis of
  product vectors in which the squared absolute values of the coordinates of ψ have Shannon entropy
  in bits at most n(h(α) + α log₂(d − 1)), where α = min(1 − 1/d, 500E/n) and h is the binary
  entropy function in bits -/
def ProductBasisEntropyBound : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → ∀ D : Fin n → ℕ, (∀ i, 1 ≤ D i ∧ D i ≤ d) →
    ∀ ψ : (∀ i, Fin (D i)) → ℂ, star ψ ⬝ᵥ ψ = 1 →
      ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
        (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
        shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
          n * (Real.binEntropy (min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n)) /
              Real.log 2 +
            min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) *
              Real.logb 2 ((d : ℝ) - 1))

/-- R0167 Sublinear average entanglement entropy is equivalent to approximation by subexponentially
  many product vectors: for every natural number d ≥ 2, all d_(n,i) in {1, …, d} (n ∈ ℕ, 1 ≤ i ≤ n)
  and unit vectors ψ_n in ℂ^(d_(n,1)) ⊗ ⋯ ⊗ ℂ^(d_(n,n)), with E_n the average over all sets A ⊆
  {1, …, n} of the von Neumann entropy of the reduced state of ψ_n on A, E_n/n → 0 if and only if
  there are natural numbers K_n and sums φ_n of K_n product vectors with ‖ψ_n − φ_n‖ → 0 and
  (log₂ K_n)/n → 0 -/
def SublinearEntropyIffProductApproximation : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ D : ∀ n : ℕ, Fin n → ℕ, (∀ n i, 1 ≤ D n i ∧ D n i ≤ d) →
    ∀ ψ : ∀ n, (∀ i, Fin (D n i)) → ℂ, (∀ n, star (ψ n) ⬝ᵥ ψ n = 1) →
      (Tendsto (fun n => averageEntanglementEntropy (ψ n) / n) atTop (𝓝 0) ↔
        ∃ (K : ℕ → ℕ) (u : ∀ n, Fin (K n) → ∀ i, Fin (D n i) → ℂ),
          Tendsto (fun n => euclideanNorm (ψ n - ∑ k, productVector (u n k))) atTop (𝓝 0) ∧
          Tendsto (fun n => Real.logb 2 (K n) / n) atTop (𝓝 0))

/-- R0168 A state on r² qubits with entanglement entropy at most log₂ C(2r, r) and coefficient
  entropy at least log₂ r! in every orthonormal product basis: for every natural number r ≥ 1 the
  vector ψ = (r!)^(−1/2) Σ_σ sgn(σ) e_σ, where σ runs over the permutations of {1, …, r} and e_σ is
  the standard basis vector with entry 1 exactly at the positions (i, σ(i)), is a unit vector whose
  reduced state on every set of positions has von Neumann entropy in bits at most log₂ C(2r, r),
  whose squared absolute inner product with every unit product vector is at most 1/r!, and whose
  coordinates in every orthonormal basis of product vectors have squared absolute values of Shannon
  entropy in bits at least log₂ r! -/
def AntisymmetricStateLowerBound : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    star (permutationMatrixState r) ⬝ᵥ permutationMatrixState r = 1 ∧
    (∀ A : Finset (Fin r × Fin r),
      vonNeumannEntropy (reducedState (D := fun _ => 2) (permutationMatrixState r) A) ≤
        Real.logb 2 ((2 * r).choose r)) ∧
    (∀ u : Fin r × Fin r → Fin 2 → ℂ, ∏ p, ∑ k, ‖u p k‖ ^ 2 = 1 →
      ‖star (productVector (D := fun _ => 2) u) ⬝ᵥ permutationMatrixState r‖ ^ 2 ≤
        1 / r.factorial) ∧
    ∀ u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) →
        Real.logb 2 r.factorial ≤ shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2)

/-- R0169 Sublinear average least entanglement entropy of Choi states is equivalent to approximation
  by one relabelling of subexponentially many products of one-site unitaries: for every natural
  number q ≥ 2 and unitaries U_n on (ℂ^q)^⊗n (n ∈ ℕ), with e_n the average over all sets I ⊆
  {1, …, n} of the least von Neumann entropy, over all J ⊆ {1, …, n}, of the reduced state of the
  Choi state of U_n on the inputs in I and the outputs in J, e_n/n → 0 if and only if there are
  permutations π_n of {1, …, n}, natural numbers M_n, complex numbers c_(n,1), …, c_(n,M_n) and
  unitaries V_(n,a,i) on ℂ^q with (log₂ M_n)/n → 0, log₂(1 + Σ_a |c_(n,a)|)/n → 0 and q^(−n/2)
  ‖U_n − P_(π_n) Σ_a c_(n,a) V_(n,a,1) ⊗ ⋯ ⊗ V_(n,a,n)‖₂ → 0, where P_π moves tensor factor i to
  position π(i) and ‖·‖₂ is the Frobenius norm -/
def ChoiEntropyIffProductUnitaryApproximation : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ U : ∀ n : ℕ, Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ,
    (∀ n, U n ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) →
      (Tendsto (fun n : ℕ => (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
          vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector (U n)) (I.disjSum J))) /
            2 ^ n / n) atTop (𝓝 0) ↔
        ∃ (π : ∀ n, Equiv.Perm (Fin n)) (M : ℕ → ℕ) (c : ∀ n, Fin (M n) → ℂ)
          (V : ∀ n, Fin (M n) → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ n a i, V n a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          Tendsto (fun n => Real.logb 2 (M n) / n) atTop (𝓝 0) ∧
          Tendsto (fun n => Real.logb 2 (1 + ∑ a, ‖c n a‖) / n) atTop (𝓝 0) ∧
          Tendsto (fun n => frobeniusNorm (U n - permutationOperator (π n) *
            ∑ a, c n a • productOperator (V n a)) / Real.sqrt (q ^ n)) atTop (𝓝 0))

/-- R0170 Unitaries of entanglement entropy O(r) whose approximations by combinations of relabelled
  products of one-qubit unitaries need coefficient sum 2^(Ω(r log r)): for every natural number r ≥
  2 there is a unitary U on n = r^10 (r² + 1) qubits such that for every set A of qubits the reduced
  state of the Choi state of U on the inputs and outputs in A has von Neumann entropy in bits at
  most 6r + 20 log₂ r + 12, while every combination Σ_j c_j P_(π_j) (V_(j,1) ⊗ ⋯ ⊗ V_(j,n)) of
  permutations π_j of the qubits, P_π moving tensor factor i to position π(i), and one-qubit
  unitaries V_(j,i) with 2^(−n/2) ‖U − Σ_j c_j P_(π_j) (V_(j,1) ⊗ ⋯ ⊗ V_(j,n))‖₂ ≤ 1/3, ‖·‖₂ the
  Frobenius norm, has Σ_j |c_j| ≥ (r!)^(1/16) / (2^(r+1) r^5) -/
def LogarithmicCoefficientCost : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) ∧
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤ ∑ j, ‖c j‖

end Statements

end B0077
