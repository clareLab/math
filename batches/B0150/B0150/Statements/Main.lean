module

public import B0077.Statements.Main

@[expose] public section

namespace B0150

open B0077

noncomputable def averageLeastChoiEntropy {n q : ℕ}
    (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) : ℝ :=
  (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n

noncomputable def controlledHadamardState (n : ℕ) : (Fin (n + 1) → Fin 2) → ℂ :=
  fun x => ((if x = 0 then 1 else 0) +
    (if x 0 = 1 then ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ else 0)) / ((Real.sqrt 2 : ℝ) : ℂ)

noncomputable def hadamardVector (k : Fin 2) : Fin 2 → ℂ :=
  fun l => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if k = 1 ∧ l = 1 then -1 else 1)

noncomputable def controlledHadamardBasis (n : ℕ) (x : Fin (n + 1) → Fin 2)
    (i : Fin (n + 1)) : Fin 2 → ℂ :=
  if i = 0 ∨ x 0 = 0 then Pi.single (x i) 1 else hadamardVector (x i)

namespace Statements

/-- R0365 Entropy bound on the logarithmic cost of approximation by sums of products of one-site
  unitaries with a common permutation, sharp in order at tolerance 1/3 on the family in R0170: for
  q, n ∈ ℕ with q ≥ 2 and every unitary U on (ℂ^q)^⊗n, let e be the average over I ⊆ {1, …, n}
  of the minimum over J ⊆ {1, …, n} of the von Neumann entropy in bits of the Choi state of U
  reduced to inputs in I and outputs in J. There is a permutation π of {1, …, n} such that for
  every ε ∈ (0, 1) there are M ∈ ℕ, complex c_1, …, c_M of equal modulus and unitaries V_(a,i)
  on ℂ^q with error δ = q^(−n/2) ‖U − P_π Σ_a c_a V_(a,1) ⊗ ⋯ ⊗ V_(a,n)‖₂ ≤ ε and cost
  log₂(1 + M + Σ_a |c_a|) ≤ 1.38·10⁸ q log₂ q (1 + e log₂(2 + n/e)/ε² + log₂(1/ε)), where
  e log₂(2 + n/e) is 0 for e = 0 and P_π and ‖·‖₂ are as in R0169. For any permutation π, M ≥ 1,
  complex coefficients and arbitrary q × q complex matrices V_(a,i), e ≤ 1 + log₂ M + 2nδ² log₂ q.
  For every r ∈ ℕ with r ≥ 2 some unitary on n = r^10 (r² + 1) qubits satisfies both bounds of
  R0170, and every unitary on these qubits satisfying the entropy bound of R0170 admits an
  expansion with q = 2, a common permutation π, unitary V_(a,i), coefficients of equal modulus,
  error at most 1/3 and cost at most 1.12·10¹² r log₂ r. For q = 2 no real K guarantees for all
  n and U an expansion with a common permutation π, unitary V_(a,i), error at most 1/3 and cost
  at most K(1 + e), even with arbitrary complex coefficients -/
def CoefficientCost : Prop :=
  (∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ π : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (c : Fin M → ℂ)
          (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ a b, ‖c a‖ = ‖c b‖) ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
            138000000 * q * Real.logb 2 q * (1 + averageLeastChoiEntropy U *
              Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 + Real.logb 2 (1 / ε))) ∧
  (∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∀ (π : Equiv.Perm (Fin n)) (M : ℕ), 0 < M →
        ∀ (c : Fin M → ℂ) (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          averageLeastChoiEntropy U ≤ 1 + Real.logb 2 M +
            (frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q)) ∧
  (∀ r : ℕ, 2 ≤ r →
    (∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) ∧
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤ ∑ j, ‖c j‖) ∧
    ∀ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ →
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) →
      ∃ (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r) ∧
  ¬ ∃ K : ℝ,
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
    ∃ (π : Equiv.Perm (Fin n)) (M : ℕ) (c : Fin M → ℂ)
      (V : Fin M → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
          Real.sqrt (2 ^ n) ≤ 1 / 3 ∧
      Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ K * (1 + averageLeastChoiEntropy U)

/-- R0366 A state of entanglement entropy at most one bit whose coefficient entropy is 1 in an
  orthonormal product basis and at least n/2 in every product of one orthonormal basis per qubit:
  for every n ∈ ℕ the vector ψ = (e_0 ⊗ e_0^⊗n + e_1 ⊗ h^⊗n)/√2 on n + 1 qubits,
  h = (e_0 + e_1)/√2, is a unit vector whose reduced state on every set of qubits has von Neumann
  entropy at most 1 bit and whose squared coordinate moduli have Shannon entropy 1 bit in the
  orthonormal basis of product vectors obtained by measuring the first qubit in the computational
  basis and the others in the computational or Hadamard basis according as the first outcome is
  0 or 1, and at least n/2 bits in every tensor product of local orthonormal bases. In the former
  basis the two outcomes with all but the first bit zero each have probability 1/2, all others 0 -/
def FixedLocalBasesEntropy : Prop :=
  ∀ n : ℕ,
    star (controlledHadamardState n) ⬝ᵥ controlledHadamardState n = 1 ∧
    (∀ A : Finset (Fin (n + 1)),
      vonNeumannEntropy (reducedState (D := fun _ => 2) (controlledHadamardState n) A) ≤ 1) ∧
    (let u := controlledHadamardBasis n;
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
        productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) ∧
      (∀ x, ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ controlledHadamardState n‖ ^ 2 =
        if ∀ j : Fin n, x j.succ = 0 then 2⁻¹ else 0) ∧
      shannonEntropy (fun x => ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
        controlledHadamardState n‖ ^ 2) = 1) ∧
    ∀ b : Fin (n + 1) → Fin 2 → Fin 2 → ℂ,
      (∀ i k l, star (b i k) ⬝ᵥ b i l = if k = l then 1 else 0) →
        (n : ℝ) / 2 ≤ shannonEntropy (fun x : Fin (n + 1) → Fin 2 =>
          ‖star (productVector (D := fun _ => 2) (fun i => b i (x i))) ⬝ᵥ
            controlledHadamardState n‖ ^ 2)

end Statements

end B0150
