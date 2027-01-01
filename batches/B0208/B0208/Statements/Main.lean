module

public import B0150.Statements.Main

@[expose] public section

namespace B0208

open B0077
open scoped Matrix ComplexOrder

namespace Statements

/-- R0566 Leading term ½ log₂(r!) for the infimum of log₂ Σ_j |c_j| at each fixed ε ∈ (0, 1),
  sharpening the exponent 1/16 in R0170: there are unitaries U_r on n_r = r^10 (r² + 1) qubits
  (r ∈ ℕ) with the following properties for every r ≥ 2. For every set A of qubits the Choi state of
  U_r reduced to the inputs and outputs in A has von Neumann entropy in bits at most
  6r + 20 log₂ r + 12. Some combination Σ_j c_j V_(j,1) ⊗ ⋯ ⊗ V_(j,n_r) of r^10 r! products of
  one-qubit unitaries V_(j,i) with |c_j| = 1/(r^5 √(r!)) has error δ = 2^(−n_r/2) ‖U_r − Σ_j c_j
  V_(j,1) ⊗ ⋯ ⊗ V_(j,n_r)‖₂ ≤ (r + 1)/r^5. Every combination Σ_j c_j P_(π_j) (G_(j,1) ⊗ ⋯ ⊗
  G_(j,n_r)) of finitely many permutations π_j of the qubits and contraction operators G_(j,i) on
  ℂ², with error δ defined in the same way, has Σ_j |c_j| ≥ (1 − (r + 1)²/(2 r^10) − δ)
  √(r!)/(r^5 (9/8)^(r/4)). Moreover, for every ε ∈ (0, 1) there is a real C such that for all r ≥ 2
  every such combination with δ ≤ ε has log₂ Σ_j |c_j| ≥ ½ log₂ r! − C r and some finite sum Σ_j c_j
  V_(j,1) ⊗ ⋯ ⊗ V_(j,n_r) with c_j ∈ ℂ and one-qubit unitaries V_(j,i) has δ ≤ ε and log₂ Σ_j |c_j|
  ≤ ½ log₂ r! + C r. Here P_π and ‖·‖₂ are as in R0170 -/
def SquareRootFactorialEveryTolerance : Prop :=
  ∃ U : ∀ r : ℕ, Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
    (∀ r, U r ∈ Matrix.unitaryGroup _ ℂ) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
      vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector (U r)) (A.disjSum A)) ≤
        6 * r + 20 * Real.logb 2 r + 12) ∧
    (∀ r : ℕ, 2 ≤ r →
      ∃ (c : Fin (r ^ 10 * r.factorial) → ℂ)
          (V : Fin (r ^ 10 * r.factorial) → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        (∀ j, ‖c j‖ = 1 / ((r : ℝ) ^ 5 * Real.sqrt r.factorial)) ∧
        frobeniusNorm (U r - ∑ j, c j • productOperator (V j)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ ((r : ℝ) + 1) / (r : ℝ) ^ 5) ∧
    (∀ r : ℕ, 2 ≤ r →
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (G : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef) →
          (1 - ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) -
              frobeniusNorm (U r - ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
                Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1)))) * Real.sqrt r.factorial /
            ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) ≤ ∑ j, ‖c j‖) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ r : ℕ, 2 ≤ r →
      (∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
          (G : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
          (∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef) →
          frobeniusNorm (U r - ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
              Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ ε →
            Real.logb 2 r.factorial / 2 - C * r ≤ Real.logb 2 (∑ j, ‖c j‖)) ∧
      ∃ (m : ℕ) (c : Fin m → ℂ) (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U r - ∑ j, c j • productOperator (V j)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ ε ∧
        Real.logb 2 (∑ j, ‖c j‖) ≤ Real.logb 2 r.factorial / 2 + C * r

/-- R0567 Sharp inverse-square tolerance dependence in R0365 along a sequence tending to zero: there
  is a real κ ∈ (0, 1] such that for all r, k ∈ ℕ with r ≥ 2 and 2^k ≤ r, with p = 2^(−k), n = k +
  r^10 (r² + 1) and ε = √p/3, some unitary V on n qubits has the following properties, with e, P_π
  and ‖·‖₂ for V as in R0365: for every set A of qubits the Choi state of V reduced to the inputs
  and outputs in A has von Neumann entropy in bits at most 25pr; κ p r ≤ e ≤ 25 p r, and e >
  2^(−40) p r if r ≥ 2^29; every combination Σ_j c_j P_(π_j) (G_(j,1) ⊗ ⋯ ⊗ G_(j,n)) of m
  permutations π_j of the qubits and contraction operators G_(j,i) on ℂ² with 2^(−n/2) ‖V − Σ_j c_j
  P_(π_j) (G_(j,1) ⊗ ⋯ ⊗ G_(j,n))‖₂ ≤ ε has Σ_j |c_j| ≥ (2/3 − 9/2048) √(r!)/(r^5 (9/8)^(r/4)) and
  log₂(1 + m + Σ_j |c_j|) ≥ r log₂ r/384; some combination P_π Σ_a c_a W_(a,1) ⊗ ⋯ ⊗ W_(a,n) of one
  permutation π of the qubits and M products of one-qubit unitaries W_(a,i) with coefficients c_a of
  equal modulus has 2^(−n/2) ‖V − P_π Σ_a c_a W_(a,1) ⊗ ⋯ ⊗ W_(a,n)‖₂ ≤ ε and log₂(1 + M +
  Σ_a |c_a|) ≤ 8.1·10^11 r log₂ r; and 99 κ r log₂ r ≤ e log₂(2 + n/e)/ε² ≤ 225 r (12 log₂ r + 1) -/
def ControlledPrecisionCost : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ r k : ℕ, 2 ≤ r → 2 ^ k ≤ r →
    ∃ V : Matrix (Fin (k + r ^ 10 * (r ^ 2 + 1)) → Fin 2)
        (Fin (k + r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (k + r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector V) (A.disjSum A)) ≤
          25 * r / 2 ^ k) ∧
      κ * r / 2 ^ k ≤ B0150.averageLeastChoiEntropy V ∧
      B0150.averageLeastChoiEntropy V ≤ 25 * r / 2 ^ k ∧
      (2 ^ 29 ≤ r → (2 : ℝ) ^ (-40 : ℤ) * r / 2 ^ k < B0150.averageLeastChoiEntropy V) ∧
      (∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (k + r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
          (G : Fin m → Fin (k + r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
          (∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef) →
          frobeniusNorm (V - ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
              Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) ≤ Real.sqrt (1 / 2 ^ k) / 3 →
            (2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
                ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) ≤
                ∑ j, ‖c j‖ ∧
            r * Real.logb 2 r / 384 ≤ Real.logb 2 (1 + m + ∑ j, ‖c j‖)) ∧
      (∃ (π : Equiv.Perm (Fin (k + r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
          (W : Fin M → Fin (k + r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧ (∀ a i, W a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (V - permutationOperator π * ∑ a, c a • productOperator (W a)) /
            Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) ≤ Real.sqrt (1 / 2 ^ k) / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 810000000000 * r * Real.logb 2 r) ∧
      99 * κ * r * Real.logb 2 r ≤
        B0150.averageLeastChoiEntropy V *
          Real.logb 2 (2 + (k + r ^ 10 * (r ^ 2 + 1) : ℕ) / B0150.averageLeastChoiEntropy V) /
            (Real.sqrt (1 / 2 ^ k) / 3) ^ 2 ∧
      B0150.averageLeastChoiEntropy V *
          Real.logb 2 (2 + (k + r ^ 10 * (r ^ 2 + 1) : ℕ) / B0150.averageLeastChoiEntropy V) /
            (Real.sqrt (1 / 2 ^ k) / 3) ^ 2 ≤ 225 * r * (12 * Real.logb 2 r + 1)

/-- R0568 The factor 1/ε² in the cost bound of R0365 cannot be dropped: there is no real C such that
  for every n ∈ ℕ, every unitary U on n qubits and every ε ∈ (0, 1) some combination Σ_a c_a P_(π_a)
  (G_(a,1) ⊗ ⋯ ⊗ G_(a,n)) of M ∈ ℕ permutations π_a of the qubits and contraction operators G_(a,i)
  on ℂ² has 2^(−n/2) ‖U − Σ_a c_a P_(π_a) (G_(a,1) ⊗ ⋯ ⊗ G_(a,n))‖₂ ≤ ε and log₂(1 + M +
  Σ_a |c_a|) ≤ C (1 + e log₂(2 + n/e) + log₂(1/ε)), where e log₂(2 + n/e) is 0 for e = 0 and e, P_π
  and ‖·‖₂ are as in R0365 -/
def NoAdditiveLogPrecisionBound : Prop :=
  ¬ ∃ C : ℝ, ∀ (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (M : ℕ) (π : Fin M → Equiv.Perm (Fin n)) (c : Fin M → ℂ)
        (G : Fin M → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a i, (1 - (G a i)ᴴ * G a i).PosSemidef) ∧
        frobeniusNorm (U - ∑ a, c a • (permutationOperator (π a) * productOperator (G a))) /
            Real.sqrt (2 ^ n) ≤ ε ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
          C * (1 + B0150.averageLeastChoiEntropy U *
            Real.logb 2 (2 + n / B0150.averageLeastChoiEntropy U) + Real.logb 2 (1 / ε))

end Statements

end B0208
