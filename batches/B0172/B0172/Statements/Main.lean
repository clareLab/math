module

public import B0070.Statements.Main

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

export B0070 (ornsteinUhlenbeck)

def IsPartition {n k : ℕ} (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧ ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), ∃! i, x ∈ A i

noncomputable def moment {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ x in A, x ∂stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def kernelValue {n k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ i, ∑ j, B i j * ⟪moment (A i), moment (A j)⟫

def scoreCell {n k : ℕ} (w : Fin k → EuclideanSpace ℝ (Fin n)) (J : Finset (Fin k)) (m : Fin k) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j ∈ J, ⟪w j, x⟫ ≤ ⟪w m, x⟫}

noncomputable def propellerPoint {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.cos (2 * Real.pi * j / 3) • u + Real.sin (2 * Real.pi * j / 3) • v

noncomputable def propeller {n k : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k)
    (m : Fin k) : Set (EuclideanSpace ℝ (Fin n)) :=
  if ∃ j, σ j = m then
    scoreCell (fun l ↦ ∑ j : Fin 3, if σ j = l then propellerPoint u v j else 0)
      (Finset.univ.map σ) m
  else ∅

noncomputable def noiseStabilitySlope {n k : ℕ} (ρ : ℝ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if ρ = 0 then ∑ i, ‖moment (A i)‖ ^ 2 else
    ρ⁻¹ * ∑ i, (∫ x, (A i).indicator 1 x * ornsteinUhlenbeck ρ ((A i).indicator 1) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) ^ 2)

noncomputable def propellerDistance {n k : ℕ} (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ⨅ (p : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) //
      ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}) (σ : Fin 3 ↪ Fin k),
    ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i \ propeller p.1.1 p.1.2 σ i)

noncomputable def massOutsideThreeLargest {n k : ℕ}
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ⨅ J : {J : Finset (Fin k) // J.card = 3},
    ∑ i ∈ J.1ᶜ, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i)

namespace Statements

/-- R0432 Three-label Gaussian kernel clustering in closed form: for every n ≥ 2 and every real
  symmetric positive semidefinite 3 × 3 matrix B = (b_ij) with s − 2s_m > 0 and
  1/(s − 2s_m) ≤ Σ_{l ≠ m} 1/(s − 2s_l) for m = 1, 2, 3, the maximum of Σ_{i,j} b_ij⟨z_i, z_j⟩,
  z_i = ∫_{A_i} x dγ, over measurable partitions (A_1, A_2, A_3) of ℝⁿ up to null sets of the
  standard Gaussian measure γ (empty cells allowed) is attained and equals
  (D/(16π))·Σ_m 1/(s − 2s_m), where s_1 = b_11 + b_22 − 2b_12, s_2 = b_22 + b_33 − 2b_23,
  s_3 = b_33 + b_11 − 2b_31, s = s_1 + s_2 + s_3 and
  D = 2(s_1s_2 + s_2s_3 + s_3s_1) − s_1² − s_2² − s_3². The conditions on the s_m hold whenever
  12/7 ≤ s_m ≤ 16/7 for all m -/
def ThreeLabelFormula : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin 3) (Fin 3) ℝ), 2 ≤ n → B.PosSemidef →
    let s₁ := B 0 0 + B 1 1 - 2 * B 0 1
    let s₂ := B 1 1 + B 2 2 - 2 * B 1 2
    let s₃ := B 2 2 + B 0 0 - 2 * B 2 0
    let S := s₁ + s₂ + s₃
    let H := 0 < S - 2 * s₁ ∧ 0 < S - 2 * s₂ ∧ 0 < S - 2 * s₃ ∧
      1 / (S - 2 * s₁) ≤ 1 / (S - 2 * s₂) + 1 / (S - 2 * s₃) ∧
      1 / (S - 2 * s₂) ≤ 1 / (S - 2 * s₃) + 1 / (S - 2 * s₁) ∧
      1 / (S - 2 * s₃) ≤ 1 / (S - 2 * s₁) + 1 / (S - 2 * s₂)
    (12 / 7 ≤ s₁ ∧ s₁ ≤ 16 / 7 ∧ 12 / 7 ≤ s₂ ∧ s₂ ≤ 16 / 7 ∧
      12 / 7 ≤ s₃ ∧ s₃ ≤ 16 / 7 → H) ∧
    (H →
      let C := (2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) - s₁ ^ 2 - s₂ ^ 2 - s₃ ^ 2) / (16 * Real.pi) *
        (1 / (S - 2 * s₁) + 1 / (S - 2 * s₂) + 1 / (S - 2 * s₃))
      (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A ≤ C) ∧
      ∃ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧ kernelValue B A = C)

/-- R0433 Gaussian kernel clustering near the identity reduces to three labels: there is
  ε₀ ∈ (0, 1/14] such that for all k, n ≥ 1 and every real symmetric positive semidefinite k × k
  matrix B = (b_ij), F_B(A) = Σ_{i,j} b_ij⟨z_i, z_j⟩ attains its maximum over measurable partitions
  A = (A_1, …, A_k) of ℝⁿ up to γ-null sets (empty cells allowed), with z_i and γ as in R0432, and
  |F_B(A) − Σ_i ‖z_i‖²| ≤ 2ε/t + (1 + ε)t for every such A, ε ≥ 0 with |b_ij − δ_ij| ≤ ε and
  0 < t < 1. For k ≥ 3, n ≥ 2 and |b_ij − δ_ij| ≤ ε₀ the maximum equals the largest value of the
  R0432 formula on 3 × 3 principal submatrices of B, and each maximiser admits a set J of three
  labels such that the points w_m = Σ_l b_ml z_l (m ∈ J) are affinely independent, A_m is γ-null
  for m ∉ J and, up to γ-null sets, A_m = {x : ⟨w_m, x⟩ = max_{l ∈ J} ⟨w_l, x⟩} for m ∈ J -/
def ThreeLabelReduction : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 14 ∧
    (∀ (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ), 0 < k → 0 < n → B.PosSemidef →
      (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
        ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
          kernelValue B A' ≤ kernelValue B A) ∧
      ∀ (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (ε t : ℝ), IsPartition A → 0 ≤ ε →
        (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) → 0 < t → t < 1 →
        |kernelValue B A - ∑ i, ‖moment (A i)‖ ^ 2| ≤ 2 * ε / t + (1 + ε) * t) ∧
    ∀ (k n : ℕ) (B : Matrix (Fin k) (Fin k) ℝ), 3 ≤ k → 2 ≤ n →
    B.PosSemidef → (∀ i j, |B i j - if i = j then 1 else 0| ≤ ε₀) →
    let s : Fin k → Fin k → ℝ := fun a b ↦ B a a + B b b - 2 * B a b
    let tri : Fin k → Fin k → Fin k → ℝ := fun i j l ↦
      let s₁ := s i j; let s₂ := s j l; let s₃ := s l i; let S := s₁ + s₂ + s₃
      (2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) - s₁ ^ 2 - s₂ ^ 2 - s₃ ^ 2) / (16 * Real.pi) *
        (1 / (S - 2 * s₁) + 1 / (S - 2 * s₂) + 1 / (S - 2 * s₃))
    let Cmax : ℝ := ⨆ p : {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧
      t.2.2 ≠ t.1}, tri p.1.1 p.1.2.1 p.1.2.2
    (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A ≤ Cmax) ∧
    (∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧ kernelValue B A = Cmax) ∧
    ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A = Cmax →
      let w : Fin k → EuclideanSpace ℝ (Fin n) := fun m ↦ ∑ l, B m l • moment (A l)
      ∃ J : Finset (Fin k), J.card = 3 ∧ AffineIndependent ℝ (fun j : J ↦ w j) ∧
        (∀ m ∈ J, A m =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] scoreCell w J m) ∧
        ∀ m ∉ J, (stdGaussian (EuclideanSpace ℝ (Fin n))) (A m) = 0

/-- R0434 Stability of Gaussian propeller partitions at small correlations of either sign: there
  are c, ρ₀ > 0 such that for all d ≥ 2, k ≥ 3 and every measurable partition A = (A_1, …, A_k)
  of ℝ^d modulo null sets of the standard Gaussian measure γ (empty cells allowed),
  c·(D(A)² + α(A)^{3/2}) ≤ J_ρ(P) − J_ρ(A) for |ρ| ≤ ρ₀ and every propeller partition P with k
  labels, where J_ρ(A) = (S_ρ(A) − Σ_i γ(A_i)²)/ρ for ρ ≠ 0 with S_ρ the Gaussian noise stability,
  J_0(A) = Σ_i ‖z_i(A)‖² with z_i(A) = ∫_{A_i} x dγ, D(A) is the infimum of Σ_i γ(A_i ∖ P′_i)
  over all labelled propeller partitions P′ and α(A) is the γ-measure outside the three largest
  cells of A. Also |J_ρ(A) − J_0(A)| ≤ |ρ| for |ρ| ≤ 1, and for any three labels outside which
  all cells are γ-null there is a propeller partition P on those labels with
  Σ_i ‖z_i(A) − z_i(P)‖² ≤ 2²⁵·(9/(8π) − J_0(A)) -/
def PropellerStability : Prop :=
  ∃ c ρ₀ : ℝ, 0 < c ∧ 0 < ρ₀ ∧ ∀ (d k : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin d))),
    2 ≤ d → 3 ≤ k → IsPartition A →
    (∀ (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (σ : Fin 3 ↪ Fin k), |ρ| ≤ ρ₀ →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      c * (propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2)) ≤
        noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A) ∧
    (∀ ρ : ℝ, |ρ| ≤ 1 → |noiseStabilitySlope ρ A - ∑ i, ‖moment (A i)‖ ^ 2| ≤ |ρ|) ∧
    ∀ σ : Fin 3 ↪ Fin k, (∀ m, (∀ j, σ j ≠ m) → stdGaussian (EuclideanSpace ℝ (Fin d)) (A m) = 0) →
      ∃ u v : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
        ∑ i, ‖moment (A i) - moment (propeller u v σ i)‖ ^ 2 ≤
          2 ^ 25 * (9 / (8 * Real.pi) - ∑ i, ‖moment (A i)‖ ^ 2)

end Statements

end B0172
