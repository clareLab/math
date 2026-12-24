module

public import B0088.Entropy.Mixing

@[expose] public section

namespace B0088

open Matrix Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem IsDensityMatrix.hadamard {ρ K : Matrix ι ι ℝ} (hρ : IsDensityMatrix ρ)
    (hK : K.PosSemidef) (hd : ∀ a, K a a = 1) : IsDensityMatrix (ρ ⊙ K) := by
  refine ⟨hρ.1.hadamard hK, ?_⟩
  rw [← hρ.2]
  simp [Matrix.trace, hd]

theorem vonNeumannEntropy_le_hadamard_of_spectral {ρ K σ R V : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.unitaryGroup ι ℝ) (hV : V ∈ Matrix.unitaryGroup ι ℝ) {r s : ι → ℝ}
    (hr : ∀ j, 0 ≤ r j)
    (hρ : ∀ a b, ρ a b = ∑ j, r j * (R a j * R b j)) (hK : K.PosSemidef)
    (hd : ∀ a, K a a = 1) (hσ : ∀ a b, σ a b = ρ a b * K a b)
    (hs : ∀ k, s k = ∑ a, ∑ b, V a k * σ a b * V b k) :
    ∑ j, negMulLog (r j) ≤ ∑ k, negMulLog (s k) := by
  obtain ⟨D, hD⟩ : ∃ D : ι → ι → ℝ,
      D = fun k j => ∑ a, ∑ b, (V a k * R a j) * K a b * (V b k * R b j) := ⟨_, rfl⟩
  have hD0 : ∀ k j, 0 ≤ D k j := fun k j => by
    rw [hD]
    exact quadratic_nonneg_of_posSemidef hK (fun a => V a k * R a j)
  have hsD : ∀ k, s k = ∑ j, D k j * r j := by
    intro k
    rw [hs k, hD]
    calc ∑ a, ∑ b, V a k * σ a b * V b k
        = ∑ a, ∑ b, ∑ j, r j * ((V a k * R a j) * K a b * (V b k * R b j)) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [hσ, hρ, sum_mul, mul_sum, sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ a, ∑ b, r j * ((V a k * R a j) * K a b * (V b k * R b j)) := sum_comm_cycle
      _ = _ := by
          refine sum_congr rfl fun j _ => ?_
          rw [mul_comm, mul_sum]
          exact sum_congr rfl fun a _ => by rw [mul_sum]
  have hrowD : ∀ j, ∑ k, D k j = 1 := by
    intro j
    rw [hD]
    calc ∑ k, ∑ a, ∑ b, (V a k * R a j) * K a b * (V b k * R b j)
        = ∑ a, ∑ b, ∑ k, (R a j * K a b * R b j) * (V a k * V b k) := by
          rw [← sum_comm_cycle]
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
            sum_congr rfl fun k _ => by ring
      _ = ∑ a, ∑ b, (R a j * K a b * R b j) * ∑ k, V a k * V b k := by simp only [mul_sum]
      _ = ∑ a, R a j * K a a * R a j := sum_sum_mul_row hV (fun a b => R a j * K a b * R b j)
      _ = 1 := by
          simp only [hd, mul_one]
          rw [sum_mul_col_of_mem_unitaryGroup hR j j]; simp
  have hcolD : ∀ k, ∑ j, D k j = 1 := by
    intro k
    rw [hD]
    calc ∑ j, ∑ a, ∑ b, (V a k * R a j) * K a b * (V b k * R b j)
        = ∑ a, ∑ b, ∑ j, (V a k * K a b * V b k) * (R a j * R b j) := by
          rw [← sum_comm_cycle]
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
            sum_congr rfl fun j _ => by ring
      _ = ∑ a, ∑ b, (V a k * K a b * V b k) * ∑ j, R a j * R b j := by simp only [mul_sum]
      _ = ∑ a, V a k * K a a * V a k := sum_sum_mul_row hR (fun a b => V a k * K a b * V b k)
      _ = 1 := by
          simp only [hd, mul_one]
          rw [sum_mul_col_of_mem_unitaryGroup hV k k]; simp
  have hJ : ∀ k, ∑ j, D k j * negMulLog (r j) ≤ negMulLog (s k) := by
    intro k
    have h := concaveOn_negMulLog.le_map_sum (t := univ) (w := D k) (p := r)
      (fun j _ => hD0 k j) (hcolD k) (fun j _ => Set.mem_Ici.mpr (hr j))
    simp only [smul_eq_mul] at h
    rw [hsD k]
    exact h
  calc ∑ j, negMulLog (r j) = ∑ j, (∑ k, D k j) * negMulLog (r j) := by simp [hrowD]
    _ = ∑ k, ∑ j, D k j * negMulLog (r j) := by
        simp only [sum_mul]
        exact sum_comm
    _ ≤ ∑ k, negMulLog (s k) := sum_le_sum fun k _ => hJ k

theorem vonNeumannEntropy_le_hadamard {ρ K : Matrix ι ι ℝ} (hρ : IsDensityMatrix ρ)
    (hK : K.PosSemidef) (hd : ∀ a, K a a = 1) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (ρ ⊙ K) := by
  have hσ := hρ.hadamard hK hd
  rw [vonNeumannEntropy_eq hρ.1.1, vonNeumannEntropy_eq hσ.1.1]
  exact vonNeumannEntropy_le_hadamard_of_spectral (mem_unitaryGroup_eigenvectorUnitary hρ.1.1)
    (mem_unitaryGroup_eigenvectorUnitary hσ.1.1) hρ.eigenvalues_nonneg
    (entry_eq_sum_eigenvalues hρ.1.1) hK hd (fun a b => hadamard_apply _ _ _ _)
    (fun k => (quadratic_eigenvector hσ.1.1 k).symm)

end B0088
