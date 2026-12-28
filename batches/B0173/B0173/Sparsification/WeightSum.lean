module

public import B0173.Sparsification.Slice

@[expose] public section

namespace B0173

open Finset Matrix

noncomputable section

variable {n : ℕ}

def restrictWeight (w : Matrix (Fin n) (Fin n) ℝ) (E : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i, j) ∈ E then w i j else 0

theorem bipartiteEnergy_sum {ι : Type} (s : Fin n → ℝ) (B : Finset ι)
    (W : ι → Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → Fin 2) → ℂ) :
    bipartiteEnergy s (∑ b ∈ B, W b) ψ = ∑ b ∈ B, bipartiteEnergy s (W b) ψ := by
  unfold bipartiteEnergy
  simp only [Matrix.sum_apply, Finset.sum_mul]
  exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm

theorem supportCount_sum_le_sum {ι : Type} (B : Finset ι) (W : ι → Matrix (Fin n) (Fin n) ℝ) :
    supportCount (∑ b ∈ B, W b) ≤ ∑ b ∈ B, supportCount (W b) := by
  classical
  unfold supportCount
  refine (card_le_card fun e he => ?_).trans card_biUnion_le
  obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
  rw [Matrix.sum_apply] at h2
  obtain ⟨b, hb, hb'⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨mem_univ _, h1, hb'⟩⟩

theorem sum_restrictWeight {ι : Type} (w : Matrix (Fin n) (Fin n) ℝ) (B : Finset ι)
    (E : ι → Finset (Fin n × Fin n)) (hdis : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (E b) (E b'))
    (F : Finset (Fin n × Fin n)) (hcov : B.biUnion E = F) :
    ∑ b ∈ B, restrictWeight w (E b) = restrictWeight w F := by
  funext i j
  rw [Matrix.sum_apply]
  unfold restrictWeight
  by_cases hF : (i, j) ∈ F
  · rw [ite_eq_left hF]
    rw [← hcov] at hF
    obtain ⟨b₀, hb₀, hp⟩ := mem_biUnion.1 hF
    rw [sum_eq_single b₀, ite_eq_left hp]
    · intro b hb hbb
      rw [ite_eq_right]
      exact fun h => disjoint_left.1 (hdis b hb b₀ hb₀ hbb) h hp
    · exact fun h => absurd hb₀ h
  · rw [ite_eq_right hF]
    refine sum_eq_zero fun b hb => ?_
    rw [ite_eq_right]
    intro h
    rw [← hcov] at hF
    exact hF (mem_biUnion.2 ⟨b, hb, h⟩)

theorem restrictWeight_univ (w : Matrix (Fin n) (Fin n) ℝ) :
    restrictWeight w (univ.filter fun e => w e.1 e.2 ≠ 0) = w := by
  funext i j
  unfold restrictWeight
  by_cases h : w i j = 0 <;> simp [h]

theorem bipartiteEnergy_nonneg (s : Fin n → ℝ) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (ψ : (Fin n → Fin 2) → ℂ) : 0 ≤ bipartiteEnergy s w ψ :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j) (biasedEnergy_nonneg _ _ _ _)

theorem sum_sparsifier {ι : Type} (s : Fin n → ℝ) (B : Finset ι)
    (W W' : ι → Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (ψ : (Fin n → Fin 2) → ℂ)
    (h : ∀ b ∈ B, (1 - ε) * bipartiteEnergy s (W b) ψ ≤ bipartiteEnergy s (W' b) ψ ∧
      bipartiteEnergy s (W' b) ψ ≤ (1 + ε) * bipartiteEnergy s (W b) ψ) :
    (1 - ε) * bipartiteEnergy s (∑ b ∈ B, W b) ψ ≤ bipartiteEnergy s (∑ b ∈ B, W' b) ψ ∧
      bipartiteEnergy s (∑ b ∈ B, W' b) ψ ≤ (1 + ε) * bipartiteEnergy s (∑ b ∈ B, W b) ψ := by
  rw [bipartiteEnergy_sum, bipartiteEnergy_sum, mul_sum, mul_sum]
  exact ⟨sum_le_sum fun b hb => (h b hb).1, sum_le_sum fun b hb => (h b hb).2⟩

end

end B0173
