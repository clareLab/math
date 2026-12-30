module

public import B0194.Rank.ModelSupport

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D) {m n : ℕ} (T : Finset G) (A : G → Mat k m n)
  {r : ℕ} (hr : ∀ N (σ : G → Mat k N N), 0 < N → (∀ g, IsUnit (σ g)) →
    N * r ≤ rowRank (twistedDivisionSum φ T A σ))
  {ω : Ultrafilter I} {d : I → ℕ} {σ : ∀ i, G → Mat k (d i) (d i)}

include hr in
theorem modelRank_lower [∀ i, Nonempty (Fin (d i))] (hs : IsMatrixModel ω d σ) :
    (r : ℝ) ≤ (RankUltraproduct.rank ω D (fun i => Fin (d i))).rank
      ((groupMatrix A T).map (modelHom φ ω σ hs)) := by
  obtain ⟨ρ, ht, hu, he⟩ := hs.invertible_approximation
  rw [← modelHom_eq_of_rank_sub φ hs ht he]
  apply ge_of_tendsto' (tendsto_modelHom φ ω ρ ht (groupMatrix A T))
  intro i
  rw [twistedModel_groupMatrix, le_div_iff₀ (by exact_mod_cast hs.1 i : 0 < (d i : ℝ)),
    mul_comm]
  exact_mod_cast hr (d i) (ρ i) (hs.1 i) (hu i)

include hr in
theorem tendsto_model_of_factorization (hs : IsMatrixModel ω d σ)
    (hl : r ≤ rowRank (divisionSum φ T A))
    (X : Mat (MonoidAlgebra k G) m r) (Y : Mat (MonoidAlgebra k G) r n)
    (he : groupMatrix A T = X * Y) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) (groupMatrix A T)) : ℝ) / d i)
      ω (𝓝 (rowRank ((groupMatrix A T).map φ) : ℝ)) := by
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  let s := RankUltraproduct.rank ω D (fun i => Fin (d i))
  have hl' := modelRank_lower φ T A hr hs
  have he' : rowRank ((groupMatrix A T).map φ) = r := by
    refine le_antisymm ?_ (by rwa [groupMatrix_map])
    rw [he, Matrix.map_mul]
    exact rowRank_factorization_bound _ _
  have hx : s.rank ((groupMatrix A T).map (modelHom φ ω σ hs)) = r := by
    refine le_antisymm ?_ hl'
    rw [he, Matrix.map_mul]
    exact rank_factorization_bound _ _ _
  rw [he', ← hx]
  exact tendsto_modelHom φ ω σ hs _

end B0194
