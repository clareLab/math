module

public import B0194.Rank.ModelExtremal

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v w z

variable {G : Type u} [Group G] {E : Type v} [DivisionRing E]
  {D : Type w} [DivisionRing D] {m n r : ℕ}

theorem FiniteQuotientFamily.limit_of_factorization {I : Type u}
    (P : FiniteQuotientFamily G I) {l : Filter I} (hp : P.Growing l)
    {T : Finset G} (ht : T.Nonempty) (A : G → Mat E m n)
    (X : Mat (MonoidAlgebra E G) m r) (Y : Mat (MonoidAlgebra E G) r n)
    (he : groupMatrix A T = X * Y) (hr : ∀ g ∈ T, r ≤ rowRank (A g)) :
    Tendsto (fun i => regularRank ((groupMatrix A T).map (mapDomain (P.π i)))) l (𝓝 (r : ℝ)) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have hw : P.Growing ω := fun H hn hg => (hp H hn hg).mono_left hω
  obtain ⟨s, hs⟩ := P.exists_rank_limit ω E
  obtain ⟨g, hg, hh⟩ := P.exists_coefficient_le hw T ht
  have he' : s.rank (groupMatrix A T) = r := by
    refine le_antisymm ?_ ((Nat.cast_le.mpr (hr g hg)).trans (hh E s hs m n A))
    rw [he]
    exact rank_factorization_bound _ _ _
  rw [← he']
  exact hs m n _

theorem IsHughesFree.rank_of_factorization {φ : MonoidAlgebra E G →+* D}
    (hf : IsHughesFree E G D φ) (hl : LocallyIndicable G)
    {T : Finset G} (ht : T.Nonempty) (A : G → Mat E m n)
    (X : Mat (MonoidAlgebra E G) m r) (Y : Mat (MonoidAlgebra E G) r n)
    (he : groupMatrix A T = X * Y) (hr : ∀ g ∈ T, r ≤ rowRank (A g)) :
    rowRank ((groupMatrix A T).map φ) = r := by
  obtain ⟨g, hg, hh⟩ := hl.exists_coefficient T ht
  apply le_antisymm
  · rw [he, Matrix.map_mul]
    exact rowRank_factorization_bound _ _
  · have h : (groupMatrix A T).map φ = divisionSum φ T A := by
      ext i j
      simp [groupMatrix, divisionSum]
    rw [h]
    exact (hr g hg).trans (hh E D φ hf m n A)

theorem IsHughesFree.model_limit_of_factorization {k : Type v} [Field k]
    {φ : MonoidAlgebra k G →+* D} (hf : IsHughesFree k G D φ) (hl : LocallyIndicable G)
    {T : Finset G} (ht : T.Nonempty) (A : G → Mat k m n)
    (X : Mat (MonoidAlgebra k G) m r) (Y : Mat (MonoidAlgebra k G) r n)
    (he : groupMatrix A T = X * Y) (hr : ∀ g ∈ T, r ≤ rowRank (A g))
    {I : Type z} {ω : Ultrafilter I} {d : I → ℕ} {σ : ∀ i, G → Mat k (d i) (d i)}
    (hs : IsMatrixModel ω d σ) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) (groupMatrix A T)) : ℝ) / d i)
      ω (𝓝 (r : ℝ)) := by
  obtain ⟨g, hg, hh⟩ := hl.exists_model_coefficient T ht
  obtain ⟨ha, hb⟩ := hh k D φ hf m n A
  have ht' := tendsto_model_of_factorization φ T A
    (r := r) (fun N τ hN hu => (Nat.mul_le_mul_left N (hr g hg)).trans
      (hb N τ hN (hu g))) hs ((hr g hg).trans ha) X Y he
  rwa [hf.rank_of_factorization hl ht A X Y he hr] at ht'

end B0194
