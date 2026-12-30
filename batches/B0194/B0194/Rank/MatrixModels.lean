module

public import B0194.Rank.CyclicRankEquality

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {G E D I : Type*} [Group G] [Field E] [DivisionRing D]

theorem divisionRank_faithful (D : Type*) [DivisionRing D] (n : ℕ) (A : Mat D n n)
    (h : (divisionRank D).rank A = 0) : A = 0 :=
  Matrix.ext fun i j => ((divisionRank D).scalarRank_eq_zero_iff _).mp
    (((divisionRank D).rank_eq_zero_iff A).mp h i j)

theorem divisionRank_isUnit (D : Type*) [DivisionRing D] (n : ℕ) (A : Mat D n n)
    (h : (divisionRank D).rank A = n) : IsUnit A := by
  obtain ⟨B, hb⟩ := exists_innerInverse A
  exact (divisionRank D).isUnit_of_full_rank (divisionRank_faithful D n) A B hb h

theorem IsHughesFree.tendsto_twistedModel (φ : MonoidAlgebra E G →+* D)
    (hl : LocallyIndicable G) (hf : IsHughesFree E G D φ)
    (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ i, G → Mat E (d i) (d i))
    (hs : IsMatrixModel ω d σ) (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / d i) ω
      (𝓝 (rowRank (A.map φ) : ℝ)) := by
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  let Q := fun i => Fin (d i)
  let p := RankUltraproduct.rank ω D Q
  let ψ := modelHom φ ω σ hs
  obtain ⟨r, hr, hc⟩ := hf.exists_cyclic_model_limit φ ω d σ hs
  have he (a b) (B : Mat (MonoidAlgebra E G) a b) : r.rank B = (p.comap ψ).rank B :=
    tendsto_nhds_unique (hr a b B) (tendsto_modelHom φ ω σ hs B)
  have ht := tendsto_modelHom φ ω σ hs A
  have hh : p.rank (A.map ψ) = (divisionRank D).rank (A.map φ) := by
    refine rank_eq_of_common_cyclicInvariant p (divisionRank D) ψ φ
      (fun _ B => (RankUltraproduct.faithful ω D Q B).mp)
      (fun _ B => (RankUltraproduct.isUnit_iff ω D Q B).mpr)
      (divisionRank_faithful D) (divisionRank_isUnit D) ?_ A
    intro H hn hg
    obtain ⟨χ, hp⟩ := hl H hn hg
    refine ⟨χ, hp, ?_, hf.cyclicInvariant φ χ hg hp⟩
    intro C _ _ b T a c M i j e f
    rw [← he, ← he]
    exact hc H hg χ hp C b T a c M i j e f
  rw [SylvesterRank.rank_eq_rowRank] at hh
  rw [← hh]
  exact ht

theorem matrix_models : Statements.MatrixModels.{u} := by
  intro k G D _ _ _ φ hl hf
  have ht := fun (I : Type u) (ω : Ultrafilter I) (d : I → ℕ)
    (σ : ∀ i, G → Mat k (d i) (d i)) (hs : IsMatrixModel ω d σ)
    (_ : ∀ i g, IsUnit (σ i g)) => hf.tendsto_twistedModel φ hl ω d σ hs
  exact ⟨ht, augmentation_iff_of_invertible φ ht⟩

end B0194
