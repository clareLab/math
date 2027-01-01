module

public import B0194.Rank.RankUltraproduct
public import B0194.Rank.DivisionRank

@[expose] public noncomputable section

namespace B0194

open Filter Topology Matrix

variable {E D k : Type*} [DivisionRing E] [DivisionRing D] [Field k] {m n : ℕ}

theorem rowRank_map_division (φ : E →+* D) (A : Mat E m n) :
    rowRank (A.map φ) = rowRank A := by
  let r := representationRank (Matrix.scalar (Fin 1) : D →+* Matrix (Fin 1) (Fin 1) D)
  have he := (r.comap φ).rank_eq_rowRank A
  rw [SylvesterRank.comap_rank, r.rank_eq_rowRank] at he
  exact_mod_cast he

theorem rowRank_map_field (φ : k →+* D) (A : Mat k m n) :
    rowRank (A.map φ) = A.rank := by
  rw [rowRank_map_division]
  exact (Matrix.rank_eq_finrank_span_row A).symm

namespace RankUltraproduct

variable {I : Type*} (ω : Ultrafilter I) (E : Type*) [DivisionRing E] (Q : I → Type*)
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)]

theorem tendsto_scalarRank (x : ∀ i, Matrix (Q i) (Q i) E) :
    Tendsto (fun i => (rowRank (x i) : ℝ) / Fintype.card (Q i)) ω
      (𝓝 ((rank ω E Q).scalarRank (mk ω E Q x))) := by
  let A := Matrix.of fun (_ _ : Fin 1) => x
  refine (tendsto_rank ω E Q A).congr' (Eventually.of_forall fun i => ?_)
  let e := Equiv.uniqueProd (Q i) (Fin 1)
  have he : representationMatrix (matrixEvaluation E Q i) A = (x i).submatrix e e := rfl
  rw [he, rowRank_submatrix_equiv]

theorem mk_eq_zero_iff (x : ∀ i, Matrix (Q i) (Q i) E) :
    mk ω E Q x = 0 ↔
      Tendsto (fun i => (rowRank (x i) : ℝ) / Fintype.card (Q i)) ω (𝓝 0) := by
  have ht := tendsto_scalarRank ω E Q x
  constructor
  · intro h
    rwa [h, SylvesterRank.scalarRank_zero] at ht
  intro h
  have hz := (faithful ω E Q (Matrix.of fun (_ _ : Fin 1) => mk ω E Q x)).mp
    (tendsto_nhds_unique ht h)
  exact congrArg (fun M => M 0 0) hz

theorem mk_eq_iff (x y : ∀ i, Matrix (Q i) (Q i) E) :
    mk ω E Q x = mk ω E Q y ↔
      Tendsto (fun i => (rowRank (x i - y i) : ℝ) / Fintype.card (Q i)) ω (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  rfl

end RankUltraproduct

end B0194
