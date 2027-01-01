module

public import B0194.Rank.RankCongruence
public import B0194.Rank.InnerInverse

@[expose] public noncomputable section

namespace B0194

open Filter Topology Matrix

variable {I : Type*} (ω : Ultrafilter I) (E : Type*) [DivisionRing E]
  (Q : I → Type*) [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)]

def productRank : SylvesterRank (∀ i, Matrix (Q i) (Q i) E) :=
  (SylvesterRank.exists_limit ω fun i => representationRank (matrixEvaluation E Q i)).choose

abbrev RankUltraproduct := (productRank ω E Q).rankCongruence.Quotient

namespace RankUltraproduct

def mk : (∀ i, Matrix (Q i) (Q i) E) →+* RankUltraproduct ω E Q :=
  (productRank ω E Q).rankCongruence.mk'

def rank : SylvesterRank (RankUltraproduct ω E Q) := (productRank ω E Q).quotientRank

variable {m n : ℕ}

theorem tendsto_rank (A : Mat (∀ i, Matrix (Q i) (Q i) E) m n) :
    Tendsto (fun i =>
      (rowRank (representationMatrix (matrixEvaluation E Q i) A) : ℝ) / Fintype.card (Q i))
      ω (𝓝 ((rank ω E Q).rank (A.map (mk ω E Q)))) := by
  unfold rank mk
  rw [SylvesterRank.quotientRank_map]
  exact (SylvesterRank.exists_limit ω fun i =>
    representationRank (matrixEvaluation E Q i)).choose_spec m n A

theorem faithful (A : Mat (RankUltraproduct ω E Q) m n) :
    (rank ω E Q).rank A = 0 ↔ A = 0 :=
  (productRank ω E Q).quotientRank_faithful _

theorem innerInverse (A : Mat (RankUltraproduct ω E Q) m n) :
    ∃ B : Mat (RankUltraproduct ω E Q) n m, A * B * A = A :=
  exists_innerInverse_of_surjective _ (productRank ω E Q).rankCongruence.mk'_surjective
    exists_innerInverse_pi A

theorem isUnit_iff (A : Mat (RankUltraproduct ω E Q) n n) :
    IsUnit A ↔ (rank ω E Q).rank A = n := by
  let s := rank ω E Q
  constructor
  · rintro ⟨u, rfl⟩
    have hl := s.rank_mul_le_left u.val u.inv
    rw [u.val_inv, s.rank_one_eq] at hl
    exact le_antisymm (s.rank_le_width _) hl
  intro h
  obtain ⟨B, hb⟩ := innerInverse ω E Q A
  exact s.isUnit_of_full_rank (fun X => (faithful ω E Q X).mp) A B hb h

end RankUltraproduct

end B0194
