module

public import B0194.Rank.RankUltraproduct

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology Matrix
open scoped Classical

variable {I : Type*} (ω : Ultrafilter I) (F : I → Type*) [∀ i, DivisionRing (F i)]
  (Q : I → Type*) [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

def coordinate (i : I) : (∀ j, Matrix (Q j) (Q j) (F j)) →+* Matrix (Q i) (Q i) (F i) :=
  Pi.evalRingHom _ i

theorem exists_innerInverse_dependent {m n : ℕ} (A : Mat (∀ i, Matrix (Q i) (Q i) (F i)) m n) :
    ∃ B : Mat (∀ i, Matrix (Q i) (Q i) (F i)) n m, A * B * A = A := by
  choose b hb using fun i => exists_innerInverse (representationMatrix (coordinate F Q i) A)
  let B : Mat (∀ i, Matrix (Q i) (Q i) (F i)) n m := fun a c i x y => b i (a, x) (c, y)
  refine ⟨B, ?_⟩
  have h (i : I) : representationMatrix (coordinate F Q i) (A * B * A) =
      representationMatrix (coordinate F Q i) A := by
    rw [representationMatrix_mul, representationMatrix_mul]
    exact hb i
  ext a c i x y
  exact congrArg (fun M => M (a, x) (c, y)) (h i)

variable [∀ i, Nonempty (Q i)]

def matrixProductRank : SylvesterRank (∀ i, Matrix (Q i) (Q i) (F i)) :=
  (SylvesterRank.exists_limit ω fun i => representationRank (coordinate F Q i)).choose

abbrev MatrixUltraproduct := (matrixProductRank ω F Q).rankCongruence.Quotient

namespace MatrixUltraproduct

def mk : (∀ i, Matrix (Q i) (Q i) (F i)) →+* MatrixUltraproduct ω F Q :=
  (matrixProductRank ω F Q).rankCongruence.mk'

def rank : SylvesterRank (MatrixUltraproduct ω F Q) := (matrixProductRank ω F Q).quotientRank

variable {m n : ℕ}

theorem tendsto_rank (A : Mat (∀ i, Matrix (Q i) (Q i) (F i)) m n) :
    Tendsto (fun i =>
      (rowRank (representationMatrix (coordinate F Q i) A) : ℝ) / Fintype.card (Q i))
      ω (𝓝 ((rank ω F Q).rank (A.map (mk ω F Q)))) := by
  unfold rank mk
  rw [SylvesterRank.quotientRank_map]
  exact (SylvesterRank.exists_limit ω fun i =>
    representationRank (coordinate F Q i)).choose_spec m n A

theorem faithful (A : Mat (MatrixUltraproduct ω F Q) m n) :
    (rank ω F Q).rank A = 0 ↔ A = 0 :=
  (matrixProductRank ω F Q).quotientRank_faithful _

theorem innerInverse (A : Mat (MatrixUltraproduct ω F Q) m n) :
    ∃ B : Mat (MatrixUltraproduct ω F Q) n m, A * B * A = A :=
  exists_innerInverse_of_surjective _ (matrixProductRank ω F Q).rankCongruence.mk'_surjective
    (exists_innerInverse_dependent F Q) A

theorem isUnit_iff (A : Mat (MatrixUltraproduct ω F Q) n n) :
    IsUnit A ↔ (rank ω F Q).rank A = n := by
  let s := rank ω F Q
  constructor
  · rintro ⟨u, rfl⟩
    have hl := s.rank_mul_le_left u.val u.inv
    rw [u.val_inv, s.rank_one_eq] at hl
    exact le_antisymm (s.rank_le_width _) hl
  intro h
  obtain ⟨B, hb⟩ := innerInverse ω F Q A
  exact s.isUnit_of_full_rank (fun X => (faithful ω F Q X).mp) A B hb h

theorem mk_eq_zero (x : ∀ i, Matrix (Q i) (Q i) (F i)) (h : ∀ᶠ i in (ω : Filter I), x i = 0) :
    mk ω F Q x = 0 := by
  let A : Mat (∀ i, Matrix (Q i) (Q i) (F i)) 1 1 := Matrix.of fun _ _ => x
  have h0 : (rank ω F Q).rank (A.map (mk ω F Q)) = 0 := by
    refine tendsto_nhds_unique (tendsto_rank ω F Q A) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with i hi
    have he : representationMatrix (coordinate F Q i) A = 0 := by
      ext ⟨a, y⟩ ⟨c, z⟩
      simp [representationMatrix, A, coordinate, hi]
    simp [he, rowRank_zero]
  have he := (faithful ω F Q _).mp h0
  exact congrFun (congrFun he 0) 0

end MatrixUltraproduct

end B0205
