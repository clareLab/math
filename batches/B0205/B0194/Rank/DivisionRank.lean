module

public import B0194.Rank.RowRank
public import B0194.Rank.RankLimit

@[expose] public noncomputable section

namespace B0194

open Matrix hiding single
open MonoidAlgebra

variable {E G : Type*} [DivisionRing E] [Group G] {m n : ℕ}

theorem exists_rowRank_factorization (A : Mat E m n) :
    ∃ (B : Mat E m (rowRank A)) (C : Mat E (rowRank A) n)
      (D : Mat E (rowRank A) m) (F : Mat E n (rowRank A)),
      B * C = A ∧ D * B = 1 ∧ C * F = 1 := by
  rw [rowRank_eq_range]
  let f := A.vecMulLinear
  let e := (Module.finBasis E (LinearMap.range f)).equivFun
  let c := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let b := e.toLinearMap.comp f.rangeRestrict
  have hc : Function.Injective c :=
    (LinearMap.range f).subtype_injective.comp e.symm.injective
  have hb : Function.Surjective b :=
    e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨g, hg⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hc)
  obtain ⟨d, hd⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  have he : c.comp b = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨b.toMatrixRight', c.toMatrixRight', d.toMatrixRight', g.toMatrixRight', ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrixRight'_comp, he]
    exact LinearMap.toMatrixRight'.apply_symm_apply _
  · rw [← LinearMap.toMatrixRight'_comp, hd, LinearMap.toMatrixRight'_id]
  · rw [← LinearMap.toMatrixRight'_comp, hg, LinearMap.toMatrixRight'_id]

theorem SylvesterRank.rank_eq_rowRank (s : SylvesterRank E) (A : Mat E m n) :
    s.rank A = rowRank A := by
  obtain ⟨B, C, D, F, he, hd, hg⟩ := exists_rowRank_factorization A
  refine le_antisymm ?_ ?_
  · exact (congrArg (fun X => s.rank X) he.symm).le.trans
      ((s.rank_mul_le_left B C).trans (s.rank_le_width B))
  · have h1 := s.rank_mul_le_left (D * A) F
    have h2 := s.rank_mul_le_right D A
    have h3 : D * A * F = 1 := by
      refine (congrArg (fun X : Mat E m n => D * X * F) he.symm).trans ?_
      rw [← Matrix.mul_assoc D B, hd, Matrix.one_mul, hg]
    rw [h3, s.rank_one_eq] at h1
    exact h1.trans h2

theorem SylvesterRank.rank_single (s : SylvesterRank (MonoidAlgebra E G))
    (g : G) (A : Mat E m n) : s.rank (A.map (single g)) = rowRank A := by
  have h (x y : G) : A.map (single x) * diagonal (fun _ => single y (1 : E)) =
      A.map (single (x * y)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply, single_mul_single, mul_one]
  have h₁ := s.rank_mul_le_left (A.map (single 1)) (diagonal (fun _ => single g (1 : E)))
  have h₂ := s.rank_mul_le_left (A.map (single g)) (diagonal (fun _ => single g⁻¹ (1 : E)))
  rw [h, one_mul] at h₁
  rw [h, mul_inv_cancel] at h₂
  let φ : E →+* MonoidAlgebra E G := MonoidAlgebra.singleOneRingHom
  have he := (s.comap φ).rank_eq_rowRank A
  rw [comap_rank] at he
  exact (le_antisymm h₁ h₂).trans he

end B0194
