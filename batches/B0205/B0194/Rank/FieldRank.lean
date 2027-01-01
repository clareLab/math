module

public import B0194.Rank.RelativeMaximality
public import B0194.Groups.FoxCalculus

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {k G : Type*} [Field k] [Group G]

theorem exists_rank_factorization {m n : ℕ} (A : Mat k m n) :
    ∃ (B : Mat k m A.rank) (C : Mat k A.rank n) (D : Mat k A.rank m) (E : Mat k n A.rank),
      B * C = A ∧ D * B = 1 ∧ C * E = 1 := by
  let f := Matrix.toLin' A
  let e : LinearMap.range f ≃ₗ[k] (Fin A.rank → k) :=
    (Module.finBasis k (LinearMap.range f)).equivFun
  let b := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let c := e.toLinearMap.comp f.rangeRestrict
  have hb : Function.Injective b :=
    (LinearMap.range f).subtype_injective.comp e.symm.injective
  have hc : Function.Surjective c :=
    e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨d, hd⟩ := b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hb)
  obtain ⟨g, hg⟩ := c.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hc)
  have he : b.comp c = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' b, LinearMap.toMatrix' c, LinearMap.toMatrix' d,
    LinearMap.toMatrix' g, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, he, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hd, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

theorem SylvesterRank.rank_eq_field_rank (s : SylvesterRank k) {m n : ℕ} (A : Mat k m n) :
    s.rank A = A.rank := by
  obtain ⟨B, C, D, E, he, hd, hg⟩ := exists_rank_factorization A
  apply le_antisymm
  · have h := s.rank_mul_le_right B (1 : Mat k A.rank A.rank)
    rw [Matrix.mul_one, s.rank_one_eq] at h
    exact (congrArg (fun X => s.rank X) he.symm).le.trans ((s.rank_mul_le_left B C).trans h)
  · have h1 := s.rank_mul_le_left (D * A) E
    have h2 := s.rank_mul_le_right D A
    have h3 : D * A * E = 1 := by
      refine (congrArg (fun X : Mat k m n => D * X * E) he.symm).trans ?_
      rw [← Matrix.mul_assoc D B, hd, Matrix.one_mul, hg]
    rw [h3, s.rank_one_eq] at h1
    exact h1.trans h2

theorem single_one_augmentation [Subsingleton G] (x : MonoidAlgebra k G) :
    MonoidAlgebra.single (1 : G) (augmentation x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [augmentation_zero]
  | add x y hx hy => rw [augmentation_add, MonoidAlgebra.single_add, hx, hy]
  | single g c => rw [augmentation_single, Subsingleton.elim g 1]

theorem SylvesterRank.rank_eq_augRank [Subsingleton G] (s : SylvesterRank (MonoidAlgebra k G))
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) : s.rank A = augRank A := by
  let φ : k →+* MonoidAlgebra k G := MonoidAlgebra.singleOneRingHom
  have he : (A.map augmentation).map φ = A :=
    Matrix.ext fun i j => single_one_augmentation (A i j)
  have h := (s.comap φ).rank_eq_field_rank (A.map augmentation)
  rw [SylvesterRank.comap_rank, he] at h
  exact h

theorem maximalRank_of_subsingleton (k : Subfield ℂ) [Subsingleton G] :
    IsMaximalRank (tauFun k G) := by
  intro s _ m n A
  exact (s.rank_eq_augRank A).trans ((tauSylvester k G).rank_eq_augRank A).symm

theorem maximalRank_of_amenable (k : Subfield ℂ) (ha : IsAmenable G) :
    IsMaximalRank (tauFun k G) := by
  classical
  have hm : IsCoamenable (⊥ : Subgroup G) := by
    intro S η hη
    obtain ⟨P, hp, hs⟩ := ha S η hη
    let q := fun g : G => (g : G ⧸ (⊥ : Subgroup G))
    have hi : Function.Injective q := by
      intro a b he
      exact inv_mul_eq_one.mp (QuotientGroup.eq.mp he)
    refine ⟨P.image q, hp.image _, fun s h => ?_⟩
    have e : (P.image q).image (s • ·) = (P.image (s * ·)).image q := by
      rw [Finset.image_image, Finset.image_image]
      rfl
    rw [e, ← Finset.image_symmDiff _ _ hi, Finset.card_image_of_injective _ hi,
      Finset.card_image_of_injective _ hi]
    exact hs s h
  exact (coamenable_ranks.2 G ⊥ hm k).2 (maximalRank_of_subsingleton k)

end B0194
