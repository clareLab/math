module

public import B0194.Rank.CoefficientRank

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

variable {G k K D F I : Type*} [Group G] [Field k] [Field K] [DivisionRing D]
  [DivisionRing F] {m n : ℕ}

def augmentationHom : MonoidAlgebra k G →+* k where
  toFun := augmentation
  map_zero' := augmentation_zero
  map_one' := augmentation_one
  map_add' := augmentation_add
  map_mul' := augmentation_mul

theorem coefficientRank_augmentation {d : I → ℕ} {ω : Ultrafilter I}
    [∀ i, Nonempty (Fin (d i))] {t : ∀ i, K →+ Mat k (d i) (d i)}
    (hs : IsFieldModel ω d t) (A : Mat (MonoidAlgebra K G) m n) :
    (coefficientRank augmentationHom hs).rank A = augRank A := by
  let ψ : K →+* MonoidAlgebra K G := singleOneRingHom
  let r := coefficientRank (augmentationHom (G := G)) hs
  have he (x : MonoidAlgebra K G) :
      coefficientHom augmentationHom hs x =
        coefficientHom augmentationHom hs (ψ (augmentation x)) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, augmentation_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, augmentation_add, map_add, map_add, ha, hb]
    | single g a =>
      rw [augmentation_single]
      change RankUltraproduct.mk ω k _ (fun i =>
        (coefficientBlock (t i) (single g a)).map augmentationHom) =
        RankUltraproduct.mk ω k _ (fun i =>
          (coefficientBlock (t i) (single (1 : G) a)).map augmentationHom)
      refine congrArg _ (funext fun i => ?_)
      rw [coefficientBlock_single, coefficientBlock_single]
      exact Matrix.ext fun _ _ => (augmentation_single _ _).trans (augmentation_single _ _).symm
  have ha : A.map (coefficientHom augmentationHom hs) =
      ((A.map augmentation).map ψ).map (coefficientHom augmentationHom hs) :=
    Matrix.ext fun i j => he (A i j)
  change (RankUltraproduct.rank ω k _).rank _ = _
  rw [ha]
  exact (r.comap ψ).rank_eq_field_rank _

theorem coefficientRank_mono {d : I → ℕ} {ω : Ultrafilter I}
    [∀ i, Nonempty (Fin (d i))] {t : ∀ i, K →+ Mat k (d i) (d i)}
    (hs : IsFieldModel ω d t) (ψ : MonoidAlgebra k G →+* F) (φ : MonoidAlgebra k G →+* D)
    (ha : ∀ l p (B : Mat (MonoidAlgebra k G) l p), (rowRank (B.map ψ) : ℝ) ≤
      rowRank (B.map φ))
    (A : Mat (MonoidAlgebra K G) m n) :
    (coefficientRank ψ hs).rank A ≤ (coefficientRank φ hs).rank A := by
  have h₁ := tendsto_coefficientRank ψ hs A
  have h₂ := tendsto_coefficientRank φ hs A
  refine le_of_tendsto_of_tendsto' h₁ h₂ ?_
  intro i
  apply div_le_div_of_nonneg_right _ (by positivity)
  let B := coefficientExpansion (t i) A
  have h := ha _ _ (B.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
  change (rowRank ((B.map ψ).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) :
    ℝ) ≤ rowRank ((B.map φ).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) at h
  rwa [rowRank_submatrix_equiv, rowRank_submatrix_equiv] at h

theorem IsHughesFree.augmentation_extension [Algebra k K]
    {φ : MonoidAlgebra k G →+* D} {ψ : MonoidAlgebra K G →+* F}
    (hf : IsHughesFree k G D φ) (hf' : IsHughesFree K G F ψ) (hl : LocallyIndicable G)
    (ha : ∀ l p (B : Mat (MonoidAlgebra k G) l p), (augRank B : ℝ) ≤ rowRank (B.map φ))
    (A : Mat (MonoidAlgebra K G) m n) : (augRank A : ℝ) ≤ rowRank (A.map ψ) := by
  obtain ⟨d, t, hs⟩ := exists_fieldModel k K
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  have hc : ∀ l p (B : Mat (MonoidAlgebra k G) l p),
      (rowRank (B.map augmentationHom) : ℝ) ≤ rowRank (B.map φ) := by
    intro l p B
    have hb := ha l p B
    rw [augRank, Matrix.rank_eq_finrank_span_row] at hb
    exact hb
  exact (coefficientRank_augmentation hs A).symm.le.trans
    ((coefficientRank_mono hs augmentationHom φ hc A).trans_eq
      (coefficientRank_eq φ hs hf hl ψ hf' A))

theorem augmentation_le_vnRank_of_tau (k : Subfield ℂ)
    (ha : ∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A)
    (A : Mat (MonoidAlgebra ℂ G) m n) : (augRank A : ℝ) ≤ vnRank A := by
  have hl := locallyIndicable_of_augRank_le k ha
  obtain ⟨D, _, φ, hf, he⟩ := hl.exists_hughesFree_subfield k
  obtain ⟨F, _, ψ, hf', he'⟩ := hl.exists_hughesFree
  rw [he']
  exact hf.augmentation_extension hf' hl (fun l p B => (ha l p B).trans_eq (he l p B)) A

end B0194
