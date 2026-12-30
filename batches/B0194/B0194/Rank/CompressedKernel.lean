module

public import B0194.Rank.NormalSelection
public import B0194.Rank.RelativeMaximality

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped Classical

universe u v

variable {G : Type u} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x) (P : Finset (G ⧸ H)) {ι κ μ : Type v}

theorem cosetExtend_rightTranslate (h : H) (x : L2 ((P × ι) × H)) :
    cosetExtend c hc P ι (rightTranslate h x) =
      rightTranslate (h : G) (cosetExtend c hc P ι x) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  rw [rightTranslate_apply]
  by_cases hg : (g : G ⧸ H) ∈ P
  · rw [cosetExtend_apply_of_mem c hc P ι _ i g hg rfl,
      cosetExtend_apply_of_mem c hc P ι _ i _ hg (QuotientGroup.mk_mul_of_mem _ h.2),
      rightTranslate_apply]
    exact congrArg (fun q => (x : (P × ι) × H → ℂ) q)
      (Prod.ext rfl (Subtype.ext (mul_assoc _ _ _)))
  · rw [cosetExtend_apply_of_not_mem c hc P ι _ i g hg,
      cosetExtend_apply_of_not_mem c hc P ι _ i _ (by
        rw [QuotientGroup.mk_mul_of_mem _ h.2]
        exact hg)]

def cosetSection (X : InvariantSubspace ι G) : InvariantSubspace (P × ι) H :=
  ⟨X.1.comap (cosetExtend c hc P ι).toLinearMap,
    X.2.1.preimage (cosetExtend c hc P ι).continuous, fun h y hy => by
      change cosetExtend c hc P ι (rightTranslate h y) ∈ X.1
      rw [cosetExtend_rightTranslate]
      exact X.2.2 _ _ hy⟩

theorem cosetSection_mono {X Y : InvariantSubspace ι G} (h : X ≤ Y) :
    cosetSection c hc P X ≤ cosetSection c hc P Y :=
  fun _ hx => h hx

theorem cosetSection_inf (X Y : InvariantSubspace ι G) :
    cosetSection c hc P (X ⊓ Y) = cosetSection c hc P X ⊓ cosetSection c hc P Y := by
  apply Subtype.ext
  rw [val_inf]
  change (X ⊓ Y).1.comap (cosetExtend c hc P ι).toLinearMap = _
  rw [val_inf]
  rfl

theorem dim_cosetSection_le [Fintype ι] (X : InvariantSubspace ι G) :
    dim (cosetSection c hc P X) ≤ P.card * dim X := by
  have : CompleteSpace X.1 := X.2.1.completeSpace_coe
  exact vnDim_le_card_mul_vnDim c hc P ι X.1 X.2.1 X.2.2 _
    (cosetSection c hc P X).2.1 fun _ hy => hy

variable (S : Finset G)

def cosetCompression (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    Matrix (cosetProducts H S P × ι) (P × κ) (MonoidAlgebra ℂ H) :=
  fun y x => compressEntry c hc ℂ (A y.2 x.2) x.1 y.1

variable [Fintype ι] [Fintype κ] [Fintype μ]

theorem vnRank_cosetCompression (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (ha : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) :
    P.card * vnRank A ≤ vnRank (cosetCompression c hc P S A) ∧
      vnRank (cosetCompression c hc P S A) ≤
        P.card * vnRank A + Fintype.card ι * (cosetBoundary H S P).card := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  have h := compress_vnRank_bounds c hc (A.submatrix e f) S (fun i j => ha (e i) (f j)) P
  have he : compress c hc (A.submatrix e f) S P =
      (cosetCompression c hc P S A).submatrix
        (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) f) := rfl
  rwa [he, vnRank_submatrix_equiv, vnRank_submatrix_equiv] at h

theorem convolve_cosetCompression (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (ha : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (x : L2 ((P × κ) × H)) :
    convolveCLM A (cosetExtend c hc P κ x) =
      cosetExtend c hc (cosetProducts H S P) ι
        (convolveCLM (cosetCompression c hc P S A) x) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  by_cases hg : (g : G ⧸ H) ∈ cosetProducts H S P
  · let y : cosetProducts H S P := ⟨_, hg⟩
    let h : H := ⟨_, inv_section_mul_mem c hc (g := g) rfl⟩
    have he : g = c y * h := (mul_inv_cancel_left _ _).symm
    rw [he, convolveCLM_apply]
    symm
    change (l2Extend _ (cosetEmbedding_injective c hc (cosetProducts H S P) ι)
      (convolveCLM (cosetCompression c hc P S A) x) : ι × G → ℂ)
        (cosetEmbedding c _ ι ((y, i), h)) = _
    rw [l2Extend_apply_self, convolveCLM_apply, convolve_eq_sum_lmul, convolve_eq_sum_lmul,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact sum_lmul_compressEntry c hc P (A i j) y
      (fun z k => (x : (P × κ) × H → ℂ) ((z, j), k))
      (fun a => (cosetExtend c hc P κ x : κ × G → ℂ) (j, a))
      (fun z k => l2Extend_apply_self _ (cosetEmbedding_injective c hc P κ) x ((z, j), k))
      (fun a h' => cosetExtend_apply_of_not_mem c hc P κ x j a h') h
  · rw [cosetExtend_apply_of_not_mem c hc _ ι _ i g hg, convolveCLM_apply,
      convolve_eq_sum_lmul]
    refine Finset.sum_eq_zero fun j _ => lmul_eq_zero_of _ _ _ fun s hs => ?_
    refine cosetExtend_apply_of_not_mem c hc P κ x j _ fun hp => hg ?_
    have he : s • ((s⁻¹ * g : G) : G ⧸ H) = (g : G ⧸ H) := by
      rw [← mk_smul, mul_inv_cancel_left]
    rw [← he]
    exact mem_cosetProducts (ha i j s hs) hp

theorem compressed_projectedKernel (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G))
    (hs : ∀ i j, ∀ g ∈ (fromCols A B i j).coeff.support, g ∈ S) :
    let Y := projectedKernel (cosetCompression c hc P S A) (cosetCompression c hc P S B)
    Y ≤ cosetSection c hc P (projectedKernel A B) ∧
      P.card * dim (projectedKernel A B) ≤
        dim Y + Fintype.card ι * (cosetBoundary H S P).card := by
  intro Y
  have ha := fun i j => hs i (Sum.inl j)
  have hb := fun i j => hs i (Sum.inr j)
  constructor
  · apply (projectedKernel_le_iff _ _ _).mpr
    intro x y he
    change cosetExtend c hc P κ x ∈ (projectedKernel A B).1
    rw [mem_projectedKernel_iff, convolve_cosetCompression c hc P S A ha, he,
      ← convolve_cosetCompression c hc P S B hb]
    exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  · have h1 := (vnRank_cosetCompression c hc P S (fromCols A B) hs).2
    have h2 := (vnRank_cosetCompression c hc P S B hb).1
    let e : (P × κ) ⊕ (P × μ) ≃ P × (κ ⊕ μ) := (Equiv.prodSumDistrib _ _ _).symm
    have he : fromCols (cosetCompression c hc P S A) (cosetCompression c hc P S B) =
        (cosetCompression c hc P S (fromCols A B)).submatrix (Equiv.refl _) e := by
      refine Matrix.ext fun i j => ?_
      cases j <;> rfl
    unfold Y
    rw [dim_projectedKernel, dim_projectedKernel, SylvesterRank.ppLength,
      SylvesterRank.ppLength, he, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    simp only [rankOf_vnRankSylvester, vnRank_submatrix_equiv]
    linarith

end B0194
