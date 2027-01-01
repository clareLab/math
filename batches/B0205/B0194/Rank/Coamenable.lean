module

public import B0194.Rank.Reindex

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical
open ContinuousLinearMap Matrix

section Reindexing

variable {G : Type*} [Group G] {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ']

theorem convolveCLM_submatrix (M : Matrix ι κ (MonoidAlgebra ℂ G)) (e : ι' ≃ ι) (f : κ' ≃ κ)
    (x : L2 (κ × G)) :
    convolveCLM (M.submatrix e f) (coordinateRestrict f f.injective x) =
      coordinateExtend e.symm e.symm.injective (convolveCLM M x) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i', g⟩ := p
  have h := coordinateExtend_apply_self e.symm e.symm.injective (convolveCLM M x) (e i') g
  rw [e.symm_apply_apply] at h
  rw [h, convolveCLM_apply, convolveCLM_apply, convolve_eq_sum_lmul, convolve_eq_sum_lmul]
  exact Equiv.sum_comp f (fun j => lmul (M (e i') j) (fun g => (x : κ × G → ℂ) (j, g)) g)

theorem vnRank_submatrix_equiv (M : Matrix ι κ (MonoidAlgebra ℂ G)) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    vnRank (M.submatrix e f) = vnRank M := by
  rw [vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range, opRange_eq_range]
  have hr : (convolveCLM (M.submatrix e f)).range = (convolveCLM M).range.map
      (coordinateExtend (G := G) e.symm e.symm.injective : L2 (ι × G) →ₗ[ℂ] L2 (ι' × G)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨convolveCLM M (coordinateExtend f f.injective x), ⟨_, rfl⟩, ?_⟩
      change coordinateExtend e.symm e.symm.injective
        (convolveCLM M (coordinateExtend f f.injective x)) = _
      rw [← convolveCLM_submatrix M e f, coordinateRestrict_coordinateExtend]
      rfl
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨coordinateRestrict f f.injective x, convolveCLM_submatrix M e f x⟩
  rw [hr, vnDim_map_coordinateExtend]

end Reindexing

section Rows

variable {G : Type*} [Group G] {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem vnRank_add_vnDim_ker' (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    vnRank M + vnDim (convolveCLM M).ker = Fintype.card κ := by
  rw [vnRank_eq_vnDim, opRange_eq_range, vnDim_range_add_vnDim_ker _ (convolveCLM_commutes M)]

theorem convolveCLM_fromRows_inl (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (N : Matrix ι' κ (MonoidAlgebra ℂ G)) (x : L2 (κ × G)) (i : ι) (g : G) :
    (convolveCLM (fromRows M N) x : (ι ⊕ ι') × G → ℂ) (Sum.inl i, g) =
      (convolveCLM M x : ι × G → ℂ) (i, g) := by
  rw [convolveCLM_apply, convolveCLM_apply]
  rfl

theorem convolveCLM_fromRows_inr (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (N : Matrix ι' κ (MonoidAlgebra ℂ G)) (x : L2 (κ × G)) (i : ι') (g : G) :
    (convolveCLM (fromRows M N) x : (ι ⊕ ι') × G → ℂ) (Sum.inr i, g) =
      (convolveCLM N x : ι' × G → ℂ) (i, g) := by
  rw [convolveCLM_apply, convolveCLM_apply]
  rfl

theorem ker_convolveCLM_fromRows (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (N : Matrix ι' κ (MonoidAlgebra ℂ G)) :
    (convolveCLM (fromRows M N)).ker = (convolveCLM M).ker ⊓ (convolveCLM N).ker := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    refine ⟨lp.ext (funext fun p => ?_), lp.ext (funext fun p => ?_)⟩
    · obtain ⟨i, g⟩ := p
      rw [← convolveCLM_fromRows_inl M N, h]
      rfl
    · obtain ⟨i, g⟩ := p
      rw [← convolveCLM_fromRows_inr M N, h]
      rfl
  · rintro ⟨h1, h2⟩
    refine lp.ext (funext fun p => ?_)
    obtain ⟨i | i, g⟩ := p
    · rw [convolveCLM_fromRows_inl, h1]
      rfl
    · rw [convolveCLM_fromRows_inr, h2]
      rfl

end Rows

section Matrices

variable {G : Type*} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x)

def representativeMatrix (R : Type*) [Semiring R] (X : Finset (G ⧸ H)) (n : ℕ) :
    Matrix (Fin n) (X × Fin n) (MonoidAlgebra R G) :=
  fun j q => if j = q.2 then MonoidAlgebra.single (c q.1) 1 else 0

def compressMatrix (R : Type*) [Semiring R] {m n : ℕ} (A : Mat (MonoidAlgebra R G) m n)
    (S : Finset G) (P : Finset (G ⧸ H)) :
    Matrix (cosetProducts H S P × Fin m) (P × Fin n) (MonoidAlgebra R H) :=
  fun y x => compressEntry c hc R (A y.2 x.2) x.1 y.1

theorem mapDomain_coe_finsuppSum {R : Type*} [Semiring R] (f : G →₀ R)
    (g : G → R → MonoidAlgebra R H) :
    MonoidAlgebra.mapDomain ((↑) : H → G) (f.sum g) =
      f.sum fun a b => MonoidAlgebra.mapDomain ((↑) : H → G) (g a b) :=
  map_finsuppSum (MonoidAlgebra.mapDomainRingHom R H.subtype) f g

theorem mul_single_section (R : Type*) [Semiring R] (a : MonoidAlgebra R G) (S : Finset G)
    (P : Finset (G ⧸ H)) (x : P) (ha : ∀ s ∈ a.coeff.support, s ∈ S) :
    a * MonoidAlgebra.single (c x) 1 = ∑ y : cosetProducts H S P,
      MonoidAlgebra.single (c y) 1 *
        MonoidAlgebra.mapDomain ((↑) : H → G) (compressEntry c hc R a x y) := by
  have hL : a * MonoidAlgebra.single (c x) 1 =
      ∑ s ∈ a.coeff.support, MonoidAlgebra.single (s * c x) (a.coeff s) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a]
    rw [Finsupp.sum_mul, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MonoidAlgebra.single_mul_single, mul_one]
  have hR : ∀ y : cosetProducts H S P, MonoidAlgebra.single (c y) 1 *
      MonoidAlgebra.mapDomain ((↑) : H → G) (compressEntry c hc R a x y) =
        ∑ s ∈ a.coeff.support, MonoidAlgebra.single (c y) 1 *
          MonoidAlgebra.mapDomain ((↑) : H → G) (if h : s • (x : G ⧸ H) = y then
            MonoidAlgebra.single ⟨(c y)⁻¹ * s * c x, section_mem c hc h⟩ (a.coeff s) else 0) := by
    intro y
    rw [compressEntry, mapDomain_coe_finsuppSum, Finsupp.mul_sum]
    rfl
  rw [hL, Finset.sum_congr rfl fun y _ => hR y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  set y0 : cosetProducts H S P := ⟨s • (x : G ⧸ H), mem_cosetProducts (ha s hs) x.2⟩ with hy0
  rw [Finset.sum_eq_single y0]
  · rw [dite_eq_left (show s • (x : G ⧸ H) = (y0 : G ⧸ H) from rfl),
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    simp [hy0, mul_assoc]
  · intro y _ hy
    rw [dite_eq_right (fun h => hy (Subtype.ext h.symm)), MonoidAlgebra.mapDomain_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_representativeMatrix (R : Type*) [Semiring R] {m n : ℕ}
    (A : Mat (MonoidAlgebra R G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H)) :
    A * representativeMatrix c R P n = representativeMatrix c R (cosetProducts H S P) m *
      (compressMatrix c hc R A S P).map (MonoidAlgebra.mapDomain ((↑) : H → G)) := by
  refine Matrix.ext fun i q => ?_
  obtain ⟨x, j⟩ := q
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [representativeMatrix, Matrix.map_apply, compressMatrix, mul_ite, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_single_section c hc R (A i j) S P x (hS i j)

theorem toComplex_mapDomain (k : Subfield ℂ) (a : MonoidAlgebra k H) :
    toComplex k (MonoidAlgebra.mapDomain ((↑) : H → G) a) =
      MonoidAlgebra.mapDomain ((↑) : H → G) (toComplex k a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [toComplex]
  | add a b ha hb =>
    simp only [toComplex, MonoidAlgebra.mapDomain_add, MonoidAlgebra.map_add] at ha hb ⊢
    rw [ha, hb]
  | single t r => simp [toComplex, MonoidAlgebra.map_single]

theorem toComplex_compressEntry (k : Subfield ℂ) (a : MonoidAlgebra k G) (x y : G ⧸ H) :
    toComplex k (compressEntry c hc k a x y) = compressEntry c hc ℂ (toComplex k a) x y := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [toComplex, compressEntry_zero]
  | add a b ha hb =>
    simp only [toComplex, compressEntry_add, MonoidAlgebra.map_add] at ha hb ⊢
    rw [ha, hb]
  | single s r =>
    simp only [toComplex, MonoidAlgebra.map_single, compressEntry_single]
    split_ifs <;> simp [MonoidAlgebra.map_single]

theorem map_compressMatrix (k : Subfield ℂ) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n)
    (S : Finset G) (P : Finset (G ⧸ H)) :
    ((compressMatrix c hc k A S P).map (MonoidAlgebra.mapDomain ((↑) : H → G))).map
        (toComplex k) =
      (compress c hc (A.map (toComplex k)) S P).map (MonoidAlgebra.mapDomain ((↑) : H → G)) := by
  ext ⟨y, i⟩ ⟨x, j⟩
  simp only [Matrix.map_apply, compressMatrix, compress_apply]
  rw [toComplex_mapDomain, toComplex_compressEntry]

theorem map_representativeMatrix (k : Subfield ℂ) (X : Finset (G ⧸ H)) (n : ℕ) :
    (representativeMatrix c k X n).map (toComplex k) = representativeMatrix c ℂ X n := by
  ext j q
  simp only [Matrix.map_apply, representativeMatrix]
  split_ifs <;> simp [toComplex]

end Matrices

section Analytic

variable {G : Type*} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x)

theorem subgroupExtend_apply_of_mem {ι : Type*} (u : L2 (ι × H)) (i : ι) {g : G} (hg : g ∈ H) :
    (subgroupExtend H ι u : ι × G → ℂ) (i, g) = (u : ι × H → ℂ) (i, ⟨g, hg⟩) :=
  subgroupExtend_apply_mem H u i ⟨g, hg⟩

theorem lmul_ite_single (p : Prop) [Decidable p] (t : G) (f : G → ℂ) (g : G) :
    lmul (if p then MonoidAlgebra.single t (1 : ℂ) else 0) f g = if p then f (t⁻¹ * g) else 0 := by
  split_ifs
  · rw [lmul_single]
    exact one_mul _
  · rw [lmul_zero_left]
    rfl

theorem convolveCLM_representativeMatrix (P : Finset (G ⧸ H)) (n : ℕ)
    (u : L2 ((P × Fin n) × H)) :
    convolveCLM (representativeMatrix c ℂ P n) (subgroupExtend H (P × Fin n) u) =
      cosetExtend c hc P (Fin n) u := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨j, g⟩ := p
  rw [convolveCLM_apply, convolve_eq_sum_lmul, Fintype.sum_prod_type]
  simp only [representativeMatrix, lmul_ite_single, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hg : (g : G ⧸ H) ∈ P
  · rw [Finset.sum_eq_single (⟨(g : G ⧸ H), hg⟩ : P),
      cosetExtend_apply_of_mem c hc P (Fin n) u j g hg rfl,
      subgroupExtend_apply_of_mem u _ (inv_section_mul_mem c hc rfl)]
    · intro x _ hx
      refine subgroupExtend_apply_of_not_mem H u _ fun hm => hx (Subtype.ext ?_)
      have h1 : ((c x.1 * ((c x.1)⁻¹ * g) : G) : G ⧸ H) = x.1 :=
        section_mul_mk c hc x.1 ⟨_, hm⟩
      rw [mul_inv_cancel_left] at h1
      exact h1.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [cosetExtend_apply_of_not_mem c hc P (Fin n) u j g hg]
    refine Finset.sum_eq_zero fun x _ => ?_
    refine subgroupExtend_apply_of_not_mem H u _ fun hm => hg ?_
    have h1 : ((c x.1 * ((c x.1)⁻¹ * g) : G) : G ⧸ H) = x.1 :=
      section_mul_mk c hc x.1 ⟨_, hm⟩
    rw [mul_inv_cancel_left] at h1
    rw [h1]
    exact x.2

theorem vnDim_ker_compress_le {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (P : Finset (G ⧸ H)) :
    vnDim (convolveCLM (compress c hc A S P)).ker ≤ P.card *
      (vnRank (fromRows ((compress c hc A S P).map (MonoidAlgebra.mapDomain ((↑) : H → G)))
          (representativeMatrix c ℂ P n)) -
        vnRank ((compress c hc A S P).map (MonoidAlgebra.mapDomain ((↑) : H → G)))) := by
  set CG := (compress c hc A S P).map (MonoidAlgebra.mapDomain ((↑) : H → G)) with hCG
  set LG := representativeMatrix c ℂ P n with hLG
  have : CompleteSpace (convolveCLM CG).ker := (convolveCLM CG).isClosed_ker.completeSpace_coe
  have hKinv : ∀ (h : G) (v : L2 ((P × Fin n) × G)), v ∈ (convolveCLM CG).ker →
      rightTranslate h v ∈ (convolveCLM CG).ker :=
    fun h v hv => mem_ker_rightTranslate (convolveCLM_commutes CG) h hv
  have hD : CommutesWithRightTranslations
      (convolveCLM LG ∘L (convolveCLM CG).ker.starProjection) :=
    (convolveCLM_commutes LG).comp (starProjection_commutes _ hKinv)
  have hWinv : ∀ (h : G) (v : L2 (Fin n × G)),
      v ∈ (convolveCLM LG ∘L (convolveCLM CG).ker.starProjection).range.topologicalClosure →
        rightTranslate h v ∈
          (convolveCLM LG ∘L (convolveCLM CG).ker.starProjection).range.topologicalClosure :=
    fun h v hv => mem_closure_of_invariant (range_invariant hD) h hv
  have hY : ∀ y ∈ (convolveCLM (compress c hc A S P)).ker, cosetExtend c hc P (Fin n) y ∈
      (convolveCLM LG ∘L (convolveCLM CG).ker.starProjection).range.topologicalClosure := by
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have hk : subgroupExtend H (P × Fin n) y ∈ (convolveCLM CG).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hCG,
        convolveCLM_map_subgroupExtend, hy, map_zero]
    refine Submodule.le_topologicalClosure _ ⟨subgroupExtend H (P × Fin n) y, ?_⟩
    change convolveCLM LG ((convolveCLM CG).ker.starProjection (subgroupExtend H _ y)) = _
    rw [ Submodule.starProjection_eq_self_iff.2 hk, hLG,
      convolveCLM_representativeMatrix]
  have h1 := vnDim_le_card_mul_vnDim c hc P (Fin n)
    (convolveCLM LG ∘L (convolveCLM CG).ker.starProjection).range.topologicalClosure
    (Submodule.isClosed_topologicalClosure _) hWinv (convolveCLM (compress c hc A S P)).ker
    (convolveCLM (compress c hc A S P)).isClosed_ker hY
  rw [vnDim_closure] at h1
  have hrn := vnDim_range_add_vnDim_ker _ hD
  have hsup : (convolveCLM CG).kerᗮ ⊔ ((convolveCLM CG).ker ⊓ (convolveCLM LG).ker) ≤
      (convolveCLM LG ∘L (convolveCLM CG).ker.starProjection).ker := by
    refine sup_le (fun v hv => ?_) (fun v hv => ?_)
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        (Submodule.starProjection_apply_eq_zero_iff _).2 hv, map_zero]
    · obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Submodule.starProjection_eq_self_iff.2 hv1]
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv2
      exact hv2
  have h2 := vnDim_mono hsup
  rw [vnDim_sup (Submodule.orthogonal_le inf_le_left)] at h2
  have h3 := vnDim_orthogonal (convolveCLM CG).ker
  have h4 := vnRank_add_vnDim_ker' (fromRows CG LG)
  have h5 := vnRank_add_vnDim_ker' CG
  rw [ker_convolveCLM_fromRows] at h4
  have hp : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have h6 : vnDim (convolveCLM LG ∘L (convolveCLM CG).ker.starProjection).range ≤
      vnRank (fromRows CG LG) - vnRank CG := by
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h6 hp)

end Analytic

end B0194
