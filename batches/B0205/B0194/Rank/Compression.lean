module

public import B0194.Rank.Sylvester

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical
open ContinuousLinearMap

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem inner_starProjection_self (K : Submodule ℂ F) [K.HasOrthogonalProjection] (w : F) :
    ⟪K.starProjection w, w⟫_ℂ = ⟪K.starProjection w, K.starProjection w⟫_ℂ := by
  calc ⟪K.starProjection w, w⟫_ℂ = ⟪K.starProjection (K.starProjection w), w⟫_ℂ := by
        rw [Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem w)]
    _ = ⟪K.starProjection w, K.starProjection w⟫_ℂ := K.inner_starProjection_left_eq_right _ _

theorem inner_adjoint_starProjection (B : E →L[ℂ] F) (K : Submodule ℂ F)
    [K.HasOrthogonalProjection] (v : E) :
    ⟪(B†) (K.starProjection (B v)), v⟫_ℂ =
      ⟪K.starProjection (B v), K.starProjection (B v)⟫_ℂ := by
  rw [adjoint_inner_left, inner_starProjection_self]

theorem norm_sq_starProjection_le_of_fixed (B : E →L[ℂ] F) (K : Submodule ℂ F)
    [K.HasOrthogonalProjection] (Y : Submodule ℂ E) [Y.HasOrthogonalProjection]
    (hY : ∀ y ∈ Y, (B†) (K.starProjection (B y)) = y) (v : E) :
    ‖Y.starProjection v‖ ^ 2 ≤ ‖K.starProjection (B v)‖ ^ 2 := by
  set f := Y.starProjection v with hf
  have hfY : f ∈ Y := Y.starProjection_apply_mem v
  have hu : v - f ∈ Yᗮ := Y.sub_starProjection_mem_orthogonal v
  have hsplit : K.starProjection (B v) =
      K.starProjection (B f) + K.starProjection (B (v - f)) := by
    rw [← map_add, ← map_add, add_sub_cancel]
  have h0 : ⟪K.starProjection (B f), K.starProjection (B (v - f))⟫_ℂ = 0 := by
    rw [← K.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem _),
      ← adjoint_inner_left B, hY f hfY]
    exact Submodule.inner_right_of_mem_orthogonal hfY hu
  have h1 : ‖K.starProjection (B f)‖ ^ 2 = ‖f‖ ^ 2 := by
    have h2 : ⟪K.starProjection (B f), K.starProjection (B f)⟫_ℂ = ⟪f, f⟫_ℂ := by
      rw [← inner_adjoint_starProjection B K f, hY f hfY]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    exact_mod_cast h2
  have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [hsplit]
  nlinarith [h3, h1, sq_nonneg ‖K.starProjection (B (v - f))‖]

theorem norm_sq_starProjection_le_of_range (B : E →L[ℂ] F) (hB : ∀ v, ‖B v‖ ≤ ‖v‖)
    (K : Submodule ℂ F) [K.HasOrthogonalProjection] (W : Submodule ℂ E)
    [W.HasOrthogonalProjection] (hW : ∀ v, (B†) (K.starProjection (B v)) ∈ W) (v : E) :
    ‖K.starProjection (B v)‖ ^ 2 ≤ ‖W.starProjection v‖ ^ 2 := by
  set w := W.starProjection v
  have hu : v - w ∈ Wᗮ := W.sub_starProjection_mem_orthogonal v
  have h0 : K.starProjection (B (v - w)) = 0 := by
    have h2 : ⟪K.starProjection (B (v - w)), K.starProjection (B (v - w))⟫_ℂ = 0 := by
      rw [← inner_adjoint_starProjection B K (v - w)]
      exact Submodule.inner_right_of_mem_orthogonal (hW _) hu
    exact inner_self_eq_zero.1 h2
  have hsplit : K.starProjection (B v) = K.starProjection (B w) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact h0
  rw [hsplit]
  have h3 : ‖K.starProjection (B w)‖ ≤ ‖w‖ := (K.norm_starProjection_apply_le _).trans (hB w)
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

end Hilbert

section Basics

variable {α β : Type*}

theorem l2Extend_single [DecidableEq α] [DecidableEq β] (f : β → α)
    (hf : Function.Injective f) (b : β) (r : ℂ) :
    l2Extend f hf (lp.single 2 b r) = lp.single 2 (f b) r := by
  refine lp.ext (funext fun a => ?_)
  by_cases ha : ∃ b', f b' = a
  · obtain ⟨b', rfl⟩ := ha
    rw [l2Extend_apply_self, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [hf.eq_iff]
  · simp only [not_exists] at ha
    rw [l2Extend_apply_of_not_mem _ _ _ _ ha, lp.single_apply, Pi.single_eq_of_ne (Ne.symm (ha b))]

variable {G : Type*} [Group G] {ι κ : Type*}

theorem lmul_congr (a : MonoidAlgebra ℂ G) (f f' : G → ℂ) (g : G)
    (h : ∀ s ∈ a.coeff.support, f (s⁻¹ * g) = f' (s⁻¹ * g)) : lmul a f g = lmul a f' g :=
  Finset.sum_congr rfl fun s hs => by
    dsimp only
    rw [h s hs]

theorem lmul_eq_zero_of (a : MonoidAlgebra ℂ G) (f : G → ℂ) (g : G)
    (h : ∀ s ∈ a.coeff.support, f (s⁻¹ * g) = 0) : lmul a f g = 0 :=
  Finset.sum_eq_zero fun s hs => by
    dsimp only
    rw [h s hs, mul_zero]

theorem mem_ker_rightTranslate {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (hT : CommutesWithRightTranslations T) (h : G) {v : L2 (κ × G)} (hv : v ∈ T.ker) :
    rightTranslate h v ∈ T.ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
  rw [hT, hv, map_zero]

theorem norm_starProjection_single_eq (W : Submodule ℂ (L2 (ι × G))) [W.HasOrthogonalProjection]
    (hW : ∀ (h : G) (v : L2 (ι × G)), v ∈ W → rightTranslate h v ∈ W) (i : ι) (g : G) :
    ‖W.starProjection (lp.single 2 (i, g) 1)‖ =
      ‖W.starProjection (lp.single 2 (i, (1 : G)) 1)‖ := by
  have h1 : lp.single 2 (i, g) (1 : ℂ) = rightTranslate g⁻¹ (lp.single 2 (i, (1 : G)) 1) := by
    rw [rightTranslate_single]
    simp
  rw [h1, starProjection_commutes W hW, LinearIsometryEquiv.norm_map]

theorem mk_smul {H : Subgroup G} (s g : G) : ((s * g : G) : G ⧸ H) = s • (g : G ⧸ H) :=
  rfl

end Basics

section Cosets

variable {G : Type*} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x)

include hc in
theorem inv_section_mul_mem {x : G ⧸ H} {g : G} (hg : (g : G ⧸ H) = x) : (c x)⁻¹ * g ∈ H :=
  QuotientGroup.eq.mp ((hc x).trans hg.symm)

include hc in
theorem section_mul_mk (x : G ⧸ H) (h : H) : ((c x * h : G) : G ⧸ H) = x := by
  rw [QuotientGroup.mk_mul_of_mem _ h.2, hc]

theorem mem_cosetProducts {S : Finset G} {P : Finset (G ⧸ H)} {s : G} {x : G ⧸ H} (hs : s ∈ S)
    (hx : x ∈ P) : s • x ∈ cosetProducts H S P :=
  Finset.mem_image.2 ⟨(s, x), Finset.mem_product.2 ⟨hs, hx⟩, rfl⟩

def cosetEmbedding (X : Finset (G ⧸ H)) (ι : Type*) : (X × ι) × H → ι × G :=
  fun q => (q.1.2, c q.1.1 * q.2)

include hc in
theorem cosetEmbedding_injective (X : Finset (G ⧸ H)) (ι : Type*) :
    Function.Injective (cosetEmbedding c X ι) := by
  rintro ⟨⟨x, i⟩, h⟩ ⟨⟨x', i'⟩, h'⟩ he
  simp only [cosetEmbedding, Prod.mk.injEq] at he
  obtain ⟨hi, hg⟩ := he
  have hx : x = x' := by
    apply Subtype.ext
    rw [← section_mul_mk c hc x.1 h, hg, section_mul_mk c hc x'.1 h']
  subst hx hi
  rw [Subtype.ext (mul_left_cancel hg)]

variable (X : Finset (G ⧸ H)) (ι : Type*)

def cosetExtend : L2 ((X × ι) × H) →L[ℂ] L2 (ι × G) :=
  l2Extend (cosetEmbedding c X ι) (cosetEmbedding_injective c hc X ι)

def cosetRestrict : L2 (ι × G) →L[ℂ] L2 ((X × ι) × H) :=
  l2Restrict (cosetEmbedding c X ι) (cosetEmbedding_injective c hc X ι)

theorem cosetRestrict_apply (w : L2 (ι × G)) (q : (X × ι) × H) :
    (cosetRestrict c hc X ι w : (X × ι) × H → ℂ) q = (w : ι × G → ℂ) (q.1.2, c q.1.1 * q.2) :=
  rfl

theorem adjoint_cosetExtend : (cosetExtend c hc X ι)† = cosetRestrict c hc X ι := by
  rw [cosetExtend, l2Extend, adjoint_adjoint]
  rfl

theorem cosetRestrict_cosetExtend (u : L2 ((X × ι) × H)) :
    cosetRestrict c hc X ι (cosetExtend c hc X ι u) = u :=
  l2Restrict_l2Extend _ _ u

theorem norm_cosetExtend (u : L2 ((X × ι) × H)) : ‖cosetExtend c hc X ι u‖ = ‖u‖ :=
  norm_l2Extend _ _ u

theorem cosetExtend_apply_of_mem (u : L2 ((X × ι) × H)) (i : ι) (g : G) {x : G ⧸ H}
    (hx : x ∈ X) (hg : (g : G ⧸ H) = x) :
    (cosetExtend c hc X ι u : ι × G → ℂ) (i, g) =
      (u : (X × ι) × H → ℂ) ((⟨x, hx⟩, i), ⟨(c x)⁻¹ * g, inv_section_mul_mem c hc hg⟩) := by
  have hp : (i, g) = cosetEmbedding c X ι
      ((⟨x, hx⟩, i), ⟨(c x)⁻¹ * g, inv_section_mul_mem c hc hg⟩) := by
    simp [cosetEmbedding]
  rw [hp]
  exact l2Extend_apply_self _ _ u _

theorem cosetExtend_apply_of_not_mem (u : L2 ((X × ι) × H)) (i : ι) (g : G)
    (hg : (g : G ⧸ H) ∉ X) : (cosetExtend c hc X ι u : ι × G → ℂ) (i, g) = 0 := by
  refine l2Extend_apply_of_not_mem _ _ u _ fun b hb => hg ?_
  have h1 : c b.1.1 * b.2 = g := (Prod.ext_iff.1 hb).2
  rw [← h1, section_mul_mk c hc]
  exact b.1.1.2

theorem cosetExtend_cosetRestrict_apply (w : L2 (ι × G)) (i : ι) (g : G)
    (hg : (g : G ⧸ H) ∈ X) :
    (cosetExtend c hc X ι (cosetRestrict c hc X ι w) : ι × G → ℂ) (i, g) =
      (w : ι × G → ℂ) (i, g) := by
  rw [cosetExtend_apply_of_mem c hc X ι _ i g hg rfl]
  show (w : ι × G → ℂ) (i, c (g : G ⧸ H) * ((c (g : G ⧸ H))⁻¹ * g)) = (w : ι × G → ℂ) (i, g)
  rw [mul_inv_cancel_left]

theorem cosetExtend_single (q : X × ι) :
    cosetExtend c hc X ι (lp.single 2 (q, 1) 1) = lp.single 2 (q.2, c q.1) 1 := by
  rw [cosetExtend, l2Extend_single]
  simp [cosetEmbedding]

variable [Fintype ι]

theorem sum_norm_sq_starProjection_section (W : Submodule ℂ (L2 (ι × G)))
    [W.HasOrthogonalProjection] (hWc : IsClosed (W : Set (L2 (ι × G))))
    (hW : ∀ (h : G) (v : L2 (ι × G)), v ∈ W → rightTranslate h v ∈ W) :
    ∑ q : X × ι, ‖W.starProjection (lp.single 2 (q.2, c q.1) 1)‖ ^ 2 = X.card * vnDim W := by
  have hcl : W.topologicalClosure = W := IsClosed.submodule_topologicalClosure_eq hWc
  have h1 : ∀ q : X × ι, ‖W.starProjection (lp.single 2 (q.2, c q.1) 1)‖ ^ 2 =
      ‖W.topologicalClosure.starProjection (lp.single 2 (q.2, (1 : G)) 1)‖ ^ 2 := by
    intro q
    rw [norm_starProjection_single_eq W hW, ← starProjection_eq_of_eq hcl]
  rw [Finset.sum_congr rfl fun q _ => h1 q, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  unfold vnDim
  congr!

theorem vnDim_eq_sum_single (Y : Submodule ℂ (L2 ((X × ι) × H))) :
    vnDim Y = ∑ q : X × ι, ‖Y.topologicalClosure.starProjection (lp.single 2 (q, 1) 1)‖ ^ 2 := by
  unfold vnDim
  congr!

theorem vnDim_le_card_mul_vnDim (W : Submodule ℂ (L2 (ι × G))) [W.HasOrthogonalProjection]
    (hWc : IsClosed (W : Set (L2 (ι × G))))
    (hW : ∀ (h : G) (v : L2 (ι × G)), v ∈ W → rightTranslate h v ∈ W)
    (Y : Submodule ℂ (L2 ((X × ι) × H))) (hYc : IsClosed (Y : Set (L2 ((X × ι) × H))))
    (hY : ∀ y ∈ Y, cosetExtend c hc X ι y ∈ W) : vnDim Y ≤ X.card * vnDim W := by
  have : CompleteSpace Y := hYc.completeSpace_coe
  have hcl : Y.topologicalClosure = Y := IsClosed.submodule_topologicalClosure_eq hYc
  rw [← sum_norm_sq_starProjection_section c X ι W hWc hW, vnDim_eq_sum_single]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [starProjection_eq_of_eq hcl, ← cosetExtend_single c hc X ι q]
  refine norm_sq_starProjection_le_of_fixed (cosetExtend c hc X ι) W Y (fun y hy => ?_) _
  rw [Submodule.starProjection_eq_self_iff.2 (hY y hy), adjoint_cosetExtend,
    cosetRestrict_cosetExtend]

theorem card_mul_vnDim_le_vnDim (W : Submodule ℂ (L2 (ι × G))) [W.HasOrthogonalProjection]
    (hWc : IsClosed (W : Set (L2 (ι × G))))
    (hW : ∀ (h : G) (v : L2 (ι × G)), v ∈ W → rightTranslate h v ∈ W)
    (Z : Submodule ℂ (L2 ((X × ι) × H))) (hZc : IsClosed (Z : Set (L2 ((X × ι) × H))))
    (hZ : ∀ v, cosetRestrict c hc X ι (W.starProjection (cosetExtend c hc X ι v)) ∈ Z) :
    X.card * vnDim W ≤ vnDim Z := by
  have : CompleteSpace Z := hZc.completeSpace_coe
  have hcl : Z.topologicalClosure = Z := IsClosed.submodule_topologicalClosure_eq hZc
  rw [← sum_norm_sq_starProjection_section c X ι W hWc hW, vnDim_eq_sum_single]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [starProjection_eq_of_eq hcl, ← cosetExtend_single c hc X ι q]
  refine norm_sq_starProjection_le_of_range (cosetExtend c hc X ι)
    (fun v => (norm_cosetExtend c hc X ι v).le) W Z (fun v => ?_) _
  rw [adjoint_cosetExtend]
  exact hZ v

end Cosets

section Entries

variable {G : Type*} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x) (R : Type*) [Semiring R]

def compressEntry (a : MonoidAlgebra R G) (x y : G ⧸ H) : MonoidAlgebra R H :=
  a.coeff.sum fun s r => if hs : s • x = y then
    MonoidAlgebra.single ⟨(c y)⁻¹ * s * c x, section_mem c hc hs⟩ r else 0

theorem compress_apply {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (P : Finset (G ⧸ H)) (y : cosetProducts H S P) (i : Fin m) (x : P) (j : Fin n) :
    compress c hc A S P (y, i) (x, j) = compressEntry c hc ℂ (A i j) x y :=
  rfl

theorem compressEntry_zero (x y : G ⧸ H) : compressEntry c hc R 0 x y = 0 := by
  simp [compressEntry]

theorem compressEntry_add (a b : MonoidAlgebra R G) (x y : G ⧸ H) :
    compressEntry c hc R (a + b) x y = compressEntry c hc R a x y + compressEntry c hc R b x y := by
  unfold compressEntry
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun s => by split_ifs <;> simp)
    (fun s r r' => by split_ifs <;> simp [MonoidAlgebra.single_add])

theorem compressEntry_single (s : G) (r : R) (x y : G ⧸ H) :
    compressEntry c hc R (MonoidAlgebra.single s r) x y = if hs : s • x = y then
      MonoidAlgebra.single ⟨(c y)⁻¹ * s * c x, section_mem c hc hs⟩ r else 0 := by
  unfold compressEntry
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by split_ifs <;> simp)

theorem sum_lmul_compressEntry (X : Finset (G ⧸ H)) (a : MonoidAlgebra ℂ G) (y : G ⧸ H)
    (f : X → H → ℂ) (F : G → ℂ) (hF : ∀ (x : X) (t : H), F (c x * t) = f x t)
    (hF0 : ∀ g : G, (g : G ⧸ H) ∉ X → F g = 0) (h : H) :
    ∑ x : X, lmul (compressEntry c hc ℂ a x y) (f x) h = lmul a F (c y * h) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [compressEntry_zero, lmul_zero_left, Pi.zero_apply, Finset.sum_const_zero]
  | add a b ha hb =>
    simp only [compressEntry_add, lmul_add_left, Pi.add_apply, Finset.sum_add_distrib, ha, hb]
  | single s r =>
    rw [lmul_single]
    dsimp only
    by_cases hP : s⁻¹ • y ∈ X
    · set x0 : X := ⟨s⁻¹ • y, hP⟩ with hx0
      have hsx0 : s • (x0 : G ⧸ H) = y := smul_inv_smul s y
      rw [Finset.sum_eq_single x0]
      · rw [compressEntry_single, dite_eq_left hsx0, lmul_single]
        dsimp only
        have hg : s⁻¹ * (c y * h) = c x0 *
            ((⟨(c y)⁻¹ * s * c x0, section_mem c hc hsx0⟩ : H)⁻¹ * h : H) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [hg, hF]
      · intro x _ hx
        have hne : ¬ s • (x : G ⧸ H) = y := by
          intro hs
          apply hx
          apply Subtype.ext
          show (x : G ⧸ H) = s⁻¹ • y
          rw [← hs, inv_smul_smul]
        rw [compressEntry_single, dite_eq_right hne, lmul_zero_left]
        rfl
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    · rw [Finset.sum_eq_zero]
      · have hm : ((s⁻¹ * (c y * h) : G) : G ⧸ H) = s⁻¹ • y := by
          rw [mk_smul, section_mul_mk c hc]
        rw [hF0 _ (by rw [hm]; exact hP), mul_zero]
      · intro x _
        have hne : ¬ s • (x : G ⧸ H) = y := by
          intro hs
          apply hP
          rw [← hs, inv_smul_smul]
          exact x.2
        rw [compressEntry_single, dite_eq_right hne, lmul_zero_left]
        rfl

end Entries

section Compression

variable {G : Type*} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x)

theorem convolve_compress {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (P : Finset (G ⧸ H)) (u : L2 ((P × Fin n) × H)) (y : cosetProducts H S P) (i : Fin m)
    (h : H) :
    convolve (compress c hc A S P) u ((y, i), h) =
      convolve A (cosetExtend c hc P (Fin n) u) (i, c y * h) := by
  rw [convolve_eq_sum_lmul, convolve_eq_sum_lmul, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine sum_lmul_compressEntry c hc P (A i j) y (fun x t => (u : (P × Fin n) × H → ℂ) ((x, j), t))
    (fun g => (cosetExtend c hc P (Fin n) u : Fin n × G → ℂ) (j, g)) (fun x t => ?_)
    (fun g hg => cosetExtend_apply_of_not_mem c hc P (Fin n) u j g hg) h
  rw [cosetExtend_apply_of_mem c hc P (Fin n) u j _ x.2 (section_mul_mk c hc x.1 t)]
  exact congrArg (fun q => (u : (P × Fin n) × H → ℂ) q)
    (Prod.ext rfl (Subtype.ext (inv_mul_cancel_left _ _)))

theorem cosetExtend_mem_ker {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H))
    (u : L2 ((P × Fin n) × H)) (hu : convolveCLM (compress c hc A S P) u = 0) :
    convolveCLM A (cosetExtend c hc P (Fin n) u) = 0 := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  rw [convolveCLM_apply]
  by_cases hg : (g : G ⧸ H) ∈ cosetProducts H S P
  · have h2 : (i, g) = (i, c ((⟨(g : G ⧸ H), hg⟩ : cosetProducts H S P) : G ⧸ H) *
        ((⟨(c (g : G ⧸ H))⁻¹ * g, inv_section_mul_mem c hc rfl⟩ : H) : G)) := by
      simp
    rw [h2, ← convolve_compress c hc A S P, ← convolveCLM_apply, hu]
    rfl
  · rw [convolve_eq_sum_lmul, lp.coeFn_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => lmul_eq_zero_of _ _ _ fun s hs => ?_
    refine cosetExtend_apply_of_not_mem c hc P (Fin n) u j _ fun hP => hg ?_
    have h1 : s • ((s⁻¹ * g : G) : G ⧸ H) = (g : G ⧸ H) := by
      rw [← mk_smul, mul_inv_cancel_left]
    rw [← h1]
    exact mem_cosetProducts (hS i j s hs) hP

theorem convolve_compress_cosetRestrict {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n)
    (S : Finset G) (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H))
    (w : L2 (Fin n × G)) (y : cosetProducts H S P) (hy : ∀ s ∈ S, s⁻¹ • (y : G ⧸ H) ∈ P)
    (i : Fin m) (h : H) :
    convolve (compress c hc A S P) (cosetRestrict c hc P (Fin n) w) ((y, i), h) =
      convolve A w (i, c y * h) := by
  rw [convolve_compress, convolve_eq_sum_lmul, convolve_eq_sum_lmul]
  refine Finset.sum_congr rfl fun j _ => lmul_congr _ _ _ _ fun s hs => ?_
  refine cosetExtend_cosetRestrict_apply c hc P (Fin n) w j _ ?_
  rw [mk_smul, section_mul_mk c hc]
  exact hy s (hS i j s hs)

variable (H) in
def cosetInterior (S : Finset G) (P : Finset (G ⧸ H)) : Finset (G ⧸ H) :=
  (cosetProducts H S P).filter fun x => ∀ s ∈ S, s⁻¹ • x ∈ P

theorem interiorRows_injective (S : Finset G) (P : Finset (G ⧸ H)) (m : ℕ) :
    Function.Injective fun q : cosetInterior H S P × Fin m =>
      ((⟨q.1.1, (Finset.mem_filter.1 q.1.2).1⟩ : cosetProducts H S P), q.2) := by
  rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨x', hx'⟩, i'⟩ he
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rfl

theorem boundaryRows_injective (S : Finset G) (P : Finset (G ⧸ H)) (m : ℕ) :
    Function.Injective fun q : cosetBoundary H S P × Fin m =>
      ((⟨q.1.1, (Finset.mem_filter.1 q.1.2).1⟩ : cosetProducts H S P), q.2) := by
  rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨x', hx'⟩, i'⟩ he
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rfl

def interiorRestrict (S : Finset G) (P : Finset (G ⧸ H)) (m : ℕ) :
    L2 ((cosetProducts H S P × Fin m) × H) →L[ℂ] L2 ((cosetInterior H S P × Fin m) × H) :=
  coordinateRestrict _ (interiorRows_injective S P m)

def boundaryRestrict (S : Finset G) (P : Finset (G ⧸ H)) (m : ℕ) :
    L2 ((cosetProducts H S P × Fin m) × H) →L[ℂ] L2 ((cosetBoundary H S P × Fin m) × H) :=
  coordinateRestrict _ (boundaryRows_injective S P m)

theorem kernel_dimension_bounds {m n : ℕ} (S : Finset G) (P : Finset (G ⧸ H))
    (T : L2 (Fin n × G) →L[ℂ] L2 (Fin m × G)) (hT : CommutesWithRightTranslations T)
    (C : L2 ((P × Fin n) × H) →L[ℂ] L2 ((cosetProducts H S P × Fin m) × H))
    (hC : CommutesWithRightTranslations C)
    (hE1 : ∀ u, C u = 0 → T (cosetExtend c hc P (Fin n) u) = 0)
    (hE2 : ∀ w, T w = 0 → ∀ (y : cosetProducts H S P), (∀ s ∈ S, s⁻¹ • (y : G ⧸ H) ∈ P) →
      ∀ (i : Fin m) (h : H), (C (cosetRestrict c hc P (Fin n) w) :
        (cosetProducts H S P × Fin m) × H → ℂ) ((y, i), h) = 0) :
    vnDim C.ker ≤ P.card * vnDim T.ker ∧
      P.card * vnDim T.ker ≤ vnDim C.ker + m * (cosetBoundary H S P).card := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  have hTinv : ∀ (h : G) (v : L2 (Fin n × G)), v ∈ T.ker → rightTranslate h v ∈ T.ker :=
    fun h v hv => mem_ker_rightTranslate hT h hv
  have hRIC : CommutesWithRightTranslations (interiorRestrict S P m ∘L C) :=
    (coordinateRestrict_commutes _ _).comp hC
  have : CompleteSpace (interiorRestrict S P m ∘L C).ker :=
    (interiorRestrict S P m ∘L C).isClosed_ker.completeSpace_coe
  have hZinv : ∀ (h : H) (v : L2 ((P × Fin n) × H)), v ∈ (interiorRestrict S P m ∘L C).ker →
      rightTranslate h v ∈ (interiorRestrict S P m ∘L C).ker :=
    fun h v hv => mem_ker_rightTranslate hRIC h hv
  have hYZ : C.ker ≤ (interiorRestrict S P m ∘L C).ker := by
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
    rw [ContinuousLinearMap.comp_apply, hv, map_zero]
  refine ⟨?_, ?_⟩
  · refine vnDim_le_card_mul_vnDim c hc P (Fin n) T.ker T.isClosed_ker hTinv C.ker
      C.isClosed_ker fun y hy => ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    exact hE1 y hy
  · have h1 : P.card * vnDim T.ker ≤ vnDim (interiorRestrict S P m ∘L C).ker := by
      refine card_mul_vnDim_le_vnDim c hc P (Fin n) T.ker T.isClosed_ker hTinv _
        (interiorRestrict S P m ∘L C).isClosed_ker fun v => ?_
      have hw : T.ker.starProjection (cosetExtend c hc P (Fin n) v) ∈ T.ker :=
        T.ker.starProjection_apply_mem _
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw ⊢
      refine lp.ext (funext fun q => ?_)
      obtain ⟨⟨y, i⟩, h⟩ := q
      have h2 := hE2 _ hw ⟨y.1, (Finset.mem_filter.1 y.2).1⟩ (Finset.mem_filter.1 y.2).2 i h
      rw [lp.coeFn_zero, Pi.zero_apply]
      exact h2
    have hDc : CommutesWithRightTranslations
        (boundaryRestrict S P m ∘L C ∘L (interiorRestrict S P m ∘L C).ker.starProjection) :=
      (coordinateRestrict_commutes _ _).comp
        (hC.comp (starProjection_commutes _ hZinv))
    have hrn := vnDim_range_add_vnDim_ker _ hDc
    have hrange : vnDim (boundaryRestrict S P m ∘L C ∘L
        (interiorRestrict S P m ∘L C).ker.starProjection).range ≤
          ((cosetBoundary H S P).card * m : ℕ) := by
      have h2 := vnDim_mono (le_top : (boundaryRestrict S P m ∘L C ∘L
        (interiorRestrict S P m ∘L C).ker.starProjection).range ≤ ⊤)
      rw [vnDim_top, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h2
      exact h2
    have hker : (boundaryRestrict S P m ∘L C ∘L
        (interiorRestrict S P m ∘L C).ker.starProjection).ker ≤
          (interiorRestrict S P m ∘L C).kerᗮ ⊔ C.ker := by
      intro v hv
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
      have hv' : v = (v - (interiorRestrict S P m ∘L C).ker.starProjection v) +
          (interiorRestrict S P m ∘L C).ker.starProjection v := by abel
      rw [hv']
      refine Submodule.add_mem_sup
        ((interiorRestrict S P m ∘L C).ker.sub_starProjection_mem_orthogonal v) ?_
      have hz : (interiorRestrict S P m ∘L C).ker.starProjection v ∈
          (interiorRestrict S P m ∘L C).ker := Submodule.starProjection_apply_mem _ v
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz ⊢
      refine lp.ext (funext fun q => ?_)
      obtain ⟨⟨y, i⟩, h⟩ := q
      rw [lp.coeFn_zero, Pi.zero_apply]
      by_cases hy : ∀ s ∈ S, s⁻¹ • (y : G ⧸ H) ∈ P
      · have hyI : (y : G ⧸ H) ∈ cosetInterior H S P := Finset.mem_filter.2 ⟨y.2, hy⟩
        have h3 := congrArg (fun w : L2 ((cosetInterior H S P × Fin m) × H) =>
          (w : (cosetInterior H S P × Fin m) × H → ℂ) ((⟨(y : G ⧸ H), hyI⟩, i), h)) hz
        simp only [lp.coeFn_zero, Pi.zero_apply] at h3
        exact h3
      · have hyB : (y : G ⧸ H) ∈ cosetBoundary H S P := Finset.mem_filter.2 ⟨y.2, hy⟩
        have h3 := congrArg (fun w : L2 ((cosetBoundary H S P × Fin m) × H) =>
          (w : (cosetBoundary H S P × Fin m) × H → ℂ) ((⟨(y : G ⧸ H), hyB⟩, i), h)) hv
        simp only [lp.coeFn_zero, Pi.zero_apply] at h3
        exact h3
    have h4 := vnDim_mono hker
    rw [vnDim_sup (Submodule.orthogonal_le hYZ)] at h4
    have h5 := vnDim_orthogonal (interiorRestrict S P m ∘L C).ker
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul] at hrn h5
    rw [Nat.cast_mul] at hrange
    linarith

theorem compress_rank_bounds {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H)) :
    vnDim (convolveCLM (compress c hc A S P)).ker ≤
        P.card * vnDim (convolveCLM A).ker ∧
      P.card * vnDim (convolveCLM A).ker ≤
        vnDim (convolveCLM (compress c hc A S P)).ker + m * (cosetBoundary H S P).card := by
  refine kernel_dimension_bounds c hc S P (convolveCLM A) (convolveCLM_commutes A)
    (convolveCLM (compress c hc A S P)) (convolveCLM_commutes _)
    (fun u hu => cosetExtend_mem_ker c hc A S hS P u hu) fun w hw y hy i h => ?_
  rw [convolveCLM_apply, convolve_compress_cosetRestrict c hc A S hS P w y hy,
    ← convolveCLM_apply, hw]
  rfl

theorem compress_vnRank_bounds {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H)) :
    (P.card : ℝ) * vnRank A ≤ vnRank (compress c hc A S P) ∧
      vnRank (compress c hc A S P) ≤ P.card * vnRank A + m * (cosetBoundary H S P).card := by
  obtain ⟨h1, h2⟩ := compress_rank_bounds c hc A S hS P
  have hA := vnRank_add_vnDim_ker A
  have hC : vnRank (compress c hc A S P) +
      vnDim (convolveCLM (compress c hc A S P)).ker = P.card * n := by
    rw [vnRank_eq_vnDim, opRange_eq_range,
      vnDim_range_add_vnDim_ker _ (convolveCLM_commutes _), Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  have hA' : (P.card : ℝ) * vnRank A = P.card * n - P.card * vnDim (convolveCLM A).ker := by
    rw [← hA]
    ring
  constructor <;> linarith

theorem coamenable_compress_bounds {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) (P : Finset (G ⧸ H)) (hP : P.Nonempty) :
    0 ≤ vnRank (compress c hc A S P) / P.card - vnRank A ∧
      vnRank (compress c hc A S P) / P.card - vnRank A ≤
        m * (cosetBoundary H S P).card / P.card := by
  obtain ⟨h1, h2⟩ := compress_vnRank_bounds c hc A S hS P
  have hp : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  constructor
  · rw [sub_nonneg, le_div_iff₀ hp]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

end Compression

end B0194
