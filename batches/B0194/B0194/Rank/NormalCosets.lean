module

public import B0194.Rank.CompressedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace
open scoped Classical

universe u

variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x) (P : Finset (G ⧸ H)) {ι : Type u}

theorem coset_mk_mul_left (h : H) (g : G) :
    (((h : G) * g : G) : G ⧸ H) = (g : G ⧸ H) := by
  change QuotientGroup.mk' H ((h : G) * g) = QuotientGroup.mk' H g
  have he : QuotientGroup.mk' H (h : G) = 1 := by
    simp
  rw [map_mul, he, one_mul]

theorem cosetRestrict_mem_section (X : InvariantSubspace ι H) {x : L2 (ι × G)}
    (hx : x ∈ (induced H.subtype_injective X).1) :
    cosetRestrict c hc P ι x ∈ (cosetSection c hc P (induced H.subtype_injective X)).1 := by
  intro g
  by_cases hg : (g : G ⧸ H) ∈ P
  · have he : homRestrict H.subtype_injective ι (rightTranslate g
        (cosetExtend c hc P ι (cosetRestrict c hc P ι x))) =
        homRestrict H.subtype_injective ι (rightTranslate g x) := by
      refine lp.ext (funext fun ⟨i, h⟩ => ?_)
      exact cosetExtend_cosetRestrict_apply c hc P ι x i ((h : G) * g)
        (by rwa [coset_mk_mul_left])
    change homRestrict H.subtype_injective ι (rightTranslate g
      (cosetExtend c hc P ι (cosetRestrict c hc P ι x))) ∈ X.1
    rw [he]
    exact hx g
  · have he : homRestrict H.subtype_injective ι (rightTranslate g
        (cosetExtend c hc P ι (cosetRestrict c hc P ι x))) = 0 := by
      refine lp.ext (funext fun ⟨i, h⟩ => ?_)
      exact cosetExtend_apply_of_not_mem c hc P ι _ i ((h : G) * g)
        (by rwa [coset_mk_mul_left])
    change homRestrict H.subtype_injective ι (rightTranslate g
      (cosetExtend c hc P ι (cosetRestrict c hc P ι x))) ∈ X.1
    rw [he]
    exact X.1.zero_mem

variable [Fintype ι]

theorem dim_cosetSection_induced (X : InvariantSubspace ι H) :
    dim (cosetSection c hc P (induced H.subtype_injective X)) = P.card * dim X := by
  let W := induced H.subtype_injective X
  have : CompleteSpace W.1 := W.2.1.completeSpace_coe
  have he : dim W = dim X := dim_induced _ _
  rw [← he]
  exact le_antisymm (dim_cosetSection_le c hc P W)
    (card_mul_vnDim_le_vnDim c hc P ι W.1 W.2.1 W.2.2 _ (cosetSection c hc P W).2.1
      fun _ => cosetRestrict_mem_section c hc P X (W.1.starProjection_apply_mem _))

omit [H.Normal] in
theorem selection_semilinear {κ : Type u} [Fintype κ] {e : H ≃* H}
    {X : InvariantSubspace ι H} {Y : InvariantSubspace κ H}
    (T : L2 (ι × H) →L[ℂ] L2 (κ × H))
    (ht : ∀ h x, T (rightTranslate h x) = rightTranslate (e h) (T x))
    (hf : ∀ j, (Function.support (T (lp.single 2 (j, 1) 1) : κ × H → ℂ)).Finite)
    (hm : ∀ x ∈ X.1, T x ∈ Y.1) (t : ℝ) :
    ∀ x ∈ (selection X t).1, T x ∈ (selection Y t).1 := by
  let f := e.toMonoidHom
  have hi : Function.Injective f := e.injective
  let S := T.comp (homRestrict hi ι)
  have hs : CommutesWithRightTranslations S := by
    intro k x
    obtain ⟨h, rfl⟩ := e.surjective k
    change T (homRestrict hi ι (rightTranslate (f h) x)) = _
    rw [homRestrict_rightTranslate, ht]
    rfl
  have hc' (j) : (Function.support (S (lp.single 2 (j, 1) 1) : κ × H → ℂ)).Finite := by
    unfold S
    have he {inst : DecidableEq (ι × H)} :
        homRestrict hi ι (lp.single 2 (j, 1) 1) = lp.single 2 (j, 1) 1 := by
      have h : homExtend hi ι (lp.single 2 (j, 1) 1) = lp.single 2 (j, 1) 1 := by
        rw [homExtend, l2Extend_single]
        simp only [map_one]
      rw [← h, homRestrict_homExtend, h]
    rw [ContinuousLinearMap.comp_apply, he]
    exact hf j
  obtain ⟨A, ha⟩ := exists_convolution_of_finite_columns S hs hc'
  have hh : ∀ z ∈ (induced hi X).1, convolveCLM A z ∈ Y.1 := by
    rw [← ha]
    exact fun _ hz => hm _ (homRestrict_mem_of_mem_induced hi X hz)
  have hv := matrix_selection A (W := induced hi X) (V := Y) hh t
  rw [← ha, selection_equiv e] at hv
  intro x hx
  have hh' := hv _ (homExtend_mem_induced hi _ hx)
  unfold S at hh'
  rwa [ContinuousLinearMap.comp_apply, homRestrict_homExtend] at hh'

theorem selection_cosetSection_le (W : InvariantSubspace ι H) (t : ℝ) :
    selection (cosetSection c hc P (induced H.subtype_injective W)) t ≤
      cosetSection c hc P (induced H.subtype_injective (selection W t)) := by
  let X := cosetSection c hc P (induced H.subtype_injective W)
  intro x hx g
  let T := (homRestrict H.subtype_injective ι).comp
    ((rightTranslate g).toContinuousLinearEquiv.toContinuousLinearMap.comp (cosetExtend c hc P ι))
  have he (y) : T y =
      homRestrict H.subtype_injective ι (rightTranslate g (cosetExtend c hc P ι y)) := rfl
  refine selection_semilinear (e := normalConjugation H g) (X := X) (Y := W) T ?_ ?_
    (fun _ hy => hy g) t x hx
  · intro h y
    rw [he, he, cosetExtend_rightTranslate, ← homRestrict_rightTranslate,
      rightTranslate_rightTranslate, rightTranslate_rightTranslate]
    rw [show H.subtype (normalConjugation H g h) * g = g * h from
      inv_mul_cancel_right (g * (h : G)) g]
  · intro j
    have hs {inst : DecidableEq ((P × ι) × H)} :
        cosetExtend c hc P ι (lp.single 2 (j, 1) 1) = lp.single 2 (j.2, c j.1) 1 := by
      rw [cosetExtend, l2Extend_single]
      simp [cosetEmbedding]
    rw [he, hs, rightTranslate_single]
    have h : (Function.support (lp.single 2 (j.2, c j.1 * g⁻¹) (1 : ℂ) : ι × G → ℂ)).Finite := by
      refine (Set.finite_singleton (j.2, c j.1 * g⁻¹)).subset fun p hp => ?_
      by_contra hn
      exact hp (lp.single_apply_ne _ _ _ (show p ≠ (j.2, c j.1 * g⁻¹) from hn))
    exact h.preimage (homEmbedding_injective H.subtype_injective ι).injOn

theorem cosetRestrict_mem_selection (W : InvariantSubspace ι H) (t : ℝ) (g : G) :
    ∀ x ∈ (selection W t).1, cosetRestrict c hc P ι
      (rightTranslate g (homExtend H.subtype_injective ι x)) ∈
        (selection (cosetSection c hc P (induced H.subtype_injective W)) t).1 := by
  let T := (cosetRestrict c hc P ι).comp
    ((rightTranslate g).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (homExtend H.subtype_injective ι))
  have he (y) : T y =
      cosetRestrict c hc P ι (rightTranslate g (homExtend H.subtype_injective ι y)) := rfl
  refine selection_semilinear (e := normalConjugation H g) (X := W)
    (Y := cosetSection c hc P (induced H.subtype_injective W)) T ?_ ?_ ?_ t
  · intro h y
    rw [he, he, homExtend_rightTranslate, ← cosetRestrict_translate,
      rightTranslate_rightTranslate, rightTranslate_rightTranslate]
    rw [show (normalConjugation H g h : G) * g = g * h from
      inv_mul_cancel_right (g * (h : G)) g]
    rfl
  · intro j
    have hs {inst : DecidableEq (ι × H)} :
        homExtend H.subtype_injective ι (lp.single 2 (j, 1) 1) = lp.single 2 (j, (1 : G)) 1 := by
      rw [homExtend, l2Extend_single]
      simp only [map_one]
    rw [he, hs, rightTranslate_single]
    have h : (Function.support (lp.single 2 (j, (1 : G) * g⁻¹) (1 : ℂ) : ι × G → ℂ)).Finite := by
      refine (Set.finite_singleton (j, 1 * g⁻¹)).subset fun p hp => ?_
      by_contra hn
      exact hp (lp.single_apply_ne _ _ _ (show p ≠ (j, 1 * g⁻¹) from hn))
    exact h.preimage (cosetEmbedding_injective c hc P ι).injOn
  · intro x hx
    exact cosetRestrict_mem_section c hc P W
      ((induced H.subtype_injective W).2.2 g _ (homExtend_mem_induced _ W hx))

theorem selection_cosetSection (W : InvariantSubspace ι H) (t : ℝ) :
    selection (cosetSection c hc P (induced H.subtype_injective W)) t =
      cosetSection c hc P (induced H.subtype_injective (selection W t)) := by
  refine le_antisymm (selection_cosetSection_le c hc P W t) ?_
  intro x hx
  let y := cosetExtend c hc P ι x
  let z (a : P) := homRestrict H.subtype_injective ι (rightTranslate (c a) y)
  let f (a : P) := cosetRestrict c hc P ι
    (rightTranslate (c a)⁻¹ (homExtend H.subtype_injective ι (z a)))
  have he : x = ∑ a, f a := by
    refine lp.ext (funext fun ⟨⟨b, i⟩, h⟩ => ?_)
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single b]
    · let k := normalConjugation H (c b) h
      change (x : (P × ι) × H → ℂ) ((b, i), h) =
        (homExtend H.subtype_injective ι (z b) : ι × G → ℂ) (i, H.subtype k)
      rw [homExtend_apply_self]
      change _ = (y : ι × G → ℂ) (i, c b * (h : G) * (c b)⁻¹ * c b)
      rw [inv_mul_cancel_right]
      exact (l2Extend_apply_self _ (cosetEmbedding_injective c hc P ι) x ((b, i), h)).symm
    · intro a _ ha
      change (homExtend H.subtype_injective ι (z a) : ι × G → ℂ)
        (i, c b * (h : G) * (c a)⁻¹) = 0
      apply homExtend_apply_of_not_mem
      rintro ⟨k, hk⟩
      have h' : (k : G) * c a = c b * h := by
        rw [show (k : G) = _ from hk, inv_mul_cancel_right]
      apply ha
      apply Subtype.ext
      rw [← hc a, ← coset_mk_mul_left k (c a), h', section_mul_mk c hc]
    · exact fun h' => (h' (Finset.mem_univ _)).elim
  refine he.symm ▸ Submodule.sum_mem _ (fun a _ => ?_)
  exact cosetRestrict_mem_selection c hc P W t (c a)⁻¹ (z a) (hx (c a))

end B0194
