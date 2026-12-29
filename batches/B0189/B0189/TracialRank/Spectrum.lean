module

public import B0189.Matching.Ranks
public import B0189.TracialRank.Monotone
public import B0189.TracialRank.Tensor

@[expose] public section

noncomputable section

namespace B0189

open Statements TensorProduct
open scoped ComplexOrder InnerProductSpace

namespace TracialFunctional

variable {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
  (φ : TracialFunctional D)

theorem leftRep_zero : φ.leftRep 0 = 0 :=
  φ.ext_coe fun c => by
    rw [leftRep_coe, zero_mul, map_zero, UniformSpace.Completion.coe_zero, zero_apply]

theorem isStarProjection_leftRep {p : D} (hp : IsStarProjection p) :
    IsStarProjection (φ.leftRep p) :=
  ⟨by rw [IsIdempotentElem, ← leftRep_mul, hp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, ← leftRep_star, hp.isSelfAdjoint.star_eq]⟩

end TracialFunctional

theorem exists_commutant_representation {ι : Type} {R : ι → ι → Prop} {c : ℝ}
    (hc : c ∈ relationTracialValues R) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : Set (H →L[ℂ] H)) (ξ : H) (E : ι → H →L[ℂ] H), ⟪ξ, ξ⟫_ℂ = 1 ∧
      (∀ T ∈ StarSubalgebra.centralizer ℂ S, ∀ U ∈ StarSubalgebra.centralizer ℂ S,
        ⟪ξ, (T * U) ξ⟫_ℂ = ⟪ξ, (U * T) ξ⟫_ℂ) ∧
      (∀ v, E v ∈ StarSubalgebra.centralizer ℂ S) ∧ (∀ v, IsStarProjection (E v)) ∧
      (∀ v w, ¬ R v w → E v * E w = 0) ∧ ∀ v, (⟪ξ, E v ξ⟫_ℂ).re = c⁻¹ := by
  obtain ⟨-, A, _, τ, P, hP, hR⟩ := hc
  let φ := τ.toTracialFunctional
  refine ⟨φ.GNS, inferInstance, inferInstance, inferInstance, Set.range φ.rightRep,
    φ.cyclicVector, fun v => φ.leftRep (P v), φ.inner_cyclicVector_self,
    fun T hT U hU => φ.inner_cyclicVector_mul_comm hT hU,
    fun v => φ.leftRep_mem_centralizer _, fun v => φ.isStarProjection_leftRep (hP v).1,
    fun v w h => by rw [← φ.leftRep_mul, hR v w h, φ.leftRep_zero], fun v => ?_⟩
  rw [φ.inner_cyclicVector_leftRep]
  change (τ.toLinearMap (P v)).re = c⁻¹
  rw [(hP v).2, Complex.ofReal_re]

theorem mul_mem_relationTracialValues_prod (G H : Graph) {a b : ℝ}
    (ha : a ∈ tracialValues G) (hb : b ∈ tracialValues H) :
    a * b ∈ relationTracialValues
      (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2) := by
  classical
  obtain ⟨ha0, A, _, τ, P, hP, hG⟩ := ha
  obtain ⟨hb0, B, _, σ, Q, hQ, hH⟩ := hb
  let φ := tensorTracialFunctional τ σ
  have hproj : ∀ x : Fin G.n × Fin H.n, IsStarProjection (P x.1 ⊗ₜ[ℂ] Q x.2) := fun x =>
    ⟨by rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul,
        (hP x.1).1.isIdempotentElem.eq, (hQ x.2).1.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, star_tmul, (hP x.1).1.isSelfAdjoint.star_eq,
        (hQ x.2).1.isSelfAdjoint.star_eq]⟩
  have key := inv_mem_relationTracialValues_of_centralizer (Set.range φ.rightRep)
    φ.cyclicVector φ.inner_cyclicVector_self
    (fun T hT U hU => φ.inner_cyclicVector_mul_comm hT hU)
    (R := fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2)
    (fun x => φ.leftRep (P x.1 ⊗ₜ[ℂ] Q x.2)) (fun x => φ.leftRep_mem_centralizer _)
    (fun x => φ.isStarProjection_leftRep (hproj x))
    (fun x y h => by
      rw [← φ.leftRep_mul, Algebra.TensorProduct.tmul_mul_tmul]
      by_cases h1 : G.rel x.1 y.1
      · rw [hH x.2 y.2 fun h2 => h ⟨h1, h2⟩, tmul_zero, φ.leftRep_zero]
      · rw [hG x.1 y.1 h1, zero_tmul, φ.leftRep_zero])
    (t := (a * b)⁻¹) (inv_pos.2 (mul_pos ha0 hb0)) (fun x => by
      rw [φ.inner_cyclicVector_leftRep]
      change (a * b)⁻¹ ≤ (tensorFunctional τ σ (P x.1 ⊗ₜ[ℂ] Q x.2)).re
      rw [tensorFunctional_tmul, (hP x.1).2, (hQ x.2).2, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_inv])
  rwa [inv_inv] at key

theorem le_of_mem_relationTracialValues_sumRel (G H : Graph) {c : ℝ}
    (hc : c ∈ relationTracialValues (sumRel G H)) :
    complementTracialRank G + complementTracialRank H ≤ c := by
  classical
  have hc0 := hc.1
  by_cases hG : G.n = 0
  · rw [complementTracialRank_of_isEmpty G hG, zero_add]
    obtain ⟨-, A, _, τ, R, hR, hRo⟩ := hc
    exact csInf_le (tracialValues_bddBelow H) ⟨hc0, A, inferInstance, τ,
      fun w => R (Sum.inr w), fun w => hR _, fun w w' h => hRo _ _ h⟩
  by_cases hH : H.n = 0
  · rw [complementTracialRank_of_isEmpty H hH, add_zero]
    obtain ⟨-, A, _, τ, R, hR, hRo⟩ := hc
    exact csInf_le (tracialValues_bddBelow G) ⟨hc0, A, inferInstance, τ,
      fun v => R (Sum.inl v), fun v => hR _, fun v v' h => hRo _ _ h⟩
  obtain ⟨K, _, _, _, S, ξ, E, hξ, htr, hES, hEp, hEo, hEv⟩ :=
    exists_commutant_representation hc
  let QG : Fin G.n → K →L[ℂ] K := fun v => E (Sum.inl v)
  let QH : Fin H.n → K →L[ℂ] K := fun w => E (Sum.inr w)
  have hpG := starProjection_rangeSupClosure_mem QG (S := S) fun v => hES _
  have hpH := starProjection_rangeSupClosure_mem QH (S := S) fun w => hES _
  have hcinv : 0 < c⁻¹ := inv_pos.2 hc0
  have hposG : 0 < (⟪ξ, (rangeSupClosure QG).starProjection ξ⟫_ℂ).re := by
    refine lt_of_lt_of_le ?_ (re_le_re_of_centralizer S ξ hξ htr hpG (hES (Sum.inl ⟨0, by omega⟩))
      isStarProjection_starProjection (hEp _)
      (starProjection_rangeSupClosure_mul QG ⟨0, by omega⟩))
    rw [hEv]
    exact hcinv
  have hposH : 0 < (⟪ξ, (rangeSupClosure QH).starProjection ξ⟫_ℂ).re := by
    refine lt_of_lt_of_le ?_ (re_le_re_of_centralizer S ξ hξ htr hpH (hES (Sum.inr ⟨0, by omega⟩))
      isStarProjection_starProjection (hEp _)
      (starProjection_rangeSupClosure_mul QH ⟨0, by omega⟩))
    rw [hEv]
    exact hcinv
  have h1 := div_mem_relationTracialValues_of_corner (rangeSupClosure QG) S ξ hξ htr hpG hposG
    QG (fun v => hES _) (fun v => hEp _) (starProjection_rangeSupClosure_mul QG)
    (R := G.rel) (fun v w h => hEo _ _ h) hcinv fun v => (hEv _).ge
  have h2 := div_mem_relationTracialValues_of_corner (rangeSupClosure QH) S ξ hξ htr hpH hposH
    QH (fun w => hES _) (fun w => hEp _) (starProjection_rangeSupClosure_mul QH)
    (R := H.rel) (fun v w h => hEo _ _ h) hcinv fun w => (hEv _).ge
  have hG' := csInf_le relationTracialValues_bddBelow h1
  have hH' := csInf_le relationTracialValues_bddBelow h2
  rw [div_inv_eq_mul] at hG' hH'
  have hsum := re_add_le_one_of_centralizer S ξ hξ htr hpG hpH
    isStarProjection_starProjection
    isStarProjection_starProjection
    (starProjection_mul_eq_zero_of_isOrtho (rangeSupClosure_isOrtho QG
      (fun v => (hEp _).isSelfAdjoint) fun v w => hEo _ _ fun h => h))
  change sInf (relationTracialValues G.rel) + sInf (relationTracialValues H.rel) ≤ c
  nlinarith

theorem le_of_mem_relationTracialValues_prod (G H : Graph) {c : ℝ}
    (hc : c ∈ relationTracialValues
      (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2)) :
    complementTracialRank G * complementTracialRank H ≤ c := by
  classical
  have hc0 := hc.1
  by_cases hG : G.n = 0
  · rw [complementTracialRank_of_isEmpty G hG, zero_mul]
    exact hc0.le
  by_cases hH : H.n = 0
  · rw [complementTracialRank_of_isEmpty H hH, mul_zero]
    exact hc0.le
  have : Nonempty (Fin H.n) := ⟨⟨0, by omega⟩⟩
  have hH1 : 1 ≤ complementTracialRank H :=
    le_csInf (tracialValues_nonempty H) fun x hx => one_le_of_mem_relationTracialValues hx
  obtain ⟨K, _, _, _, S, ξ, E, hξ, htr, hES, hEp, hEo, hEv⟩ :=
    exists_commutant_representation hc
  let Qv : Fin G.n → Fin H.n → K →L[ℂ] K := fun v w => E (v, w)
  let p : Fin G.n → K →L[ℂ] K := fun v => (rangeSupClosure (Qv v)).starProjection
  have hpS : ∀ v, p v ∈ StarSubalgebra.centralizer ℂ S :=
    fun v => starProjection_rangeSupClosure_mem (Qv v) fun w => hES _
  have hcinv : 0 < c⁻¹ := inv_pos.2 hc0
  have hpos : ∀ v, 0 < (⟪ξ, p v ξ⟫_ℂ).re := fun v => by
    refine lt_of_lt_of_le ?_ (re_le_re_of_centralizer S ξ hξ htr (hpS v) (hES (v, ⟨0, by omega⟩))
      isStarProjection_starProjection (hEp _)
      (starProjection_rangeSupClosure_mul (Qv v) ⟨0, by omega⟩))
    rw [hEv]
    exact hcinv
  have hbound : ∀ v, complementTracialRank H / c ≤ (⟪ξ, p v ξ⟫_ℂ).re := fun v => by
    have h1 := div_mem_relationTracialValues_of_corner (rangeSupClosure (Qv v)) S ξ hξ htr
      (hpS v) (hpos v) (Qv v) (fun w => hES _) (fun w => hEp _)
      (starProjection_rangeSupClosure_mul (Qv v)) (R := H.rel)
      (fun w w' h => hEo _ _ fun h' => h h'.2) hcinv fun w => (hEv _).ge
    have h2 := csInf_le relationTracialValues_bddBelow h1
    rw [div_inv_eq_mul] at h2
    rw [div_le_iff₀ hc0]
    exact h2
  have hHpos : 0 < complementTracialRank H := by linarith
  have h3 := inv_mem_relationTracialValues_of_centralizer S ξ hξ htr p hpS
    (fun v => isStarProjection_starProjection) (R := G.rel)
    (fun v v' h => starProjection_mul_eq_zero_of_isOrtho (rangeSupClosure_isOrtho (Qv v)
      (fun w => (hEp _).isSelfAdjoint) fun w w' => hEo _ _ fun h' => h h'.1))
    (div_pos hHpos hc0) hbound
  have h4 := csInf_le relationTracialValues_bddBelow h3
  rw [inv_div] at h4
  change sInf (relationTracialValues G.rel) * complementTracialRank H ≤ c
  calc sInf (relationTracialValues G.rel) * complementTracialRank H
      ≤ c / complementTracialRank H * complementTracialRank H :=
        mul_le_mul_of_nonneg_right h4 hHpos.le
    _ = c := div_mul_cancel₀ c hHpos.ne'

theorem complementTracialRank_disjointUnion (G H : Graph) :
    complementTracialRank (disjointUnion G H) =
      complementTracialRank G + complementTracialRank H := by
  have hne := tracialValues_nonempty (disjointUnion G H)
  rw [tracialValues_disjointUnion] at hne
  change sInf (tracialValues (disjointUnion G H)) =
    sInf (tracialValues G) + sInf (tracialValues H)
  rw [tracialValues_disjointUnion]
  exact le_antisymm
    (csInf_le_add (tracialValues_nonempty G) (tracialValues_nonempty H)
      relationTracialValues_bddBelow fun a ha b hb =>
        add_mem_relationTracialValues_sumRel G H ha hb)
    (le_csInf hne fun c hc => le_of_mem_relationTracialValues_sumRel G H hc)

theorem complementTracialRank_strongProduct (G H : Graph) :
    complementTracialRank (strongProduct G H) =
      complementTracialRank G * complementTracialRank H := by
  have hne := tracialValues_nonempty (strongProduct G H)
  rw [tracialValues_strongProduct] at hne
  change sInf (tracialValues (strongProduct G H)) =
    sInf (tracialValues G) * sInf (tracialValues H)
  rw [tracialValues_strongProduct]
  exact le_antisymm
    (csInf_le_mul (tracialValues_nonempty G) (tracialValues_nonempty H)
      relationTracialValues_bddBelow (fun _ ha => relationTracialValues_nonneg ha)
      (fun _ hb => relationTracialValues_nonneg hb)
      fun a ha b hb => mul_mem_relationTracialValues_prod G H ha hb)
    (le_csInf hne fun c hc => le_of_mem_relationTracialValues_prod G H hc)

theorem complementTracialRank_mem_asymptoticSpectrum :
    complementTracialRank ∈ asymptoticSpectrum EntanglementAssisted := by
  rw [asymptoticSpectrum, Set.mem_ofPred_eq]
  exact ⟨complementTracialRank_edgeless_one, complementTracialRank_disjointUnion,
    complementTracialRank_strongProduct, fun G H h =>
      complementTracialRank_le_of_subspaceCohomomorphism
        (subspaceCohomomorphism_of_entanglementAssisted h)⟩

theorem complementTracialRankSpectrum : ComplementTracialRankSpectrum :=
  complementTracialRank_mem_asymptoticSpectrum

end B0189

end
