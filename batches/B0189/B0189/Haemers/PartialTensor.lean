module

public import B0189.Haemers.PartialResolution
public import B0189.Spectrum.PowerProduct

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open TensorProduct
open scoped InnerProductSpace

variable {G H G' H' : Graph} {r s : ℝ}

theorem HasPartialResolution.tensor (h : HasPartialResolution G H r)
    (h' : HasPartialResolution G' H' s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    HasPartialResolution (strongProduct G G') (strongProduct H H') (r * s) := by
  obtain ⟨A, _, τ, P, ⟨hp, ho, hf⟩, ht⟩ := h
  obtain ⟨B, _, σ, Q, ⟨hq, hu, hg⟩, hv⟩ := h'
  let φ := tensorTracialFunctional τ σ
  let T := Set.range φ.rightRep
  let ω := commutantState T φ.cyclicVector φ.inner_cyclicVector_self
    (fun X hX Y hY => φ.inner_cyclicVector_mul_comm hX hY)
  let e := productEquiv G G'
  let f := productEquiv H H'
  let D := fun i y => P (e i).1 (f y).1 ⊗ₜ[ℂ] Q (e i).2 (f y).2
  let E : Fin (strongProduct G G').n → Fin (strongProduct H H').n →
      StarSubalgebra.centralizer ℂ T := fun i y =>
    ⟨φ.leftRep (D i y), φ.leftRep_mem_centralizer _⟩
  have he (i j y z) (hz : D i y * D j z = 0) : E i y * E j z = 0 := by
    apply Subtype.ext
    change φ.leftRep (D i y) * φ.leftRep (D j z) = 0
    rw [← φ.leftRep_mul, hz, φ.leftRep_zero]
  refine ⟨_, inferInstance, ω, E, ⟨fun i y => ?_, fun i y z hyz => he _ _ _ _ ?_,
    fun i j y z hij hyz => he _ _ _ _ ?_⟩, fun i => ?_⟩
  · have hd : IsStarProjection (D i y) := by
      unfold D
      exact ⟨by rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul,
        (hp _ _).isIdempotentElem.eq, (hq _ _).isIdempotentElem.eq],
        by rw [IsSelfAdjoint, star_tmul, (hp _ _).isSelfAdjoint.star_eq,
          (hq _ _).isSelfAdjoint.star_eq]⟩
    have hc := φ.isStarProjection_leftRep hd
    exact ⟨Subtype.ext hc.isIdempotentElem.eq, Subtype.ext hc.isSelfAdjoint.star_eq⟩
  · unfold D
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    by_cases h₁ : (f y).1 = (f z).1
    · have h₂ : (f y).2 ≠ (f z).2 := fun hh => hyz (f.injective (Prod.ext h₁ hh))
      rw [hu _ _ _ h₂, tmul_zero]
    · rw [ho _ _ _ h₁, zero_tmul]
  · unfold D
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    change ¬ (G.rel (e i).1 (e j).1 ∧ G'.rel (e i).2 (e j).2) at hij
    change H.rel (f y).1 (f z).1 ∧ H'.rel (f y).2 (f z).2 at hyz
    by_cases h₁ : G.rel (e i).1 (e j).1
    · rw [hg _ _ _ _ (fun h₂ => hij ⟨h₁, h₂⟩) hyz.2, tmul_zero]
    · rw [hf _ _ _ _ h₁ hyz.1, zero_tmul]
  · let a := fun y => (τ.toLinearMap (P (e i).1 y)).re
    let b := fun z => (σ.toLinearMap (Q (e i).2 z)).re
    have ht' (y) : (ω.toLinearMap (E i y)).re = a (f y).1 * b (f y).2 := by
      change (⟪φ.cyclicVector, φ.leftRep (D i y) φ.cyclicVector⟫_ℂ).re = _
      rw [φ.inner_cyclicVector_leftRep]
      change (tensorFunctional τ σ (P (e i).1 (f y).1 ⊗ₜ[ℂ] Q (e i).2 (f y).2)).re = _
      rw [tensorFunctional_tmul, τ.apply_eq_re (hp _ _), σ.apply_eq_re (hq _ _),
        ← Complex.ofReal_mul, Complex.ofReal_re]
    refine le_trans (mul_le_mul (ht (e i).1) (hv (e i).2) hs (hr.trans (ht _))) ?_
    simp only [ht']
    rw [f.sum_comp (fun y => a y.1 * b y.2), Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem HasPartialResolution.comp_classical (h : HasPartialResolution G H r)
    (hf : ClassicalCohomomorphism G' G) : HasPartialResolution G' H r := by
  obtain ⟨A, _, τ, P, ⟨hp, ho, hg⟩, ht⟩ := h
  obtain ⟨f, hf⟩ := hf
  exact ⟨A, inferInstance, τ, fun i => P (f i), ⟨fun i => hp _, fun i => ho _,
    fun i j y z hij => hg _ _ _ _ (hf i j hij)⟩, fun i => ht _⟩

theorem partialResolution_id (G : Graph) : HasPartialResolution G G 1 := by
  refine ⟨ℂ, inferInstance, scalarState, fun i y => if i = y then 1 else 0,
    ⟨fun i y => ?_, fun i y z hyz => ?_, fun i j y z hij hyz => ?_⟩, fun i => ?_⟩
  · by_cases h : i = y <;> simp [h]
  · by_cases h : i = y
    · subst y
      simp [hyz]
    · simp [h]
  · by_cases h : i = y
    · subst y
      simp [show j ≠ z from fun he => hij (he.symm ▸ hyz)]
    · simp [h]
  · simp [← Complex.re_sum, ← map_sum, scalarState.map_one]

theorem HasPartialResolution.power (h : HasPartialResolution G H r) (hr : 0 ≤ r) (k : ℕ) :
    HasPartialResolution (strongPower G k) (strongPower H k) (r ^ k) := by
  induction k with
  | zero =>
    rw [strongPower, strongPower, pow_zero]
    exact partialResolution_id _
  | succ k ih =>
    rw [strongPower, strongPower, pow_succ]
    exact ih.tensor h (pow_nonneg hr k) hr

end B0189

end
