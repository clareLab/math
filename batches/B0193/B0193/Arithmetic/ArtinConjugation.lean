module

public import B0193.Arithmetic.ArtinNorm

public section

open NumberField
open scoped Pointwise nonZeroDivisors

namespace B0193

theorem artin_conjugation : Statements.ArtinConjugation := by
  intro p hp K Ω _ _ _ _ _ E _ _
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  intro e he σ
  let a := E.fixingSubgroupEquiv
  let t := MulSemiringAction.toRingEquiv (E ≃ₐ[K] E) (𝓞 E) (σ.restrictNormal E)
  let r := (a.symm.trans ((MulAut.conjNormal σ).trans a)).toMonoidHom
  have hr (g : Ω ≃ₐ[E] Ω) (x : Ω) : r g (σ x) = σ (g x) := by
    change σ (g (σ.symm (σ x))) = σ (g x)
    rw [σ.symm_apply_apply]
  refine primary_artin_transport he e (ClassGroup.mulEquiv t).toMonoidHom σ.toRingEquiv r hr ?_
  intro P hP g hg v hv c hc
  obtain ⟨hw, _, hσ⟩ := frobenius_conjugation K Ω E P σ g hg
  have hm : (σ • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact hP.comap_bijective _ (MulSemiringAction.toRingEquiv _ _ σ⁻¹).bijective
  let w : (Ideal (𝓞 E))⁰ := ⟨v.val.map t, mem_nonZeroDivisors_iff_ne_zero.mpr
    ((Ideal.map_eq_bot_iff_of_injective t.injective).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp v.property))⟩
  have hw' : w.val = (σ • P).comap (integerEmbedding E Ω) := by
    rw [hw, ← hv]
    rfl
  have hn : ClassGroup.mulEquiv t (ClassGroup.mk0 v ^ c) = ClassGroup.mk0 w ^ c := by
    rw [map_pow, ClassGroup.mulEquiv_mk0]
  have hx : ClassGroup.mk0 w ^ c ∈ PrimaryClasses p E := by
    rw [← hn]
    obtain ⟨n, hn'⟩ := CommGroup.mem_primaryComponent.mp hc
    exact CommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_pow, hn', map_one]⟩
  rw [map_pow r]
  exact hn.trans (he _ _ hσ w hw' c hx).symm

end B0193
