module

public import B0193.Statements.Main
import Mathlib.Algebra.Group.Torsion

public section

namespace B0193

theorem real_splitting : Statements.RealSplitting := by
  rintro K Ω _ _ _ σ ⟨w, hw⟩
  have hs : σ ^ 2 = 1 := by
    rw [sq]
    ext x
    apply w.injective
    change w (σ (σ x)) = w x
    rw [hw, hw, star_star]
  refine ⟨hs, fun G _ _ f => ?_⟩
  apply (pow_eq_one_iff_left (by decide : 2 ≠ 0)).mp
  rw [← map_pow, hs, map_one]

theorem ordinary_conjugation : Statements.OrdinaryConjugation := by
  intro K Ω _ _ _ σ τ h
  rcases h with ⟨P, hp, hi⟩ | ⟨w, hw⟩
  · left
    let e := τ.symm.toRingEquiv.toIntAlgEquiv.mapIntegralClosure
    refine ⟨P.comap e, hp.comap_bijective e e.bijective, fun x => ?_⟩
    rw [Ideal.mem_comap, map_sub]
    have he : e ((τ * σ * τ⁻¹).toRingEquiv.toIntAlgEquiv.mapIntegralClosure x) =
        σ.toRingEquiv.toIntAlgEquiv.mapIntegralClosure (e x) := by
      apply Subtype.ext
      exact τ.symm_apply_apply (σ (τ.symm (x : Ω)))
    rw [he]
    exact hi _
  · right
    refine ⟨w.comp τ.symm.toRingEquiv.toRingHom, fun x => ?_⟩
    change w (τ.symm (τ (σ (τ.symm x)))) = star (w (τ.symm x))
    rw [τ.symm_apply_apply, hw]

end B0193
