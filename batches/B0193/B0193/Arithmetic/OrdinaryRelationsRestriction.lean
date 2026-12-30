module

public import B0193.Arithmetic.InertiaRestriction
public import B0193.Arithmetic.RealRestriction
import Mathlib.RingTheory.Ideal.GoingUp

public section

open NumberField

namespace B0193

theorem ordinary_relations_restriction : Statements.OrdinaryRelationsRestriction := by
  intro K Ω _ _ _ _ _ E _ f
  let A := integralClosure ℤ Ω
  let j := integerEmbedding E Ω
  let : Algebra (𝓞 E) A := j.toAlgebra
  let : Algebra.IsIntegral (𝓞 E) A := ⟨fun x =>
    IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral x)⟩
  have hj : Function.Injective j := by
    intro x y h
    have he : (j x).val = (j y).val := congrArg Subtype.val h
    exact RingOfIntegers.ext ((algebraMap E Ω).injective he)
  have he : f '' finiteInertia K Ω = finiteInertia K E := by
    apply Set.ext
    intro σ
    constructor
    · rintro ⟨g, ⟨P, hp, hg⟩, rfl⟩
      have hm : (P.comap j).IsMaximal :=
        Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := 𝓞 E) P
      have hi : f g ∈ (P.comap j).inertia (E ≃ₐ[K] E) := by
        rw [← (inertia_restriction K Ω E P).2]
        exact ⟨g, Ideal.mem_inertia.mpr hg, rfl⟩
      exact ⟨P.comap j, hm, Ideal.mem_inertia.mp hi⟩
    · rintro ⟨Q, hQ, hσ⟩
      change Ideal (𝓞 E) at Q
      let : Q.IsMaximal := hQ
      have hk : RingHom.ker j ≤ Q := by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hj]
        exact bot_le
      obtain ⟨P, hp, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) Q hk
      have he : P.comap j = Q := hP
      have hi : σ ∈ (P.inertia (Ω ≃ₐ[K] Ω)).map f := by
        rw [(inertia_restriction K Ω E P).2, he]
        exact Ideal.mem_inertia.mpr hσ
      obtain ⟨g, hg, rfl⟩ := hi
      exact ⟨g, ⟨P, hp, Ideal.mem_inertia.mp hg⟩, rfl⟩
  refine ⟨he, ?_⟩
  unfold ordinaryRelations
  rw [Set.image_union, he, real_restriction K Ω E]

end B0193
