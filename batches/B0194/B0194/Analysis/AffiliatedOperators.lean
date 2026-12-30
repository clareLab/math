module

public import B0194.Lemmas
public import B0194.Analysis.AffiliatedRegularity

@[expose] public noncomputable section

namespace B0194

open GroupVonNeumannAlgebra

universe u v

theorem affiliatedOperators : Statements.AffiliatedOperators.{u,v} := by
  intro G _ ι _
  refine ⟨groupVonNeumannAlgebra ι G, Affiliated ι G, inferInstance, inferInstance,
    GroupVonNeumannAlgebra.inclusion, ?_, inclusion_injective,
    fun A => ⟨adj A, rfl, (involution_inclusion A).symm⟩, ?_, ?_,
    fun _ => mul_involution_eq_zero, exists_inner_inverse⟩
  · intro T
    change CommutesWithRightTranslations T ↔ _
    constructor
    · intro ht g x y hy i h
      have he : y = rightTranslate g x := lp.ext (funext fun p => hy p.1 p.2)
      rw [he, ht]
      rfl
    intro ht g x
    exact lp.ext (funext fun p => ht g x _ (fun _ _ => rfl) p.1 p.2)
  · intro A
    exact (isUnit_inclusion_iff A).trans (LinearMap.ker_eq_bot (f := A.val.toLinearMap))
  · intro x
    obtain ⟨S, A, hs, he⟩ := exists_denominator x
    exact ⟨S, A, LinearMap.ker_eq_bot.mp hs, he⟩

end B0194
