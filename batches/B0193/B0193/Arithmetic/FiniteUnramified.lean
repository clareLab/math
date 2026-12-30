module

public import B0193.Statements.Main
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Unramified.Locus

public section

open NumberField

namespace B0193

theorem finite_unramified : Statements.FiniteUnramified := by
  intro K L _ _ _ _ _ _
  let G := L ≃ₐ[K] L
  let : Finite G := IsGaloisGroup.finite G K L
  let : IsGaloisGroup G (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  have local_iff (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
      Q.inertia G = ⊥ ↔ Algebra.IsUnramifiedAt (𝓞 K) Q := by
    let P := Q.under (𝓞 K)
    have : P.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
    rw [Subgroup.eq_bot_iff_card, Ideal.card_inertia_eq_ramificationIdxIn P,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q G, Ideal.ramificationIdx_eq_one_iff]
  rw [Algebra.formallyUnramified_iff_forall]
  constructor
  · intro h q
    by_cases hq : q.asIdeal = ⊥
    · simpa only [hq] using (Algebra.isUnramifiedAt_bot (R := 𝓞 K) (S := 𝓞 L))
    have hm := q.isPrime.isMaximal hq
    apply (local_iff q.asIdeal).mp
    apply eq_bot_iff.mpr
    intro g hg
    exact h g ⟨q.asIdeal, hm, Ideal.mem_inertia.mp hg⟩
  · rintro h g ⟨Q, hQ, hg⟩
    let P : Ideal (𝓞 L) := Q
    have : P.IsMaximal := hQ
    have hi : g ∈ P.inertia G := Ideal.mem_inertia.mpr hg
    exact ((local_iff P).mpr (h ⟨P, inferInstance⟩)).le hi

end B0193
