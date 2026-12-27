module

public import B0169.MatchingExpansion

@[expose] public section

namespace B0169

open Module Finset

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

def upperCoefficients (ν : Fin b → Fin b → Dual F W) : Fin 10 → Fin b → Fin 3 → Fin b → Dual F W :=
  fun _ k _ l => if k < l then ν k l else 0

theorem matchingExpansion_eq_pairExpansion (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (ν : Fin b → Fin b → Dual F W) (hν : ∀ a c, ν a c = ν c a) (h : Fin 5 → W)
    (hdiag : ∀ a (i : Fin 5), ν a a (h i) = 0) :
    matchingExpansion β (fun _ => ν) h =
      pairExpansion β (fun j i => pairSum β (upperCoefficients ν j i)) h := by
  rw [pairExpansion_pairSum]
  unfold matchingExpansion
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [matchingOfCoefficients, upperCoefficients, LinearMap.add_apply]
  rcases lt_trichotomy a c with hac | rfl | hca
  · simp [hac, not_lt.2 hac.le]
  · simp [hdiag]
  · simp [hca, not_lt.2 hca.le, hν a c]

end B0169
