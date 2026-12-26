module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

namespace B0066

open Finset Function

theorem exists_projection {K V : Type} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}
    (ℓ : Fin k → Module.Dual K V) :
    ∃ (π : V →ₗ[K] V) (u : Fin k → V), (∀ s x, ℓ s (π x) = 0) ∧
      ∀ x, x = π x + ∑ s, ℓ s x • u s := by
  let Lm : V →ₗ[K] (Fin k → K) := LinearMap.pi ℓ
  obtain ⟨g, hg⟩ := Lm.rangeRestrict.exists_rightInverse_of_surjective Lm.range_rangeRestrict
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  have hLg : ∀ x, Lm (g' (Lm x)) = Lm x := by
    intro x
    have h1 : g' (Lm x) = g ⟨Lm x, LinearMap.mem_range_self Lm x⟩ :=
      congrArg (fun f => f ⟨Lm x, LinearMap.mem_range_self Lm x⟩) hg'
    have h2 := congrArg (fun f => (f ⟨Lm x, LinearMap.mem_range_self Lm x⟩ : Fin k → K)) hg
    simp only [LinearMap.coe_comp, comp_apply, LinearMap.id_coe, id_eq] at h2
    rw [h1]
    exact h2
  refine ⟨LinearMap.id - g'.comp Lm, fun s => g' (Pi.single s (1 : K)), fun s x => ?_,
    fun x => ?_⟩
  · have := congrFun (hLg x) s
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, comp_apply,
      map_sub]
    exact sub_eq_zero.2 this.symm
  · have hsum : Lm x = ∑ s, ℓ s x • (Pi.single s (1 : K) : Fin k → K) := by
      funext s'
      simp [Lm, Finset.sum_apply, Pi.single_apply]
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, comp_apply]
    rw [hsum, map_sum]
    simp only [map_smul]
    abel

theorem exists_function_of_factors {X Y Z ι : Type*} [Nonempty X] [Fintype ι] (Q : ι → X → Y)
    (P : X → Z) (hP : ∀ x x', (∀ i, Q i x = Q i x') → P x = P x') :
    ∃ (Q' : Fin (Fintype.card ι) → X → Y) (F : (Fin (Fintype.card ι) → Y) → Z),
      (∀ i, ∃ j, Q' i = Q j) ∧ ∀ x, P x = F fun i => Q' i x := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun i => Q (e i), fun v => P (invFun (fun x i => Q (e i) x) v), fun i => ⟨e i, rfl⟩,
    fun x => hP _ _ fun j => ?_⟩
  have := congrFun (invFun_eq (f := fun x i => Q (e i) x) ⟨x, rfl⟩) (e.symm j)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

end B0066
