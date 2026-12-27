module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace B0169

open Module Finset

variable {F W Q : Type*} [Field F] [AddCommGroup W] [Module F W] [AddCommGroup Q] [Module F Q]

theorem eq_zero_of_flip_invariant {b s : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (hβ : LinearIndependent F β) (τ : Fin b → Fin b → F)
    (hτ : ∀ i, (β i).flip = ∑ j, τ i j • β j)
    (hsym : ∀ a : Fin b → F, (∑ i, a i • β i).flip = ∑ i, a i • β i →
      ∃ a' : Fin b → F, (∀ j : Fin b, s ≤ j.val → a' j = 0) ∧
        ∑ i, a i • β i = ∑ i, a' i • β i)
    (c : Fin b → Q) (hc : ∀ j, ∑ i, τ i j • c i = c j) :
    ∀ j : Fin b, s ≤ j.val → c j = 0 := by
  intro j hj
  refine (Module.forall_dual_apply_eq_zero_iff F (c j)).1 fun ψ => ?_
  have ha : ∀ k, ∑ i, τ i k * ψ (c i) = ψ (c k) := fun k => by
    have e := congrArg ψ (hc k)
    rw [map_sum] at e
    simpa only [map_smul, smul_eq_mul] using e
  have hflip : (∑ i, ψ (c i) • β i).flip = ∑ i, ψ (c i) • β i := by
    refine LinearMap.ext₂ fun x y => ?_
    simp only [LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have e : ∀ i, β i y x = ∑ k, τ i k * β k x y := fun i => by
      have := congrArg (fun γ : W →ₗ[F] W →ₗ[F] F => γ x y) (hτ i)
      simpa only [LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul] using this
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ha k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨a', ha'0, ha'⟩ := hsym _ hflip
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.1 hβ
  have h : (fun i => ψ (c i)) = a' := hinj (by
    simp only [Fintype.linearCombination_apply]
    exact ha')
  rw [show ψ (c j) = a' j from congrFun h j]
  exact ha'0 j hj

end B0169
