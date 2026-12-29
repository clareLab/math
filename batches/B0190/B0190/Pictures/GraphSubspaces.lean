module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0190

noncomputable section

open LinearMap Module

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem linearIndependent_graphs [Fintype ι] (A : V →ₗ[k] V) (x : ι → V)
    (hx : LinearIndependent k ((A - LinearMap.id : V →ₗ[k] V) ∘ x)) :
    LinearIndependent k (Sum.elim (fun i => (x i, x i)) (fun i => (A (x i), x i))) := by
  have hx' : LinearIndependent k x := LinearIndependent.of_comp _ hx
  rw [Fintype.linearIndependent_iff]
  intro f hf
  let d : V × V →ₗ[k] V := LinearMap.fst k V V - LinearMap.snd k V V
  have h := congrArg d hf
  rw [map_sum, map_zero, Fintype.sum_sum_type] at h
  have hr : ∀ i, f (.inr i) = 0 := by
    refine Fintype.linearIndependent_iff.mp hx (fun i => f (.inr i)) ?_
    simpa [map_smul, d, LinearMap.sub_apply, smul_sub, Finset.sum_sub_distrib] using h
  have ht := congrArg (LinearMap.snd k V V) hf
  rw [map_sum, map_zero, Fintype.sum_sum_type] at ht
  have hl : ∀ i, f (.inl i) = 0 := by
    refine Fintype.linearIndependent_iff.mp hx' (fun i => f (.inl i)) ?_
    simpa [map_smul, hr] using ht
  rintro (i | i)
  · exact hl i
  · exact hr i

theorem exists_independent_graphs (A : V →ₗ[k] V) {n : ℕ}
    (hn : n ≤ finrank k (range (A - LinearMap.id))) :
    ∃ x : Fin n → V,
      LinearIndependent k (Sum.elim (fun i => (x i, x i)) (fun i => (A (x i), x i))) := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_of_le_finrank hn
  choose x h using fun i => (y i).property
  refine ⟨x, linearIndependent_graphs A x ?_⟩
  have he : (A - LinearMap.id : V →ₗ[k] V) ∘ x = (range (A - LinearMap.id)).subtype ∘ y := funext h
  rw [he]
  exact hy.map' _ (Submodule.ker_subtype _)

end

end B0190
