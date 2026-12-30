module

public import B0193.Statements.Main
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Finiteness.Finsupp

public section

namespace B0193

open LinearMap Module

theorem exact_rank {R V M W : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (f : (⋀[R]^2 V) →ₗ[R] M) (a : M →ₗ[R] W) (b : W →ₗ[R] V)
    (h₁ : ker a = range f) (h₂ : ker b = range a) (hs : Function.Surjective b) :
    (Module.Finite R M ↔ Module.Finite R W) ∧ Module.Finite R (ker a) ∧
      finrank R (ker a) ≤ (finrank R V).choose 2 ∧
      Nonempty ((W ⧸ range a) ≃ₗ[R] V) ∧
      (Module.Finite R M → finrank R M + finrank R V = finrank R W + finrank R (ker a)) := by
  have hk : Module.Finite R (ker a) := by
    rw [h₁]
    rw [Module.Finite.iff_fg, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map f
  have he : Nonempty ((W ⧸ range a) ≃ₗ[R] V) := by
    rw [← h₂]
    exact ⟨b.quotKerEquivOfSurjective hs⟩
  have hw : Module.Finite R M ↔ Module.Finite R W := by
    constructor
    · intro hm
      exact Module.Finite.of_exact (LinearMap.exact_iff.mpr h₂) hs
    · intro hm
      have : Module.Finite R (M ⧸ ker a) :=
        Module.Finite.equiv a.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (ker a)
  refine ⟨hw, hk, ?_, he, ?_⟩
  · rw [h₁, ← exteriorPower.finrank_eq]
    exact f.finrank_range_le
  · intro hm
    have := hw.mp hm
    obtain ⟨e⟩ := he
    have h₃ := (ker a).finrank_quotient_add_finrank
    rw [a.quotKerEquivRange.finrank_eq] at h₃
    have h₄ := (range a).finrank_quotient_add_finrank
    rw [e.finrank_eq] at h₄
    omega

end B0193
