module

public import B0171.Approximation.PermutationResolution
public import B0096.Construction.Homology

@[expose] public section

namespace B0171

open B0096

noncomputable section

open PrecubicalSet

attribute [local instance] permutationModule

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (R : ℕ) (k : Type) [Field k]
  (hL : IsInvariant (FreeGroup (Fin r)) L) (Γ' : Subgroup (FreeGroup (Fin r)))
  [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]
  {R₀ : ℕ} (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
    ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
  (hR : R₀ ≤ R)

def cubicalResolution : TrivialModuleResolution k (SemidirectGroup hL Γ') :=
  permutationResolution (fun n => (cubeComplex r L R).cube n)
    (fun _ g x h => cube_free R hL Γ' g x h) (cubicalBoundary k (cubeComplex r L R))
    (isEquivariant_cubeBoundary R k hL Γ')
    (isComplex_cubicalBoundary (k := k) (X := cubeComplex r L R))
    (fun v => augmentation_cubicalBoundary_zero v) (baseCube R)
    (fun z hz => cube_exists_boundary_zero R k hL hR₀ hR z hz)
    (fun n z hz => cube_exists_boundary R k hL hR₀ hR n z hz)

theorem betti_cubicalResolution (Λ : Subgroup (SemidirectGroup hL Γ')) (q : ℕ) :
    (cubicalResolution R k hL Γ' hR₀ hR).betti (subgroupInclusion k Λ) (groupAugmentation k Λ) q =
      groupBetti k Λ q := by
  rw [cubicalResolution, betti_permutationResolution, groupBetti_eq_betti R k hL Γ' hR₀ hR]

theorem finite_cubicalResolution
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [Γ'.FiniteIndex] (i : ℕ) :
    Module.Finite (MonoidAlgebra k (SemidirectGroup hL Γ'))
      ((cubicalResolution R k hL Γ' hR₀ hR).P i) := by
  have := finite_cube_orbits R hL Γ' horb hloc i
  exact finite_permutationModule

end

end B0171
