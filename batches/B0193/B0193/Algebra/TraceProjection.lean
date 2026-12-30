module

public import B0193.Algebra.TraceInvariants
public import B0193.Algebra.ProjectionKernel

public section

namespace B0193

open Submodule

variable {R : Type} [CommRing R]

theorem trace_eq_of_equiv {A B : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) (u v q : R)
    (he : Ideal.span {v} • (⊤ : Submodule R B) = Ideal.span {q} • scalarKernel B u) :
    Ideal.span {v} • (⊤ : Submodule R A) = Ideal.span {q} • scalarKernel A u := by
  have hk : (scalarKernel B u).map e.symm.toLinearMap = scalarKernel A u := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change u • z = 0 at hz
      change u • e.symm z = 0
      rw [← map_smul, hz, map_zero]
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      change u • x = 0 at hx
      change u • e x = 0
      rw [← map_smul, hx, map_zero]
  have h := congrArg (Submodule.map e.symm.toLinearMap) he
  rw [map_smul'', map_smul'', hk, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.symm.surjective] at h
  exact h

theorem trace_projection_zero {Y : Type} [AddCommGroup Y] [Module R Y]
    (J K : Submodule R Y) [Module.Finite R J]
    (u v q : R) (hu : u ∈ Ring.jacobson R) (hv : v ∈ Ring.jacobson R)
    (hd : u ∣ v - q) (hk : K = Ideal.span {u * v} • J)
    (h : K ≤ J)
    (he : let B := LinearMap.ker (Submodule.factor h)
      Ideal.span {v} • (⊤ : Submodule R B) = Ideal.span {q} • scalarKernel B u) :
    K = ⊥ := by
  subst K
  obtain ⟨_, e, _⟩ := projection_kernel R Y J (Ideal.span {u * v})
  have hz := (trace_invariants R J u v q hu hv hd).2 (trace_eq_of_equiv e u v q he)
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_scalar_image.mp hx
  exact congrArg J.subtype (hz ⟨y, hy⟩)

end B0193
