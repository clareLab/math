module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Finiteness.Defs

public section

namespace B0192

variable {R D : Type*} [Ring R] [DivisionRing D] [Module R D]
  (φ : R →+* D) (hs : ∀ (r : R) (d : D), r • d = φ r * d)

include hs

theorem exists_linear_extension_of_scalar_map {n : ℕ} (f : (Fin n → R) →ₗ[R] D) :
    ∃ g : (Fin n → D) →ₗ[D] D, ∀ x : Fin n → R, g (φ ∘ x) = f x := by
  let b (i : Fin n) (j : Fin n) := if i = j then (1 : R) else 0
  let g : (Fin n → D) →ₗ[D] D :=
    { toFun := fun x => ∑ i, x i * f (b i)
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_assoc] }
  refine ⟨g, fun x => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ x]
  simp [g, b, hs]

theorem fg_of_projective_of_extend {n : ℕ} (hφ : Function.Injective φ)
    (P : Submodule R (Fin n → R)) [Module.Projective R P]
    (he : ∀ f : P →ₗ[R] R, ∃ g : (Fin n → R) →ₗ[R] D, ∀ x : P, g x.val = φ (f x)) :
    P.FG := by
  classical
  obtain ⟨u, hu⟩ := Module.projective_def.mp (inferInstance : Module.Projective R P)
  let v (x : P) := φ ∘ x.val
  let V := Submodule.span D (Set.range v)
  have hv : V.FG := V.fg_iff_finiteDimensional.mpr inferInstance
  obtain ⟨s, hs', hV⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hv
  choose b hb using fun z : s => (show ∃ x : P, v x = z.val from hs' z.2)
  let t := Finset.univ.biUnion fun z : s => (u (b z)).support
  have ht (x : P) : (u x).support ⊆ t := by
    intro a ha
    by_contra hn
    let l : P →ₗ[R] R := (Finsupp.lapply a).comp u
    obtain ⟨f, hf⟩ := he l
    obtain ⟨g, hg⟩ := exists_linear_extension_of_scalar_map φ hs f
    have hh (y : P) : g (v y) = φ (u y a) := (hg _).trans (hf y)
    have hle : V ≤ g.ker := by
      unfold V
      rw [hV]
      apply Submodule.span_le.mpr
      intro z hz
      let i : s := ⟨z, hz⟩
      have hz' : a ∉ (u (b i)).support :=
        fun h => hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
      change g z = 0
      rw [show z = v (b i) from (hb i).symm, hh, Finsupp.notMem_support_iff.mp hz', map_zero]
    have hx : g (v x) = 0 := hle (Submodule.subset_span ⟨x, rfl⟩)
    exact (Finsupp.mem_support_iff.mp ha) (hφ ((hh x).symm.trans (hx.trans (map_zero φ).symm)))
  apply Module.Finite.iff_fg.mp
  refine ⟨t, eq_top_iff.mpr fun x _ => ?_⟩
  rw [← hu x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun a ha =>
    Submodule.smul_mem _ _ (Submodule.subset_span (ht x ha))

end B0192
