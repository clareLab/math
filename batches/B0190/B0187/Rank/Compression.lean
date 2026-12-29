module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace B0187

noncomputable section

open Module LinearMap

variable {k V W Z : Type*} [Field k] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module k V] [Module k W] [Module k Z] [FiniteDimensional k V] [FiniteDimensional k W]

theorem finrank_comp_lower_bound (f : V →ₗ[k] W) (g : W →ₗ[k] Z) :
    finrank k (range f) + finrank k (range g) ≤
      finrank k (range (g.comp f)) + finrank k W := by
  have hker : finrank k (ker (g.comp f)) ≤ finrank k (ker g) + finrank k (ker f) := by
    have H := f.lift_rank_comap_le (ker g)
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
    exact_mod_cast H
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := (g.comp f).finrank_range_add_finrank_ker
  omega

theorem finrank_compression_lower_bound (U : Submodule k V) (p : V →ₗ[k] U)
    (hp : ∀ x : U, p x = x) (A : V →ₗ[k] V) :
    finrank k (range A) + 2 * finrank k U ≤
      finrank k (range ((p.comp A).comp U.subtype)) + 2 * finrank k V := by
  have h₁ := finrank_comp_lower_bound U.subtype (p.comp A)
  have h₂ := finrank_comp_lower_bound A p
  have he : range p = ⊤ := range_eq_top.mpr fun x => ⟨x, hp x⟩
  rw [Submodule.range_subtype] at h₁
  rw [he, finrank_top] at h₂
  omega

theorem finrank_compression_lt (U : Submodule k V) (p : V →ₗ[k] U) (A : V →ₗ[k] V)
    (x : V) (hx : A x ≠ 0) (hp : p (A x) = 0) :
    finrank k (range ((p.comp A).comp U.subtype)) < finrank k (range A) := by
  let f := p.comp (range A).subtype
  have hle : range ((p.comp A).comp U.subtype) ≤ range f := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨A y, y, rfl⟩, rfl⟩
  have hpos : 1 ≤ finrank k (ker f) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro h
    have he : (⟨A x, x, rfl⟩ : range A) ∈ ker f := hp
    rw [h, Submodule.mem_bot] at he
    exact hx (congrArg Subtype.val he)
  have h := f.finrank_range_add_finrank_ker
  exact lt_of_le_of_lt (Submodule.finrank_mono hle) (by omega)

end

end B0187
