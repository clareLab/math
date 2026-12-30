module

public import B0192.CrossedProduct.FreeSubgroup
public import B0192.Propositions
public import Mathlib.RingTheory.Finiteness.Cardinality

public section

namespace B0192

open MonoidAlgebra

variable {k G M : Type*} [Field k] [Group G]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M] [Module.Finite (MonoidAlgebra k G) M]

theorem fg_of_finiteIndex_projection (H : Subgroup G) [H.FiniteIndex]
    (V : Submodule (MonoidAlgebra k G) M) (p : M →ₗ[k] M)
    (hp : ∀ x, p x ∈ V) (hv : ∀ x ∈ V, p x = x)
    (he : ∀ h : H, ∀ x, p (of k G h.val • x) = of k G h.val • p x) : V.FG := by
  classical
  let R := MonoidAlgebra k G
  let u := of k G
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let t (i : G ⧸ H) := i.out⁻¹
  let w (a : (G ⧸ H) × Fin n) := p (u (t a.1) • b a.2)
  let W := Submodule.span R (Set.range w)
  have hw (g : G) (j : Fin n) : p (u g • b j) ∈ W := by
    let i : G ⧸ H := ↑g⁻¹
    have hh : g * i.out ∈ H := by
      have h : (↑g⁻¹ : G ⧸ H) = ↑i.out := (QuotientGroup.out_eq' i).symm
      simpa only [inv_inv] using QuotientGroup.eq.mp h
    let h : H := ⟨_, hh⟩
    have h₁ : h.val * t i = g := mul_inv_cancel_right _ _
    have h₂ : w (i, j) ∈ W := Submodule.subset_span ⟨_, rfl⟩
    have hz := W.smul_mem (u h.val) h₂
    change of k G h.val • p (of k G (t i) • b j) ∈ W at hz
    rwa [← he, ← mul_smul, ← map_mul, h₁] at hz
  have ha (x : M) (r : R) : p (r • x) ∈ W := by
    have hx : x ∈ Submodule.span R (Set.range b) := by rw [hb]; exact Submodule.mem_top
    induction hx using Submodule.span_induction generalizing r with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y h h' => rw [add_smul, map_add]; exact W.add_mem h h'
      | single g a =>
        rw [show single g a = a • u g by simp [u, of_apply, smul_single], smul_assoc, map_smul]
        exact W.smul_of_tower_mem a (hw _ _)
    | zero => simp
    | add x y _ _ h h' => rw [smul_add, map_add]; exact W.add_mem (h _) (h' _)
    | smul a x _ h => rw [← mul_smul]; exact h _
  apply Submodule.fg_def.mpr
  refine ⟨Set.range w, Set.finite_range _, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hp _
  intro x hx
  simpa only [one_smul, hv x hx] using ha x 1

theorem isLeftCoherent_groupAlgebra_of_free_subgroup (k : Type*) [Field k]
    (H : Subgroup G) [H.FiniteIndex] [IsFreeGroup H] :
    IsLeftCoherent (MonoidAlgebra k G) := by
  intro I hI
  let R := MonoidAlgebra k G
  have : Module.Finite R I := Module.Finite.of_fg hI
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R I
  obtain ⟨t, ht, he⟩ := exists_section_of_free_subgroup H f hf I.subtype I.subtype_injective
  let p := LinearMap.id - t.comp (f.restrictScalars k)
  apply Module.finitePresentation_of_free_of_surjective f hf
  apply fg_of_finiteIndex_projection H _ p
  · intro x
    change f (x - t (f x)) = 0
    rw [map_sub, ht, sub_self]
  · intro x hx
    change x - t (f x) = x
    rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  · intro h x
    change of k G h.val • x - t (f _) = _ • (x - t (f x))
    rw [map_smul f, he, smul_sub]

end B0192
