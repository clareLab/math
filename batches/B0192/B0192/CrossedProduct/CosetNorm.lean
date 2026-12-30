module

public import B0192.Tree.CosetSection
public import Mathlib.LinearAlgebra.Finsupp.Defs

@[expose] public section

namespace B0192

variable {G Q k : Type*} [Group G] [Group Q] [Ring k]

noncomputable def cosetNorm (C : Subgroup G) [Finite C] :
    ((G ⧸ C) →₀ k) →ₗ[k] G →₀ k := by
  classical
  let _ := Fintype.ofFinite C
  let f (z : (G ⧸ C) × C) := z.1.out * z.2.val
  let s (x : (G ⧸ C) →₀ k) := (x.support ×ˢ (Finset.univ : Finset C)).image f
  have hs (x : (G ⧸ C) →₀ k) (g : G) (hg : x ↑g ≠ 0) : g ∈ s x := by
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (s := C) g
    refine Finset.mem_image.mpr ⟨(↑g, c⁻¹), Finset.mem_product.mpr
      ⟨Finsupp.mem_support_iff.mpr hg, Finset.mem_univ _⟩, ?_⟩
    change (↑g : G ⧸ C).out * c.val⁻¹ = g
    rw [hc, mul_inv_cancel_right]
  exact
    { toFun := fun x => Finsupp.onFinset (s x) (fun g => x ↑g) (hs x)
      map_add' := fun x y => Finsupp.ext fun g => by simp
      map_smul' := fun a x => Finsupp.ext fun g => by simp }

theorem cosetNorm_apply (C : Subgroup G) [Finite C] (x : (G ⧸ C) →₀ k) (g : G) :
    cosetNorm C x g = x ↑g := by
  simp [cosetNorm]

theorem cosetNorm_single (C : Subgroup G) [Fintype C] (g : G) (a : k) :
    cosetNorm C (Finsupp.single ↑g a) = ∑ c : C, Finsupp.single (g * c.val) a := by
  classical
  ext x
  rw [cosetNorm_apply, Finsupp.single_apply, Finsupp.finsetSum_apply]
  by_cases h : (↑g : G ⧸ C) = ↑x
  · let c : C := ⟨_, QuotientGroup.eq.mp h⟩
    have hc : g * c.val = x := mul_inv_cancel_left g x
    rw [ite_eq_left h, Finset.sum_eq_single c, hc, Finsupp.single_eq_same]
    · intro d _ hd
      apply Finsupp.single_eq_of_ne'
      intro he
      exact hd (Subtype.ext (mul_left_cancel (he.trans hc.symm)))
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro d _
    apply Finsupp.single_eq_of_ne'
    intro he
    apply h
    rw [← he, QuotientGroup.mk_mul_of_mem g d.2]

theorem exists_cosetNorm_retraction (k : Type*) [Ring k] (q : G →* Q) (C : Subgroup G)
    [Finite C] (hi : ∀ c ∈ C, q c = 1 → c = 1) :
    ∃ p : (G →₀ k) →ₗ[k] (G ⧸ C) →₀ k, Function.LeftInverse p (cosetNorm C) ∧
      ∀ h ∈ q.ker, ∀ x y : G →₀ k, (∀ g, y g = x (h * g)) → ∀ z, p y z = p x (h • z) := by
  obtain ⟨r, hr, he⟩ := exists_equivariant_coset_section q C hi
  have hin : Function.Injective r := Function.LeftInverse.injective hr
  let p : (G →₀ k) →ₗ[k] (G ⧸ C) →₀ k :=
    { toFun := fun x => x.comapDomain r hin.injOn
      map_add' := fun _ _ => Finsupp.ext fun _ => rfl
      map_smul' := fun _ _ => Finsupp.ext fun _ => rfl }
  refine ⟨p, fun x => Finsupp.ext fun z => ?_, fun h hh x y hy z => ?_⟩
  · change cosetNorm C x (r z) = x z
    rw [cosetNorm_apply, hr]
  · change y (r z) = x (r (h • z))
    rw [he h hh, hy]

end B0192
