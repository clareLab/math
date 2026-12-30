module

public import B0193.Arithmetic.InertiaLifting
import Mathlib.FieldTheory.Galois.Infinite

public section

open NumberField
open scoped Pointwise

namespace B0193

private theorem stabilizer_iff {R G : Type} [CommRing R] [Group G] [MulSemiringAction G R]
    (P : Ideal R) (g : G) :
    g ∈ MulAction.stabilizer G P ↔ ∀ x : R, (g • x ∈ P ↔ x ∈ P) := by
  rw [MulAction.mem_stabilizer_iff, eq_comm, ← inv_smul_eq_iff]
  simp only [SetLike.ext_iff, Ideal.mem_inv_pointwise_smul_iff]

private theorem map_coset {G D : Type} [Group G] [Group D] (f : G →* D)
    (H I : Subgroup G) (hf : f.ker = H) (g : G) :
    f g ∈ I.map f ↔ ∃ h : H, g * h.val ∈ I := by
  subst H
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨⟨g⁻¹ * k, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]⟩,
      by simpa using hk⟩
  · rintro ⟨h, hh⟩
    exact ⟨_, hh, by rw [map_mul, MonoidHom.mem_ker.mp h.property, mul_one]⟩

theorem inertia_restriction : Statements.InertiaRestriction := by
  intro K Ω _ _ _ _ _ E _ P _ G D f Q
  let H := E.fixingSubgroup
  let j := integerEmbedding E Ω
  have he (g : G) (a : 𝓞 E) : j (f g • a) = g • j a :=
    Subtype.ext (AlgEquiv.restrictNormal_commutes g E a.val)
  have hj (a : 𝓞 E) (h : H) : h.val • j a = j a := by
    have hh : f h.val = 1 := MonoidHom.mem_ker.mp (E.restrictNormalHom_ker.symm ▸ h.property)
    rw [← he, hh, one_smul]
  have hs (x : integralClosure ℤ Ω) (hx : ∀ h : H, h.val • x = x) : ∃ a : 𝓞 E, j a = x := by
    have hx' : x.val ∈ IntermediateField.fixedField H :=
      (IntermediateField.mem_fixedField_iff _ _).mpr
        fun g hg => congrArg Subtype.val (hx ⟨g, hg⟩)
    let y : E := ⟨x.val, (InfiniteGalois.fixedField_fixingSubgroup E) ▸ hx'⟩
    have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := Ω)).mp x.property
    exact ⟨⟨y, hy⟩, rfl⟩
  have hl := inertia_lifting K Ω H (InfiniteGalois.fixingSubgroup_isClosed E) P
  have sf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective Ω
  constructor
  · apply SetLike.ext
    intro σ
    obtain ⟨g, rfl⟩ := sf σ
    rw [map_coset f H _ E.restrictNormalHom_ker, (hl g).1, stabilizer_iff]
    constructor
    · intro h a
      change j (f g • a) ∈ P ↔ j a ∈ P
      rw [he]
      exact h (j a) (hj a)
    · intro h x hx
      obtain ⟨a, rfl⟩ := hs x hx
      rw [← he]
      exact h a
  · apply SetLike.ext
    intro σ
    obtain ⟨g, rfl⟩ := sf σ
    rw [map_coset f H _ E.restrictNormalHom_ker, (hl g).2, Ideal.mem_inertia]
    constructor
    · intro h a
      change j (f g • a - a) ∈ P
      rw [map_sub, he]
      exact h (j a) (hj a)
    · intro h x hx
      obtain ⟨a, rfl⟩ := hs x hx
      rw [← he, ← map_sub]
      exact h a

end B0193
