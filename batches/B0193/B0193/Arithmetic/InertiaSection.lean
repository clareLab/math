module

public import B0193.Arithmetic.AbsoluteInertia
public import B0193.Arithmetic.UnramifiedExtension
import Mathlib.RingTheory.Ideal.Pointwise

public section

open scoped Pointwise

namespace B0193

theorem inertia_section : Statements.InertiaSection := by
  intro p hp K Ω D _ _ _ _ _ _ _ _ π hπ hs
  let G := Ω ≃ₐ[K] Ω
  let N := (unramifiedKernel K Ω p π.ker).map π.ker.subtype
  obtain ⟨hn, _, q, _, _, hq, _, hi⟩ := unramified_extension p K Ω D π hπ hs
  refine ⟨hn, ?_⟩
  intro P hP
  let I := P.inertia G
  let f := QuotientGroup.mk' N
  obtain ⟨hc, _, _, hr⟩ := absolute_inertia K Ω P
  let : CompactSpace I := isCompact_iff_compactSpace.mp hc.isCompact
  have inj := hi I (fun _ hx => Or.inl (hr hx))
  have proj (x : G) : q (f x) = π x := DFunLike.congr_fun hq x
  let k := (π.comp I.subtype).codRestrict (I.map π) (fun x => ⟨_, x.property, rfl⟩)
  have sk : Function.Surjective k := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have ck : Continuous k := (hπ.comp continuous_subtype_val).subtype_mk _
  have mem (x : I) : f x.val ∈ I.map f := ⟨_, x.property, rfl⟩
  have hk : k.ker ≤ (f.comp I.subtype).ker := by
    intro x hx
    apply inj (mem x) (I.map f).one_mem
    rw [proj, map_one]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  let s := k.liftOfSurjective sk ⟨f.comp I.subtype, hk⟩
  have h (x : I) : s (k x) = f x.val :=
    k.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sk) _ x
  refine ⟨s, ⟨?_, h, ?_, ?_⟩, ?_⟩
  · apply (ck.isClosedMap.isQuotientMap ck sk).continuous_iff.mpr
    simp only [Function.comp_def, h]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  · apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := sk y
      rw [h]
      exact mem x
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨k ⟨x, hx⟩, h _⟩
  · intro g y
    obtain ⟨x, rfl⟩ := sk y
    rw [h]
    have hg : g.val • P = P := g.property
    have hu : g.val * x.val * g.val⁻¹ ∈ I := by
      have he : I.map (MulAut.conj g.val) = I := by
        unfold I
        rw [← Ideal.inertia_smul, hg]
      have hm : MulAut.conj g.val x.val ∈ I.map (MulAut.conj g.val) :=
        ⟨x.val, x.property, rfl⟩
      exact le_of_eq he hm
    have he : f (g.val * x.val * g.val⁻¹) = f x.val := by
      apply inj ⟨_, hu, rfl⟩ (mem x)
      rw [proj, proj, map_mul, map_mul, map_inv, mul_comm (π g.val), mul_assoc,
        mul_inv_cancel, mul_one]
    rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at he
    exact he
  · rintro u ⟨_, hu, _⟩
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := sk y
    exact (hu x).trans (h x).symm

end B0193
