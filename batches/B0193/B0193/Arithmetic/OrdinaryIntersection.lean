module

public import B0193.Arithmetic.OrdinarySubextension
import Mathlib.FieldTheory.Galois.Infinite

public section

namespace B0193

theorem ordinary_intersection : Statements.OrdinaryIntersection := by
  intro p hp K Ω _ _ _ _ _
  let G := Ω ≃ₐ[K] Ω
  let S := ordinaryRelations K Ω
  let N := abelianProPKernel p S
  apply le_antisymm
  · apply le_iInf
    rintro ⟨E, hE, hG, h⟩
    exact (ordinary_subextension p K Ω E).mpr h
  · intro g hg
    apply Subgroup.mem_iInf.mpr
    intro i
    let H : ClosedSubgroup G := ⟨i.val, i.val.isClosed_of_isOpen i.property.1⟩
    let L := IntermediateField.fixedField H.toSubgroup
    have he : L.fixingSubgroup = i.val := InfiniteGalois.fixingSubgroup_fixedField H
    obtain ⟨hf, hG⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
      (by rw [he]; exact ⟨i.property.1, Subgroup.Normal.of_commutator_le G i.property.2.1⟩)
    have hn : N ≤ L.fixingSubgroup := by
      rw [he]
      exact fun _ hx => Subgroup.mem_iInf.mp hx i
    have hl : OrdinaryAbelianExtension p L :=
      ⟨hf, hG, (ordinary_subextension p K Ω L).mp hn⟩
    rw [← he]
    exact Subgroup.mem_iInf.mp hg ⟨L, hl⟩

end B0193
