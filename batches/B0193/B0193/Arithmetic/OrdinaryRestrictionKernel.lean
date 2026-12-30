module

public import B0193.Arithmetic.AbsoluteInertia
public import B0193.Algebra.RestrictionRelations
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem ordinary_restriction_kernel : Statements.OrdinaryRestrictionKernel := by
  intro p hp K Ω _ _ _ _ _ H _ hH P hP G I S U ht
  let N := abelianProPKernel p S
  let D := inertiaDifferences H I S
  let q := QuotientGroup.mk' U
  let W := (Subgroup.closure (q '' D)).topologicalClosure
  obtain ⟨hc, _, _, hr⟩ := absolute_inertia K Ω P
  have hi : (I : Set G) ⊆ S := fun _ hx => Or.inl (hr hx)
  have he := restriction_relations p G H I S hH hc hi ht
  obtain ⟨_, hs, _, ht₂, _⟩ := abelian_pro_p_quotient p G S
  let : TotallySeparatedSpace (G ⧸ N) := ht₂
  obtain ⟨f, ⟨cf, hf⟩, _⟩ := (abelian_pro_p_map p H G (H.subtype ⁻¹' S) S H.subtype
    continuous_subtype_val (fun _ hx => hx)).2
  have hq (h : H) : q h ∈ f.ker ↔ h ∈ N.comap H.subtype := by
    change f (QuotientGroup.mk h) = 1 ↔ h.val ∈ N
    rw [hf]
    exact QuotientGroup.eq_one_iff _
  refine ⟨f, cf, ?_, hf, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨h, i, rfl⟩ := ht g
    refine ⟨QuotientGroup.mk h, ?_⟩
    rw [hf]
    change QuotientGroup.mk' N h.val = QuotientGroup.mk' N (h.val * i.val)
    rw [map_mul, show QuotientGroup.mk' N i.val = 1 from
      (QuotientGroup.eq_one_iff _).mpr (hs (hi i.property)), mul_one]
  · have hw : N.comap H.subtype ≤ W.comap q := by
      rw [he]
      apply Subgroup.topologicalClosure_minimal
      · refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
        · intro x hx
          change q x ∈ W
          rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
          exact W.one_mem
        · intro x hx
          exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, hx, rfl⟩)
      · exact (show IsClosed (W : Set (H ⧸ U)) from isClosed_closure).preimage
          QuotientGroup.continuous_mk
    apply le_antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U y
      exact hw ((hq x).mp hy)
    · apply Subgroup.topologicalClosure_minimal
      · apply (Subgroup.closure_le _).mpr
        rintro _ ⟨x, hx, rfl⟩
        apply (hq x).mpr
        rw [he]
        have hl : Subgroup.closure D ≤ U ⊔ Subgroup.closure D := le_sup_right
        exact Subgroup.le_topologicalClosure _ (hl (Subgroup.subset_closure hx))
      · exact (isClosed_singleton (x := (1 : G ⧸ N))).preimage cf

end B0193
