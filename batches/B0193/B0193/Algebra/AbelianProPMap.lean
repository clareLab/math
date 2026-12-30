module

public import B0193.Statements.Main

public section

namespace B0193

theorem abelian_pro_p_map : Statements.AbelianProPMap := by
  intro p _ G D _ _ _ _ S T f hf hst
  let N := abelianProPKernel p S
  let L := abelianProPKernel p T
  have hle : N ≤ L.comap f := by
    intro x hx
    change f x ∈ L
    apply Subgroup.mem_iInf.mpr
    intro i
    have hc : commutator G ≤ i.val.comap f := by
      rw [← Subgroup.map_le_iff_le_comap, map_commutator_eq]
      exact (Subgroup.commutator_mono le_top le_top).trans i.property.2.1
    have hs : S ⊆ (i.val.comap f : Set G) := fun _ h => i.property.2.2.1 (hst h)
    obtain ⟨k, hk⟩ := i.property.2.2.2
    have he (y : G) : y ^ (p ^ k) ∈ i.val.comap f := by
      rw [Subgroup.mem_comap, map_pow]
      exact hk _
    exact (Subgroup.mem_iInf.mp hx)
      ⟨i.val.comap f, i.property.1.preimage hf, hc, hs, k, he⟩
  let g := QuotientGroup.map N L f hle
  have hg : Continuous g := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hf)
  refine ⟨hle, g, ⟨hg, fun _ => rfl⟩, ?_⟩
  rintro u ⟨_, hu⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  exact hu a

end B0193
