module

public import B0188.ProP.CommutatorSequence

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Filter Topology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)

theorem quotientInclusion_injective (U : OpenNormalSubgroup G) :
    Function.Injective (quotientInclusion H U) := by
  intro x y he
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (subgroupIntersection H U).toSubgroup x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (subgroupIntersection H U).toSubgroup y
  change (QuotientGroup.mk a.val : GroupQuotient U) = QuotientGroup.mk b.val at he
  have hm : a.val⁻¹ * b.val ∈ U.toSubgroup := QuotientGroup.eq.mp he
  have hh : a⁻¹ * b ∈ (subgroupIntersection H U).toSubgroup := hm
  exact QuotientGroup.eq.mpr hh

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {p : ℕ} [Fact p.Prime] (hG : IsProPGroup p G)

include hG in
omit [Fact p.Prime] in
theorem IsProPGroup.subgroup_basis (s : Set H) (hs : s ∈ 𝓝 (1 : H)) :
    ∃ U : OpenNormalSubgroup G, (subgroupIntersection H U : Set H) ⊆ s := by
  obtain ⟨t, ht, h⟩ := (mem_nhds_subtype (H : Set G) 1 s).mp hs
  obtain ⟨U, hU⟩ := hG.basis t ht
  exact ⟨U, fun x hx => h (show x.val ∈ t from hU hx)⟩

include hG in
theorem IsProPGroup.subgroup [CompactSpace H] : IsProPGroup p H where
  basis s hs := by
    obtain ⟨U, hU⟩ := IsProPGroup.subgroup_basis H hG s hs
    exact ⟨_, hU⟩
  index V := by
    obtain ⟨U, hU⟩ := IsProPGroup.subgroup_basis H hG V (V.isOpen.mem_nhds (one_mem V))
    have h := (hG.isPGroup_quotient U).of_injective (quotientInclusion H U)
      (quotientInclusion_injective H U)
    have hq : Function.Surjective (quotientHom (show subgroupIntersection H U ≤ V from hU)) := by
      intro x
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup x
      exact ⟨QuotientGroup.mk a, rfl⟩
    exact IsPGroup.iff_card.mp (h.of_surjective _ hq)

include hG in
theorem IsProPGroup.commutator_sequence_finite {ι : Type*} [Finite ι] (x : ι → ℕ → H)
    (hx : ∀ i j, ∃ g : G, (x i (j + 1)).val = g * (x i j).val * g⁻¹ * (x i j).val⁻¹)
    (V : OpenNormalSubgroup H) :
    {z : ι × ℕ | x z.1 z.2 ∉ V}.Finite := by
  obtain ⟨U, hU⟩ := IsProPGroup.subgroup_basis H hG V (V.isOpen.mem_nhds (one_mem V))
  obtain ⟨n, hn⟩ := hG.index U
  refine ((Set.finite_univ (α := ι)).prod (Set.finite_Iio n)).subset ?_
  intro z hz
  exact ⟨Set.mem_univ _, lt_of_not_ge fun h =>
    hz (hU (commutator_sequence_mem U hn (fun m => (x z.1 m).val) (hx z.1) z.2 h))⟩

end B0188
