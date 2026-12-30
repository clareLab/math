module

public import B0192.Topology.CompactApproximation

public section

namespace B0192

open FundamentalInclusion

universe u v

theorem hughesFreeFiniteRelations : HughesFreeFiniteRelations.{u} := by
  intro P G _ _ p hp
  refine ⟨?_, isHughesFreeEmbeddable_of_finite_relations p hp⟩
  intro h F hF
  exact ⟨G, inferInstance, p, MonoidHom.id _, fun _ => rfl,
    fun _ hx => MonoidHom.mem_ker.mp (hF hx), h⟩

theorem linnellFiniteRelations : LinnellFiniteRelations.{u} := by
  intro P G K _ _ _ p hp
  constructor
  · intro h F hF
    exact ⟨G, inferInstance, p, MonoidHom.id _, fun _ => rfl,
      fun _ hx => MonoidHom.mem_ker.mp (hF hx), h⟩
  exact fun h X => exists_linnell_of_finite_relations p hp X h

theorem locallyIndicableKernelFiniteRelations : LocallyIndicableKernelFiniteRelations.{u, v} := by
  intro P G _ _ p hp Q _ _
  refine ⟨?_, exists_locallyIndicable_kernel_of_finite_relations p hp⟩
  rintro ⟨d, hd⟩ F hF
  exact ⟨G, inferInstance, p, MonoidHom.id _, d, fun _ => rfl,
    fun _ hx => MonoidHom.mem_ker.mp (hF hx), hd⟩

theorem compactLinnellDivision : CompactLinnellDivision.{u, v} := by
  intro X _ o _ K _ Q _ _ h₁ h₂
  obtain ⟨A, ha, hc, _, hs⟩ := exists_compact_surjective o
  obtain ⟨d, hd⟩ := exists_locallyIndicable_kernel_of_compact ha hc hs Q
    (fun B h => h₁ B (h ha))
  refine ⟨⟨d, hd⟩, fun Y => ?_⟩
  obtain ⟨U, hu⟩ := exists_linnell_of_compact ha hc hs (fun B h => h₂ B (h ha)) Y
  have : Finite d.range := Finite.of_injective _ d.range.subtype_injective
  exact Y.hasUniqueLinnell_of_finiteIndex hd hu

theorem cofinalCompactHughesFree : CofinalCompactHughesFree.{u} := by
  intro X _ o
  exact isHughesFreeEmbeddable_of_cofinal_compact o

theorem cofinalCompactLinnell : CofinalCompactLinnell.{u, v} := by
  intro X _ o K _ h
  have he := exists_linnell_of_cofinal_compact o h
  refine ⟨he, ?_⟩
  intro Q _ _ hQ
  obtain ⟨d, hd⟩ := exists_kernel_of_cofinal_compact o Q hQ
  refine ⟨⟨d, hd⟩, fun Y => ?_⟩
  obtain ⟨U, hu⟩ := he Y
  have : Finite d.range := Finite.of_injective _ d.range.subtype_injective
  exact Y.hasUniqueLinnell_of_finiteIndex hd hu


end B0192
