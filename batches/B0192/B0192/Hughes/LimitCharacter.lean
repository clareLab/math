module

public import B0192.Hughes.CharacterGroup
public import B0192.Hughes.KernelIntersection

public section

namespace B0192

open Filter

variable {U G D I : Type*} [Group U] [Group G] [DivisionRing D] {deg : U →* G}
  {φ : U →* Dˣ} {H : Subgroup G} [IsMulFG H] {l : Filter I} [l.NeBot]
  {χ : I → H →* Multiplicative ℤ}

theorem exists_powerIndependentAlong_of_eventualKernel (hd : Function.Surjective deg)
    (hne : ∀ i, ∃ x, χ i x ≠ 1)
    (hi : IsCosetIndependent deg φ H ((eventualKernel l χ).map H.subtype)) :
    ∃ α : H →* Multiplicative ℤ, Function.Surjective α ∧ IsPowerIndependentAlong deg φ α := by
  obtain ⟨i, hi'⟩ := (eventually_kernel_le l χ).exists
  obtain ⟨x, hx⟩ := hne i
  obtain ⟨m, t, ht, α, hm, ha, he⟩ := exists_divisor_hom (le_refl H) (χ i) ⟨x, x.2, hx⟩
  have hs : Function.Surjective α := fun z => ⟨(⟨t, ht⟩ : H) ^ Multiplicative.toAdd z, by
    rw [map_zpow, ha, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  refine ⟨α, hs, IsCosetIndependent.along ?_⟩
  have hker : kernelSubgroup α = kernelSubgroup (χ i) := by
    rw [kernelSubgroup_eq_of_divisor (le_refl H) hm he,
      inf_eq_right.mpr (kernelSubgroup_le _)]
  rw [hker]
  obtain ⟨s, hs'⟩ := exists_finite_kernel_intersection l χ
  apply hi.of_finite_intersection hd s (kernelSubgroup_le _) (Subgroup.map_mono hi')
  intro g hg
  have h : g ∈ H := kernelSubgroup_le _ hg
  have heq : g ∈ (eventualKernel l χ).map H.subtype ↔ (⟨g, h⟩ : H) ∈ eventualKernel l χ := by
    refine ⟨?_, fun hh => ⟨⟨g, h⟩, hh, rfl⟩⟩
    rintro ⟨y, hy, e⟩
    exact (show y = ⟨g, h⟩ from Subtype.ext e) ▸ hy
  rw [heq, hs']
  exact ⟨fun h' a ha' => mem_kernelSubgroup.mpr ⟨h, h' a ha'⟩,
    fun h' a ha' => (mem_kernelSubgroup.mp (h' a ha')).choose_spec⟩

end B0192
