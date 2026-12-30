module

public import B0194.Rank.CosetIndependence

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra OreLocalization
open scoped nonZeroDivisors

universe u

variable {G E D : Type*} [Group G] [DivisionRing E] [DivisionRing D]

theorem LeftOre.isHughesFree (ho : LeftOre (MonoidAlgebra E G))
    {φ : MonoidAlgebra E G →+* D} (hi : Function.Injective φ)
    (hc : Subfield.closure (Set.range φ) = ⊤) : IsHughesFree E G D φ := by
  refine ⟨hi, hc, ?_⟩
  intro H _ χ _ t ht s c h he
  let f := H.subtype.comp χ.ker.subtype
  have hf : Function.Injective f := H.subtype_injective.comp χ.ker.subtype_injective
  let u := fun z : ℤ => (t.val ^ z : G)
  have hu (i j : ℤ) (hij : u i * (u j)⁻¹ ∈ f.range) : i = j := by
    obtain ⟨x, hx⟩ := hij
    have hx' : x.val = t ^ i * (t ^ j)⁻¹ := Subtype.ext hx
    have he' : χ x.val = 1 := x.property
    rw [hx', map_mul, map_inv, map_zpow, map_zpow, ht, mul_inv_eq_one] at he'
    simpa [toAdd_zpow] using congrArg Multiplicative.toAdd he'
  refine ho.coset_independent hf hu φ hi s c (fun i hi' => ?_) he
  refine Subfield.closure_mono ?_ (h i hi')
  rintro _ ⟨p, hp, rfl⟩
  have hs : ↑p.coeff.support ⊆ Set.range f := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := hp g hg
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨comapDomain f hf p, ?_⟩
  change φ (mapDomain f _) = _
  rw [mapDomain_comapDomain hs]

theorem LeftOre.exists_generated {R : Type u} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    (ho : LeftOre R) : ∃ (L : Type u) (_ : DivisionRing L) (φ : R →+* L),
      Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ := by
  let := ho.oreSet.some
  exact ⟨OreLocalization R⁰ R, inferInstance, numeratorRingHom, numerator_injective,
    closure_numerator⟩

theorem LeftOre.uniqueHughesFree {E G : Type u} [DivisionRing E] [Group G]
    [NoZeroDivisors (MonoidAlgebra E G)] (ho : LeftOre (MonoidAlgebra E G)) :
    UniqueHughesFree E G := by
  obtain ⟨L, _, φ, hi, hc⟩ := ho.exists_generated
  refine ⟨⟨L, inferInstance, φ, ho.isHughesFree hi hc⟩, ?_⟩
  intro D₁ D₂ _ _ φ₁ φ₂ h₁ h₂
  exact ho.unique_equiv h₁.1 h₁.2.1 h₂.1 h₂.2.1

theorem IsAmenable.uniqueHughesFree {E G : Type u} [DivisionRing E] [Group G]
    [UniqueProds G] (ha : IsAmenable G) : UniqueHughesFree E G :=
  ha.leftOre.uniqueHughesFree

end B0194
