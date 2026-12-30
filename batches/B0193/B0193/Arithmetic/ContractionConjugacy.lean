module

public import B0193.Arithmetic.PrimeConjugacy
import Mathlib.FieldTheory.Galois.Infinite

public section

open NumberField
open scoped Pointwise

namespace B0193

theorem contraction_conjugacy : Statements.ContractionConjugacy := by
  intro K Ω _ _ _ _ _ P Q _ _
  let G := Ω ≃ₐ[K] Ω
  let f := integerEmbedding K Ω
  have hc := prime_conjugacy K Ω (⊤ : Subgroup G) isClosed_univ P Q
  constructor
  · intro h
    have he (x : integralClosure ℤ Ω) (hx : ∀ g : (⊤ : Subgroup G), g.val • x = x) :
        x ∈ P ↔ x ∈ Q := by
      have hf : ∀ g : G, g x.val = x.val := fun g =>
        congrArg Subtype.val (hx ⟨g, Subgroup.mem_top g⟩)
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x.val).mpr hf
      have hi : IsIntegral ℤ y := isIntegral_algebraMap_iff (B := Ω) |>.mp
        (hy.symm ▸ (show IsIntegral ℤ x.val from x.property))
      let a : 𝓞 K := ⟨y, hi⟩
      have ha : f a = x := Subtype.ext hy
      rw [← ha]
      exact SetLike.ext_iff.mp h a
    obtain ⟨g, hg⟩ := hc.mp he
    exact ⟨g.val, hg⟩
  · rintro ⟨g, hg⟩
    have he := hc.mpr ⟨⟨g, Subgroup.mem_top g⟩, hg⟩
    apply SetLike.ext
    intro x
    exact he (f x) fun a => Subtype.ext (a.val.commutes x.val)

end B0193
