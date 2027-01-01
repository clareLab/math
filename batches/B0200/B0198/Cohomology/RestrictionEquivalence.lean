module

public import B0198.Cohomology.QuotientCocycle

public section

namespace B0198.Cohomology

theorem Localization.splits_iff {X Y : DiscreteModule} [CompactSpace Y.G] [T2Space X.G]
    (r : Localization X Y) (H : Subgroup X.G) (mem : ∀ g, r.res g ∈ H)
    (inj : Function.Injective r.res) (surj : ∀ h ∈ H, ∃ g, r.res g = h)
    (iso : Function.Bijective r.incl) (c : X.Two) :
    IsBoundary (r.pull c) ↔ SplitsOver H c := by
  let f : Y.G → H := fun g => ⟨r.res g, mem g⟩
  have cf : Continuous f := r.continuous.subtype_mk _
  have sf : Function.Surjective f := by
    intro h
    obtain ⟨g, hg⟩ := surj h h.property
    exact ⟨g, Subtype.ext hg⟩
  have mf (g l : Y.G) : f (g * l) = f g * f l := Subtype.ext (map_mul r.res g l)
  constructor
  · rintro ⟨a, ha, da⟩
    choose t ht using (show Function.Surjective f from sf)
    choose s hs using iso.2
    let b := s ∘ a ∘ t
    have e (g : Y.G) : t (f g) = g := inj (congrArg Subtype.val (ht (f g)))
    have eq (g : Y.G) : r.incl (b (f g)) = a g := by simp only [b, Function.comp_apply, e, hs]
    refine ⟨b, locallyConstant_of_compact_surjection cf sf ?_, ?_⟩
    · have h : b ∘ f = s ∘ a := by funext g; simp only [Function.comp_apply, b, e]
      rw [h]
      exact ha.comp s
    · intro x y
      obtain ⟨g, rfl⟩ := sf x
      obtain ⟨l, rfl⟩ := sf y
      apply iso.1
      change r.incl (b (f g) + r.res g • b (f l) - b (f g * f l)) = _
      rw [map_sub, map_add, r.equivariant, ← mf, eq, eq, eq]
      exact da g l
  · rintro ⟨b, hb, db⟩
    refine ⟨r.incl ∘ b ∘ f, (hb.comp_continuous cf).comp r.incl, fun g l => ?_⟩
    simp only [Function.comp_apply, mf, ← r.equivariant, ← map_add, ← map_sub]
    exact congrArg r.incl (db (f g) (f l))

end B0198.Cohomology
