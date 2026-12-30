module

public import B0193.Arithmetic.PrimarySurjection

public section

namespace B0193

open NumberField

theorem primary_norm_surjective : Statements.PrimaryNormSurjective := by
  intro p hp K L _ _ _ _ _ N hN S
  constructor
  · rw [show S ↔ _ from primary_surjective_iff (p := p) N]
    constructor
    · intro h I
      obtain ⟨x, z, he⟩ := h (ClassGroup.mk0 I)
      obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective x
      exact ⟨J, z, he⟩
    · intro h y
      obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective y
      obtain ⟨J, z, he⟩ := h I
      exact ⟨ClassGroup.mk0 J, z, he⟩
  · intro hd y
    have hg : IsPGroup p (PrimaryClasses p K) := CommGroup.primaryComponent.isPGroup
    obtain ⟨x, hx⟩ := (hg.powEquiv (hp.out.coprime_iff_not_dvd.mpr hd)).surjective y
    change x ^ Module.finrank K L = y at hx
    let j := ClassGroup.extendedHom (𝓞 K) (𝓞 L)
    have hj : j x.val ∈ PrimaryClasses p L := by
      obtain ⟨e, he⟩ := CommGroup.mem_primaryComponent.mp x.property
      exact CommGroup.mem_primaryComponent.mpr ⟨e, by rw [← map_pow, he, map_one]⟩
    refine ⟨⟨j x.val, hj⟩, ?_⟩
    change N (ClassGroup.extendedHom (𝓞 K) (𝓞 L) x.val) = y.val
    rw [(class_norm (𝓞 K) (𝓞 L)).2 N hN, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
    exact congrArg Subtype.val hx

end B0193
