module

public import B0198.Cohomology.OddSupport

public section

namespace B0198.Cohomology

theorem halfCountExtension : Statements.HalfCountExtension := by
  intro V X Y r S hu
  have e := relativeExtension V X Y r (supportedSubgroup r S) (supportCharacter r S hu)
  constructor
  · rintro ⟨F, hF⟩ z hz hb
    apply (half_parity _).mp
    rw [← halfCount_eq hz]
    rw [← hF z hz, (QuotientAddGroup.eq_zero_iff _).mpr hb, map_zero]
  · intro hp
    obtain ⟨F, hF⟩ := e.mpr (by
      intro z hb
      rw [supportCharacter_apply]
      have hz : Supported S z.val := z.property
      rw [halfCount_eq hz, half_parity]
      exact hp z.val hz hb)
    exact ⟨F, fun z hz => (hF ⟨z, hz⟩).trans (supportCharacter_apply r S hu _)⟩

end B0198.Cohomology
