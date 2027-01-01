module

public import B0198.Cohomology.NumberFieldPhase

public section

namespace B0198.Cohomology

theorem evenBrauerSupport : Statements.EvenBrauerSupport := by
  intro K _ _ r hr c hc hf hs ht
  obtain ⟨F, hF, _⟩ := numberFieldPhase K r hr
  obtain ⟨z, hz, ez, hb⟩ := global_boundary r hc
  have e : localSupport z = ramificationSet r c := by
    ext v
    change ¬ IsBoundary (z.val.2 v) ↔ ¬ IsBoundary ((r v).pull c)
    rw [ez]
  rw [← e] at hf hs ⊢
  have h : Supported (oddPlaces K) z :=
    ⟨hz, hf, hs, fun v => by rw [ez]; exact ht v⟩
  have eq := hF z h
  have zero : (QuotientAddGroup.mk z : RelativeGroup r) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hb
  rw [zero, map_zero, halfCount_eq h] at eq
  exact (half_parity _).mp eq.symm

end B0198.Cohomology
