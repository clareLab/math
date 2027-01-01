module

public import B0199.Moment.Local.SecondEndEntries
public import B0199.Moment.Local.ControlConditions

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

theorem localEntriesControlConditional : LocalEntriesControlConditional := by
  intro hAC _ hOC _ _ _ _ hBR _ hBC hCI _ hR D d m Q K C E hK hGL hRH
  refine ⟨fun v kind hv hne hcol htab => ?_, fun ν hcol => ?_⟩
  · cases kind with
    | alpha =>
      obtain ⟨Cl, hCl, hres⟩ := alpha_interpolant hAC htab
      refine ⟨Cl, hCl, ?_⟩
      rw [jvUnits_eq_zero (alpha_jv_zero hBC hOC hBR hGL hRH hCl hres hcol)]
      exact isBoundary_zero
    | delta => exact delta_entry hAC hBC hOC hBR hCI hGL hRH hv htab
    | gamma =>
      obtain ⟨i, ν, rfl⟩ := hv
      exact gamma_entry i ν hAC hBC hOC hBR hCI hR hGL hRH hcol
    | firstEnd ν =>
      subst hv
      exact first_entry ν hAC hBC hOC hBR hCI hR hK hGL hRH hcol
    | secondEnd ν => exact absurd rfl (hne ν)
  · exact second_entry ν hAC hBC hOC hBR hK hGL hRH hcol

end B0199.Moment.Local
