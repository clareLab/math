module

public import B0189.Incidence.ContextRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.SignMeasurements

structure Square (P A B C D E F G H I L : Effect) : Prop where
  left : P * A = 0
  right : A * P = 0
  sum : P + A = L
  first : Context A B C 0
  second : Context D E F 0
  third : Context G H I 0
  firstColumn : Context A D G 0
  secondColumn : Context B E H 0
  thirdColumn : Context C F I L
  supportC : C * L = L * C
  supportD : L * D = D * L
  supportE : L * E = E * L
  supportF : F * L = L * F
  supportI : I * L = L * I
  outside : L * E = E

open PlaneConfiguration

variable {J : Type} [Fintype J] (a : SignMeasurements J)

theorem conditional_rows {p x b c d e f g j i l : J}
    (t : Square (a.P p) (a.P x) (a.P b) (a.P c) (a.P d) (a.P e) (a.P f)
      (a.P g) (a.P j) (a.P i) (a.P l)) :
    a.Realization 277 1435 (fun h => Nonempty (SquareEquations (a.system h) p x e l)) := by
  have r := ((a.context_rows t.first).and (a.context_rows t.second)).and
    (a.context_rows t.third)
  have s := ((a.context_rows t.firstColumn).and (a.context_rows t.secondColumn)).and
    (a.last_column_rows t.thirdColumn t.supportC t.supportF t.supportI)
  have u := ((a.commutation_rows t.firstColumn.first).and
    (a.commutation_rows t.secondColumn.first)).and (a.commutation_rows t.thirdColumn.first)
  have v := ((a.commutation_rows t.supportD).and
    (a.support_rows t.supportE t.outside)).and (a.commutation_rows t.supportE)
  have h := (a.split_rows t.left t.right t.sum).and ((r.and s).and (u.and v))
  apply h.imp
  intro S hs
  rintro ⟨hl, ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨h₄, h₅⟩, h₆⟩⟩, ⟨⟨h₇, h₈⟩, h₉⟩, ⟨h₁₀, h₁₁⟩, h₁₂⟩
  exact ⟨⟨b, c, d, f, g, j, i, hl, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩⟩

end B0189.Incidence.MeasurementRow.SignMeasurements

end
