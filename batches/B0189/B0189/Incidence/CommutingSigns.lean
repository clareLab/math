module

public import B0189.Incidence.JointResolution

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.SignMeasurements

open Matrix PlaneConfiguration Resolution
open scoped ComplexOrder

variable {J : Type} (a : SignMeasurements J) {n : ℕ} (p : Resolution n)

theorem measurement_commutes {i j : J} (h : a.P i * a.P j = a.P j * a.P i) :
    (a.measurement i).Commutes (a.P j) :=
  dichotomy_commutes _ _ h

theorem measurement_diagonalizes (i : J) : (a.measurement i).Diagonalizes (a.P i) :=
  dichotomy_diagonalizes _ _

theorem compatible {i : J} (h : p.Commutes (a.P i)) (k : Fin n) :
    (a.measurement i).Commutes (p.effect k) := dichotomy_commutes _ _ (h k).symm

def refine (i : J) (h : p.Commutes (a.P i)) : Resolution (n * 2) :=
  p.product (a.measurement i) (a.compatible p h)

theorem refine_left {i : J} (h : p.Commutes (a.P i)) {j : J} (hj : p.Diagonalizes (a.P j)) :
    (a.refine p i h).Diagonalizes (a.P j) :=
  p.product_left _ _ hj

theorem refine_right {i : J} (h : p.Commutes (a.P i)) :
    (a.refine p i h).Diagonalizes (a.P i) :=
  p.product_right _ _ (a.measurement_diagonalizes i)

theorem refine_commutes {i : J} (h : p.Commutes (a.P i)) {j : J} (hj : p.Commutes (a.P j))
    (hij : a.P i * a.P j = a.P j * a.P i) : (a.refine p i h).Commutes (a.P j) :=
  p.product_commutes _ _ hj (a.measurement_commutes hij)

variable {i j k l : J}

theorem pair (hij : a.P i * a.P j = a.P j * a.P i) :
    ∃ r : Resolution 4, r.Diagonalizes (a.P i) ∧ r.Diagonalizes (a.P j) :=
  let h := a.measurement_commutes hij
  ⟨a.refine _ _ h, a.refine_left _ h (a.measurement_diagonalizes _), a.refine_right _ h⟩

theorem three (hij : a.P i * a.P j = a.P j * a.P i)
    (hik : a.P i * a.P k = a.P k * a.P i) (hjk : a.P j * a.P k = a.P k * a.P j) :
    ∃ r : Resolution 8, r.Diagonalizes (a.P i) ∧ r.Diagonalizes (a.P j) ∧
      r.Diagonalizes (a.P k) :=
  let h := a.measurement_commutes hij
  let g := a.refine_commutes _ h (a.measurement_commutes hik) hjk
  ⟨a.refine _ _ g, a.refine_left _ g (a.refine_left _ h (a.measurement_diagonalizes _)),
    a.refine_left _ g (a.refine_right _ h), a.refine_right _ g⟩

theorem four (hij : a.P i * a.P j = a.P j * a.P i)
    (hik : a.P i * a.P k = a.P k * a.P i) (hjk : a.P j * a.P k = a.P k * a.P j)
    (hil : a.P i * a.P l = a.P l * a.P i) (hjl : a.P j * a.P l = a.P l * a.P j)
    (hkl : a.P k * a.P l = a.P l * a.P k) :
    ∃ r : Resolution 16, r.Diagonalizes (a.P i) ∧ r.Diagonalizes (a.P j) ∧
      r.Diagonalizes (a.P k) ∧ r.Diagonalizes (a.P l) :=
  let h := a.measurement_commutes hij
  let g := a.refine_commutes _ h (a.measurement_commutes hik) hjk
  let e := a.refine_commutes _ g (a.refine_commutes _ h (a.measurement_commutes hil) hjl) hkl
  ⟨a.refine _ _ e, a.refine_left _ e (a.refine_left _ g
    (a.refine_left _ h (a.measurement_diagonalizes _))),
    a.refine_left _ e (a.refine_left _ g (a.refine_right _ h)),
    a.refine_left _ e (a.refine_right _ g), a.refine_right _ e⟩

end B0189.Incidence.MeasurementRow.SignMeasurements

end
