module

public import B0199.Moment.Local.LevelIsotropy
public import B0199.Moment.Local.AdmissibleReduction

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

section Cup

variable {X Z : DiscreteModule} (P : Pairing X) (r : Localization X Z)

theorem isBoundary_localCup_zero_left (w : Z.G → P.D) : IsBoundary (P.localCup r 0 w) := by
  rw [localCup_zero_left]
  exact isBoundary_zero

theorem isBoundary_localCup_zero_right (u : Z.G → P.D) : IsBoundary (P.localCup r u 0) := by
  rw [localCup_zero_right]
  exact isBoundary_zero

theorem isBoundary_localCup_add_left {u u' w : Z.G → P.D} (h1 : IsBoundary (P.localCup r u w))
    (h2 : IsBoundary (P.localCup r u' w)) : IsBoundary (P.localCup r (u + u') w) := by
  rw [localCup_add_left]
  exact isBoundary_add h1 h2

theorem isBoundary_localCup_add_right {u w w' : Z.G → P.D} (h1 : IsBoundary (P.localCup r u w))
    (h2 : IsBoundary (P.localCup r u w')) : IsBoundary (P.localCup r u (w + w')) := by
  rw [localCup_add_right]
  exact isBoundary_add h1 h2

theorem isBoundary_localCup_neg_left {u w : Z.G → P.D} (h1 : IsBoundary (P.localCup r u w)) :
    IsBoundary (P.localCup r (-u) w) := by
  rw [localCup_neg_left]
  exact isBoundary_neg h1

theorem isBoundary_localCup_neg_right {u w : Z.G → P.D} (h1 : IsBoundary (P.localCup r u w)) :
    IsBoundary (P.localCup r u (-w)) := by
  rw [localCup_neg_right]
  exact isBoundary_neg h1

end Cup

variable {D : Datum} (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (h : PairingLawsP d χ m)

theorem allowedGroup_isotropic (hOC : Algebra.OperatorCoefficients)
    (v : B0198.Arithmetic.Place D.F) (u w : decomposition D.L v → Residue D d.lattice (m + 1))
    (hu : u ∈ allowedGroup d (m + 1) χ v) (hw : w ∈ allowedGroup d (m + 1) χ v) :
    IsBoundary ((pairingLP d χ m h).localCup (localL D.F D.L v) u w) := by
  induction hu using AddSubgroup.closure_induction with
  | mem x hx =>
    induction hw using AddSubgroup.closure_induction with
    | mem y hy => exact allowed_isotropic d χ m h hOC v x y hx hy
    | zero =>
      exact isBoundary_localCup_zero_right (pairingLP d χ m h).toPairing (localL D.F D.L v) x
    | add y y' _ _ h1 h2 => exact isBoundary_localCup_add_right _ _ h1 h2
    | neg y _ h1 => exact isBoundary_localCup_neg_right _ _ h1
  | zero =>
    exact isBoundary_localCup_zero_left (pairingLP d χ m h).toPairing (localL D.F D.L v) w
  | add x x' _ _ h1 h2 => exact isBoundary_localCup_add_left _ _ h1 h2
  | neg x _ h1 => exact isBoundary_localCup_neg_left _ _ h1

theorem conditionLawsP (hOC : Algebra.OperatorCoefficients) : ConditionLawsP d χ m h :=
  ⟨fun v u hu => allowedGroup_localCocycle d χ m h v u hu,
    fun v u w hu hw => allowedGroup_isotropic d χ m h hOC v u w hu hw⟩

theorem admissiblePhaseConditional : AdmissiblePhaseConditional := by
  intro _ hLRP _ hOC
  exact admissiblePhase_of_laws hLRP fun D d χ m _ _ =>
    ⟨pairingLawsP d χ m, conditionLawsP d χ m _ hOC, (residueAdj d m).toAddMonoidHom,
      fun x y => levelFormP_lam_left m x y, fun x y => levelFormP_lam_right m x y,
      fun x hx => residueAdj_sq_eq_zero m x hx⟩

end B0199.Moment.Local
