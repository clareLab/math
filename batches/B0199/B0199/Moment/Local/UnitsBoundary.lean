module

public import B0199.Moment.Local.AlphaEntries
public import B0199.Moment.Local.PhaseCharacter

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}
  {v : B0198.Arithmetic.Place D.F} {Cl : decomposition D.L v → Cube.BoolVal D m}

theorem rootPow_eq (a : ZMod D.p) : Cube.rootPow D a = (rootLog (zetaL_spec D)).symm a := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [rootLog_symm_apply]
  unfold Cube.rootPow
  split_ifs with h
  · rfl
  · exact absurd (zetaL_spec D).pow_eq_one h

theorem jvUnits_isBoundary (f : decomposition D.L v → ZMod D.p) (hf : IsLocallyConstant f)
    (hJ : ∀ g h, Cube.JvValue Q K C v Cl g h = f g + cyclotomicModP D g * f h - f (g * h)) :
    IsBoundary (show ((unitsModule D.F D.L).restrict (decomposition D.L v)).Two from
      Cube.JvUnits Q K C v Cl) := by
  refine ⟨fun g => rootIncl D.p D.L ((rootLog (zetaL_spec D)).symm (f g)),
    hf.comp (fun x => rootIncl D.p D.L ((rootLog (zetaL_spec D)).symm x)), fun g h => ?_⟩
  have e := congrFun (congrFun (d₁_log_eq (muModule D.p D.F D.L) (decomposition D.L v)
    (rootLog (zetaL_spec D)) (cyclotomicModP D) (fun g a => rootLog_smul D g a) f) g) h
  have e2 : rootIncl D.p D.L (((muModule D.p D.F D.L).restrict (decomposition D.L v)).d₁
      (fun g => (rootLog (zetaL_spec D)).symm (f g)) g h) =
      rootIncl D.p D.L ((rootLog (zetaL_spec D)).symm (Cube.JvValue Q K C v Cl g h)) := by
    rw [hJ g h]
    exact congrArg _ e
  rw [← rootPow_eq] at e2
  change _ = rootIncl D.p D.L (Cube.Jv Q K C v Cl g h)
  unfold Cube.Jv
  rw [← e2]
  unfold DiscreteModule.d₁
  apply Additive.toMul.injective
  apply Units.ext
  rfl

end B0199.Moment.Local
