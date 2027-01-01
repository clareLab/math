module

public import B0199.Moment.Local.UnitsBoundary

public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum}

theorem toZModPow_one_val (z : ℤ_[D.p]) :
    (((PadicInt.toZModPow 1 z).val : ℕ) : ZMod D.p) = PadicInt.toZMod z := by
  have hlt := PadicInt.appr_lt z 1
  have e : (PadicInt.toZModPow 1 z).val = z.appr 1 := by
    change ((z.appr 1 : ℕ) : ZMod (D.p ^ 1)).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [e]
  have h2 : z - (z.appr 1 : ℤ_[D.p]) ∈ IsLocalRing.maximalIdeal ℤ_[D.p] := by
    have h := PadicInt.appr_spec 1 z
    rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p] at h
  have h1 : z - ((PadicInt.toZMod z).val : ℤ_[D.p]) ∈ IsLocalRing.maximalIdeal ℤ_[D.p] := by
    have h := PadicInt.toZMod_spec z
    rwa [ZMod.cast_eq_val] at h
  rw [← PadicInt.zmod_congr_of_sub_mem_max_ideal z _ _ h1 h2, ZMod.natCast_zmod_val]

theorem rootValue_one (z : ℤ_[D.p]) :
    Local.rootValue D 1 z = Local.rootIncl D.p D.L (rootPow D (PadicInt.toZMod z)) := by
  rw [Local.rootPow_eq]
  unfold Local.rootValue
  apply congrArg Additive.ofMul
  change _ = ((Additive.toMul ((Local.rootLog (Local.zetaL_spec D)).symm
    (PadicInt.toZMod z)) : rootsOfUnity D.p D.L) : D.Lˣ)
  rw [Local.rootLog_symm_apply, (B0199.Moment.rootSystemP_spec D).1, pow_eq_pow_iff_modEq,
    ← (Local.zetaL_spec D).eq_orderOf, ← ZMod.natCast_eq_natCast_iff, toZModPow_one_val,
    ZMod.natCast_zmod_val]

theorem rootHom_mk {t : ℚ_[D.p]} (ht : ‖(D.p : ℚ_[D.p]) * t‖ ≤ 1) :
    Local.rootHom D (QuotientAddGroup.mk t) =
      Local.rootIncl D.p D.L (rootPow D (toZModP D.p ((D.p : ℚ_[D.p]) * t))) := by
  rw [Local.rootHom_apply, Local.rootOfUnityValue_mk D t 1 (Local.toPadicInt _ ht)
    (by rw [pow_one, Local.coe_toPadicInt]), rootValue_one, Local.toZMod_toPadicInt]

theorem rootIncl_rootPow_add (a b : ZMod D.p) :
    Local.rootIncl D.p D.L (rootPow D (a + b)) =
      Local.rootIncl D.p D.L (rootPow D a) + Local.rootIncl D.p D.L (rootPow D b) := by
  rw [Local.rootPow_eq, Local.rootPow_eq, Local.rootPow_eq, map_add, map_add]

theorem rootIncl_rootPow_sub (a b : ZMod D.p) :
    Local.rootIncl D.p D.L (rootPow D (a - b)) =
      Local.rootIncl D.p D.L (rootPow D a) - Local.rootIncl D.p D.L (rootPow D b) := by
  rw [Local.rootPow_eq, Local.rootPow_eq, Local.rootPow_eq, map_sub, map_sub]

theorem rootIncl_rootPow_smul (g : Gal(D.L/D.F)) (a : ZMod D.p) :
    Additive.ofMul (g • Additive.toMul (Local.rootIncl D.p D.L (rootPow D a))) =
      Local.rootIncl D.p D.L (rootPow D (cyclotomicModP D g * a)) := by
  have e : rootPow D (cyclotomicModP D g * a) =
      (g : (muModule D.p D.F D.L).G) • (rootPow D a : (muModule D.p D.F D.L).A) := by
    rw [Local.rootPow_eq, Local.rootPow_eq]
    apply (Local.rootLog (Local.zetaL_spec D)).injective
    rw [AddEquiv.apply_symm_apply, Local.rootLog_smul, AddEquiv.apply_symm_apply]
  rw [e]
  rfl

end B0199.Moment.Cube
