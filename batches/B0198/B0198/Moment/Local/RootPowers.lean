module

public import B0198.Moment.Local.PairingLawsProof

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment
open B0198.RamifiedCharacters (pow_val_add pow_val_mul pow_val_natCast)

variable {D : Datum}

noncomputable def rootPow (D : Datum) (K : ℕ) (e : ZMod (2 ^ K)) : Additive D.Lˣ :=
  Additive.ofMul (rootSystem D.L K ^ e.val)

theorem rootSystem_pow_one (K : ℕ) : rootSystem D.L K ^ (2 ^ K) = 1 := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  exact (rootSystem_spec D.L K).1.pow_eq_one

theorem rootSystem_compat (N m : ℕ) : rootSystem D.L (N + m) ^ (2 ^ m) = rootSystem D.L N := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  induction m with
  | zero => rw [pow_zero, pow_one, Nat.add_zero]
  | succ m ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc, (rootSystem_spec D.L (N + m)).2, ih]

theorem rootPow_add (K : ℕ) (e f : ZMod (2 ^ K)) :
    rootPow D K (e + f) = rootPow D K e + rootPow D K f := by
  have : NeZero (2 ^ K : ℕ) := ⟨by positivity⟩
  unfold rootPow
  rw [pow_val_add (rootSystem_pow_one K), ofMul_mul]

theorem rootPow_sub (K : ℕ) (e f : ZMod (2 ^ K)) :
    rootPow D K (e - f) = rootPow D K e - rootPow D K f := by
  rw [eq_sub_iff_add_eq, ← rootPow_add, sub_add_cancel]

theorem rootPow_smul (K : ℕ) (g : Gal(D.L/D.F)) (e : ZMod (2 ^ K)) :
    (g • (rootPow D K e).toMul : D.Lˣ) =
      (rootPow D K (PadicInt.toZModPow K (B0198.Twists.cyclotomic D.L g) * e)).toMul := by
  have : NeZero (2 ^ K : ℕ) := ⟨by positivity⟩
  unfold rootPow
  rw [toMul_ofMul, toMul_ofMul, smul_pow', cyclotomic_root, pow_val_mul (rootSystem_pow_one K)]

theorem rootPow_shift (N m : ℕ) (t : ℤ_[2]) :
    rootPow D N (PadicInt.toZModPow N t) =
      rootPow D (N + m) (PadicInt.toZModPow (N + m) (2 ^ m * t)) := by
  have : NeZero (2 ^ N : ℕ) := ⟨by positivity⟩
  have : NeZero (2 ^ (N + m) : ℕ) := ⟨by positivity⟩
  set s := (PadicInt.toZModPow (N + m) t).val
  have hs : PadicInt.toZModPow (N + m) t = (s : ZMod (2 ^ (N + m))) :=
    (ZMod.natCast_zmod_val _).symm
  have hN : PadicInt.toZModPow N t = (s : ZMod (2 ^ N)) := by
    rw [← PadicInt.cast_toZModPow N (N + m) (Nat.le_add_right N m), hs,
      ZMod.cast_natCast (pow_dvd_pow 2 (Nat.le_add_right N m))]
  unfold rootPow
  congr 1
  rw [hN, map_mul, hs, map_pow, map_ofNat, show (2 : ZMod (2 ^ (N + m))) ^ m * (s : ZMod _) =
    ((2 ^ m * s : ℕ) : ZMod (2 ^ (N + m))) by push_cast; ring,
    pow_val_natCast (rootSystem_pow_one N), pow_val_natCast (rootSystem_pow_one (N + m)),
    pow_mul, rootSystem_compat]

theorem rootPow_boundary (K : ℕ) (H : Subgroup Gal(D.L/D.F)) (b : H → ZMod (2 ^ K))
    (hb : IsLocallyConstant b)
    (c : ((B0198.Cohomology.unitsModule D.F D.L).restrict H).Two)
    (hc : ∀ g h : H, c g h = rootPow D K (b g +
      PadicInt.toZModPow K (B0198.Twists.cyclotomic D.L g.1) * b h - b (g * h))) :
    B0198.Cohomology.IsBoundary c := by
  refine ⟨fun g => rootPow D K (b g), hb.comp (rootPow D K), fun g h => ?_⟩
  refine Eq.trans ?_ (hc g h).symm
  rw [rootPow_sub, rootPow_add]
  congr 2
  exact congrArg Additive.ofMul (rootPow_smul K g.1 (b h))

end B0198.Moment.Local
