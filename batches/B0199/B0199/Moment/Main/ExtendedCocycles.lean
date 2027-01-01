module

public import B0199.Moment.Main.SelmerReductions
public import B0199.Moment.Main.GeneratingColumns

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem Z_pow_sub_lam_mem (T : Set (SpaceP D.p D.n)) (a : ℕ) {y : SpaceP D.p D.n}
    (hy : y ∈ Lat D T) : (D.Z ^ a) y - y - a • lam D y ∈ latPow D T 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hZ : ∀ z ∈ latPow D T 2, D.Z z ∈ latPow D T 2 :=
      latPow_map D T (lat_Z D T) (lam_commute_Z D).symm 2
    have h1 : ∀ z, lam D z = D.Z z - z := fun z => by
      rw [lam, LinearMap.sub_apply, one_apply_eq_self]
    have h2 : (lam D ^ 2) y = D.Z (D.Z y) - D.Z y - (D.Z y - y) := by
      rw [sq, mul_apply_eq_comp, h1, h1, map_sub]
    have h3 : (D.Z ^ (a + 1)) y = D.Z ((D.Z ^ a) y) := by
      rw [pow_succ', mul_apply_eq_comp]
    have e : (D.Z ^ (a + 1)) y - y - (a + 1) • lam D y =
        D.Z ((D.Z ^ a) y - y - a • lam D y) + a • (lam D ^ 2) y := by
      rw [h3, h2, h1]
      simp only [map_sub, map_nsmul, succ_nsmul, smul_sub]
      abel
    rw [e]
    exact add_mem (hZ _ ih) (nsmul_mem (show (lam D ^ 2) y ∈ latPow D T 2 from ⟨y, hy, rfl⟩) a)

theorem toResidue_Z_pow_two (T : Set (SpaceP D.p D.n)) (a : ℕ) (y : Lat D T) :
    toResidue T 2 ⟨(D.Z ^ a) y, lat_Z_pow D T a y y.2⟩ =
      toResidue T 2 y + scaleResidue D T 1 1 (a • toResidue T 1 y) := by
  have e : a • toResidue T 1 y = toResidue T 1 (a • y) :=
    (map_nsmul ((lamLat D T 1).mkQ) a y).symm
  rw [e, scaleResidue_toResidue, ← toResidue_add, toResidue_eq_iff]
  have h := Z_pow_sub_lam_mem T a y.2
  simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, pow_one, map_nsmul, sub_sub] using h

theorem scaleResidue_residueAct (T : Set (SpaceP D.p D.n)) (a k : ℕ) (g : Gal(D.L/D.F))
    (x : Residue D T k) :
    scaleResidue D T a k (residueAct D T k g x) =
      residueAct D T (k + a) g (scaleResidue D T a k x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [residueAct_toResidue, scaleResidue_toResidue, scaleResidue_toResidue,
    residueAct_toResidue]
  exact congrArg (toResidue T (k + a)) (Subtype.ext (lamPow_rho a g y))

theorem twistedAct_two_eq (T : Set (SpaceP D.p D.n)) (χ : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) (Y : Residue D T 2) :
    twistedAct D T 2 χ g Y = residueAct D T 2 g Y +
      scaleResidue D T 1 1 ((Multiplicative.toAdd (χ.1 g)).val •
        residueAct D T 1 g (residueMap D T (show 1 ≤ 2 by norm_num) Y)) := by
  obtain ⟨y, rfl⟩ := exists_toResidue T 2 Y
  rw [twistedAct_toResidue, residueMap_toResidue, residueAct_toResidue, residueAct_toResidue,
    ← toResidue_Z_pow_two]
  exact congrArg (toResidue T 2) (Subtype.ext (by
    show twistP D.p D.ρ D.Z χ.1 g y = _
    rw [twistP, mul_apply_eq_comp]))

theorem val_nsmul_sub (T : Set (SpaceP D.p D.n)) (u w : ZMod D.p) (x : Residue D T 1) :
    u.val • x - w.val • x = (u - w).val • x := by
  have e : ∀ a : ℤ_[D.p], a • x = (PadicInt.toZMod a).val • x := fun a => residue_smul_eq T a x
  have h1 := e ((u.val : ℤ_[D.p]) - (w.val : ℤ_[D.p]))
  rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_sub, map_natCast,
    map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
  exact h1

theorem val_nsmul_add (T : Set (SpaceP D.p D.n)) (u w : ZMod D.p) (x : Residue D T 1) :
    (u + w).val • x = u.val • x + w.val • x := by
  rw [ZMod.val_add, nsmul_mod_p, add_nsmul]

theorem refCocycle_column (d : LowDatum D) (g : Gal(D.L/D.F)) :
    residueMap D d.lattice (show 1 ≤ 2 by norm_num) (refCocycle d g) = d.column g :=
  (Classical.choose_spec (Classical.choose_spec d.2)).2 g

section Extended

variable (d : LowDatum D) (χ : PChar D.p D.F D.L) (θ : Gal(D.L/D.F) → Residue D d.lattice 2)

def charDiff (g : Gal(D.L/D.F)) : ZMod D.p :=
  Multiplicative.toAdd (χ.1 g) - Multiplicative.toAdd ((refChar d).1 g)

def refDiff (g : Gal(D.L/D.F)) : Residue D d.lattice 2 := θ g - refCocycle d g

def refQuotient (g : Gal(D.L/D.F)) : Residue D d.lattice 1 :=
  Function.invFun (scaleResidue D d.lattice 1 1) (refDiff d θ g)

def extendedCocycle (g : Gal(D.L/D.F)) : Residue D d.lattice 1 × ZMod D.p :=
  (refQuotient d θ g - (charDiff d χ g).val • d.column g, charDiff d χ g)

variable {d χ θ}

theorem charDiff_mul (g h : Gal(D.L/D.F)) :
    charDiff d χ (g * h) = charDiff d χ g + charDiff d χ h := by
  unfold charDiff
  rw [map_mul χ.1, map_mul (refChar d).1, toAdd_mul, toAdd_mul]
  ring

theorem mem_range_scaleResidue (T : Set (SpaceP D.p D.n)) {x : Residue D T 2}
    (hx : residueMap D T (show 1 ≤ 2 by norm_num) x = 0) :
    ∃ y, scaleResidue D T 1 1 y = x := by
  obtain ⟨z, rfl⟩ := exists_toResidue T 2 x
  rw [residueMap_toResidue, toResidue_eq_zero_iff] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨toResidue T 1 ⟨y, hy⟩, ?_⟩
  rw [scaleResidue_toResidue]
  exact congrArg (toResidue T 2) (Subtype.ext e)

theorem refDiff_residueMap (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) =
    d.column g) (g : Gal(D.L/D.F)) :
    residueMap D d.lattice (show 1 ≤ 2 by norm_num) (refDiff d θ g) = 0 := by
  unfold refDiff
  rw [map_sub, hcol, refCocycle_column, sub_self]

theorem scale_refQuotient (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) =
    d.column g) (g : Gal(D.L/D.F)) :
    scaleResidue D d.lattice 1 1 (refQuotient d θ g) = refDiff d θ g :=
  Function.invFun_eq (mem_range_scaleResidue d.lattice (refDiff_residueMap hcol g))

theorem refDiff_mul (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (g h : Gal(D.L/D.F)) :
    refDiff d θ (g * h) = refDiff d θ g + residueAct D d.lattice 2 g (refDiff d θ h) +
      scaleResidue D d.lattice 1 1 ((charDiff d χ g).val •
        residueAct D d.lattice 1 g (d.column h)) := by
  have hc := (refCocycle_mem d).2.1
  unfold refDiff
  rw [hθ.2.1 g h, hc g h, twistedAct_two_eq, twistedAct_two_eq, hcol, refCocycle_column,
    map_sub]
  have e := val_nsmul_sub d.lattice (Multiplicative.toAdd (χ.1 g))
    (Multiplicative.toAdd ((refChar d).1 g)) (residueAct D d.lattice 1 g (d.column h))
  unfold charDiff
  rw [← e, map_sub]
  abel

theorem refQuotient_mul (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (g h : Gal(D.L/D.F)) :
    refQuotient d θ (g * h) = refQuotient d θ g + residueAct D d.lattice 1 g (refQuotient d θ h) +
      (charDiff d χ g).val • residueAct D d.lattice 1 g (d.column h) := by
  apply scaleResidue_injective d.lattice
  rw [map_add, map_add, scale_refQuotient hcol, scale_refQuotient hcol, scaleResidue_residueAct,
    scale_refQuotient hcol, refDiff_mul hθ hcol]

theorem extendedCocycle_mul (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (g h : Gal(D.L/D.F)) :
    extendedCocycle d χ θ (g * h) =
      extendedCocycle d χ θ g + extendedAction d g (extendedCocycle d χ θ h) := by
  apply Prod.ext
  · show refQuotient d θ (g * h) - (charDiff d χ (g * h)).val • d.column (g * h) =
      (refQuotient d θ g - (charDiff d χ g).val • d.column g) +
        (residueAct D d.lattice 1 g (refQuotient d θ h - (charDiff d χ h).val • d.column h) -
          (charDiff d χ h).val • d.column g)
    rw [refQuotient_mul hθ hcol, charDiff_mul, (column_isLowColumn d).2.1 g h,
      val_nsmul_add, map_sub, map_nsmul, smul_add, smul_add]
    abel
  · exact charDiff_mul g h

theorem extendedCocycle_eq_iff
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (hcol' : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ' g) = d.column g)
    (e : extendedCocycle d χ θ = extendedCocycle d χ θ') : θ = θ' := by
  funext g
  have h1 := congrArg (fun z => (z g).1) e
  simp only [extendedCocycle] at h1
  have h2 : refQuotient d θ g = refQuotient d θ' g := sub_left_injective h1
  have h3 := congrArg (scaleResidue D d.lattice 1 1) h2
  rw [scale_refQuotient hcol, scale_refQuotient hcol'] at h3
  unfold refDiff at h3
  exact sub_left_injective h3

theorem isLocallyConstant_extendedCocycle (hθ : θ ∈ representatives D d.lattice 2 χ) :
    IsLocallyConstant (extendedCocycle d χ θ) := by
  have hc := (refCocycle_mem d).1
  have hχ : IsLocallyConstant fun g => Multiplicative.toAdd (χ.1 g) := χ.2.comp _
  have hχ₀ : IsLocallyConstant fun g => Multiplicative.toAdd ((refChar d).1 g) :=
    (refChar d).2.comp _
  have hdiff : IsLocallyConstant (charDiff d χ) := hχ.comp₂ hχ₀ fun x y => x - y
  have hq : IsLocallyConstant (refQuotient d θ) := by
    unfold refQuotient refDiff
    exact (hθ.1.comp₂ hc fun x y => x - y).comp (Function.invFun (scaleResidue D d.lattice 1 1))
  have hv := (column_isLowColumn d).1
  unfold extendedCocycle
  exact (hq.comp₂ (hdiff.comp₂ hv fun a x => a.val • x) fun x y => x - y).comp₂ hdiff Prod.mk

end Extended

end B0199.Moment
