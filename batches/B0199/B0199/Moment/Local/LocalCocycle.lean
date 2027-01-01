module

public import B0199.Moment.Local.GlobalEvaluation

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Torsion

theorem toZModP_neg {x : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) : Cube.toZModP D.p (-x) = -Cube.toZModP D.p x := by
  have h := toZModP_intCast_mul (D := D) (-1) hx
  push_cast at h
  simp only [neg_one_mul] at h
  exact h

theorem toZModP_sub {x y : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Cube.toZModP D.p (x - y) = Cube.toZModP D.p x - Cube.toZModP D.p y := by
  have hy' : ‖-y‖ ≤ 1 := by rwa [norm_neg]
  rw [sub_eq_add_neg, toZModP_add hx hy', toZModP_neg hy, ← sub_eq_add_neg]

theorem norm_sub_le_one {x y : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  have hy' : ‖-y‖ ≤ 1 := by rwa [norm_neg]
  rw [sub_eq_add_neg]
  exact norm_add_le_one hx hy'

@[expose] def toPadicInt (x : ℚ_[D.p]) (hx : ‖x‖ ≤ 1) : ℤ_[D.p] :=
  ⟨x, (PadicInt.mem_subring_iff (p := D.p)).mpr hx⟩

theorem coe_toPadicInt (x : ℚ_[D.p]) (hx : ‖x‖ ≤ 1) : (toPadicInt x hx : ℚ_[D.p]) = x := rfl

theorem toZMod_toPadicInt (x : ℚ_[D.p]) (hx : ‖x‖ ≤ 1) :
    PadicInt.toZMod (toPadicInt x hx) = Cube.toZModP D.p x :=
  (toZModP_coe (toPadicInt x hx)).symm

end Torsion

section Lattice

variable {T : Set (SpaceP D.p D.n)}

theorem scaledInv2_lat (hOC : Algebra.OperatorCoefficients) (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    ∀ x ∈ Lat D T, ((D.p : ℚ_[D.p]) • lamInvP D ^ 2) x ∈ Lat D T := by
  have hp : D.p.Prime := Fact.out
  have hp3 : 3 ≤ D.p := by
    have := hp.two_le
    have := D.odd
    omega
  obtain ⟨-, -, ⟨u, huT, -, -, hu⟩, -, -⟩ :=
    hOC D.p D.n D.Z (Lat D T).toAddSubgroup D.cyclotomic (lat_toAddSubgroup_stable D T hT)
  intro x hx
  have hx' : x ∈ (Lat D T).toAddSubgroup.map u.toAddMonoidHom := by rw [huT]; exact hx
  obtain ⟨y, hy, rfl⟩ := hx'
  have e : ((D.p : ℚ_[D.p]) • lamInvP D ^ 2) (u y) = (lam D ^ (D.p - 3)) y := by
    have h1 : (D.p : ℚ_[D.p]) • u = lam D ^ (D.p - 1) := hu.symm
    rw [LinearMap.smul_apply, ← map_smul, ← LinearMap.smul_apply, h1]
    change (lamInvP D ^ 2) ((lam D ^ (D.p - 1)) y) = _
    rw [show D.p - 1 = 2 + (D.p - 3) by omega, pow_add, mul_apply_eq_comp,
      lamInvP_pow_lam_pow]
  change ((D.p : ℚ_[D.p]) • lamInvP D ^ 2) (u y) ∈ Lat D T
  rw [e]
  exact lat_lam_pow D T _ y hy

end Lattice

section Rep

variable (d) in
@[expose] noncomputable def cupRep (X Y : Cube.BoolVal D m) : ℚ_[D.p] :=
  ∑ ε : Algebra.Cube (Cube.Position m),
    (((-1 : ℤ) ^ (Fintype.card (Cube.Position m) - (Algebra.cornerSet ε).card) : ℤ) : ℚ_[D.p]) *
      D.β (formScale D d.lattice ((lamInvP D ^ (m + 1)) (X ε))) (Y ε)

theorem topPairing_mk (X Y : Cube.BoolVal D m) :
    Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m X Y =
      QuotientAddGroup.mk (cupRep d X Y) := by
  unfold Algebra.topPairing cupRep
  change _ = QuotientAddGroup.mk' _ _
  rw [map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [levelPairing_cube, ← zsmul_eq_mul, map_zsmul]
  rfl

theorem cupRep_add_left (X X' Y : Cube.BoolVal D m) :
    cupRep d (fun ε => X ε + X' ε) Y = cupRep d X Y + cupRep d X' Y := by
  simp only [cupRep, map_add, LinearMap.add_apply, mul_add, sum_add_distrib]

theorem cupRep_sub_left (X X' Y : Cube.BoolVal D m) :
    cupRep d (fun ε => X ε - X' ε) Y = cupRep d X Y - cupRep d X' Y := by
  simp only [cupRep, map_sub, LinearMap.sub_apply, mul_sub, sum_sub_distrib]

theorem cupRep_add_right (X Y Y' : Cube.BoolVal D m) :
    cupRep d X (fun ε => Y ε + Y' ε) = cupRep d X Y + cupRep d X Y' := by
  simp only [cupRep, map_add, mul_add, sum_add_distrib]

theorem cupRep_sub_right (X Y Y' : Cube.BoolVal D m) :
    cupRep d X (fun ε => Y ε - Y' ε) = cupRep d X Y - cupRep d X Y' := by
  simp only [cupRep, map_sub, mul_sub, sum_sub_distrib]

variable (Q : Cube.CubeData D d m)

theorem cupRep_action (g : Gal(D.L/D.F)) (X Y : Cube.BoolVal D m) :
    cupRep d (Q.cubeAction g X) (Q.cubeAction g Y) =
      (cyclotomicP D.p D.L g : ℚ_[D.p]) * cupRep d X Y := by
  unfold cupRep Cube.CubeData.cubeAction
  rw [mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [beta_twist d (Q.χ ε) g (m + 1) (X ε) (Y ε)]
  ring

theorem cubeAction_mul (g h : Gal(D.L/D.F)) (X : Cube.BoolVal D m) :
    Q.cubeAction (g * h) X = Q.cubeAction g (Q.cubeAction h X) := by
  funext ε
  exact B0199.Moment.twist_mul D (Q.χ ε) g h (X ε)

theorem cubeAction_add (g : Gal(D.L/D.F)) (X Y : Cube.BoolVal D m) :
    Q.cubeAction g (fun ε => X ε + Y ε) = fun ε => Q.cubeAction g X ε + Q.cubeAction g Y ε := by
  funext ε
  exact map_add _ _ _

theorem cubeAction_sub (g : Gal(D.L/D.F)) (X Y : Cube.BoolVal D m) :
    Q.cubeAction g (fun ε => X ε - Y ε) = fun ε => Q.cubeAction g X ε - Q.cubeAction g Y ε := by
  funext ε
  exact map_sub _ _ _

variable (hOC : Algebra.OperatorCoefficients)
include hOC

include Q in
theorem cupRep_high {X Y : Cube.BoolVal D m}
    (hX : ∀ ε, X ε ∈ latPow D d.lattice (m - 1)) (hY : ∀ ε, Y ε ∈ Lat D d.lattice) :
    ‖(D.p : ℚ_[D.p]) * cupRep d X Y‖ ≤ 1 := by
  have hT := lattice_stable d
  have hm := Q.three_le
  unfold cupRep
  rw [mul_sum]
  refine norm_sum_le_one _ _ fun ε _ => ?_
  obtain ⟨x, hx, e⟩ := hX ε
  have e2 : (lamInvP D ^ (m + 1)) (X ε) = (lamInvP D ^ 2) x := by
    rw [← e]
    change (lamInvP D ^ (m + 1)) ((lam D ^ (m - 1)) x) = _
    rw [show m + 1 = 2 + (m - 1) by omega, pow_add, mul_apply_eq_comp, lamInvP_pow_lam_pow]
  have h := formScale_integral hT (scaledInv2_lat hOC hT x hx) (hY ε)
  rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [e2, show (D.p : ℚ_[D.p]) * ((((-1 : ℤ) ^ (Fintype.card (Cube.Position m) -
      (Algebra.cornerSet ε).card) : ℤ) : ℚ_[D.p]) * D.β (formScale D d.lattice ((lamInvP D ^ 2) x))
      (Y ε)) = (((-1 : ℤ) ^ (Fintype.card (Cube.Position m) - (Algebra.cornerSet ε).card) : ℤ) :
      ℚ_[D.p]) * ((D.p : ℚ_[D.p]) * D.β (formScale D d.lattice ((lamInvP D ^ 2) x)) (Y ε)) by
    ring]
  exact norm_intCast_mul_le_one _ ((PadicInt.mem_subring_iff (p := D.p)).mp h)

omit hOC in
theorem cupRep_deep {X Y : Cube.BoolVal D m}
    (hX : ∀ ε, X ε ∈ latPow D d.lattice (m + 1)) (hY : ∀ ε, Y ε ∈ Lat D d.lattice) :
    ‖cupRep d X Y‖ ≤ 1 := by
  have hT := lattice_stable d
  unfold cupRep
  refine norm_sum_le_one _ _ fun ε _ => ?_
  obtain ⟨x, hx, e⟩ := hX ε
  have e2 : (lamInvP D ^ (m + 1)) (X ε) = x := by
    rw [← e]
    exact lamInvP_pow_lam_pow (m + 1) x
  rw [e2]
  exact norm_intCast_mul_le_one _ ((PadicInt.mem_subring_iff (p := D.p)).mp
    (formScale_integral hT hx (hY ε)))

include Q in
theorem torsionValue_cupRep {X Y : Cube.BoolVal D m}
    (hX : ∀ ε, X ε ∈ latPow D d.lattice (m - 1)) (hY : ∀ ε, Y ε ∈ Lat D d.lattice) :
    Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m X Y) =
      Cube.toZModP D.p ((D.p : ℚ_[D.p]) * cupRep d X Y) := by
  rw [topPairing_mk, torsionValue_mk (cupRep_high Q hOC hX hY)]

end Rep

section Cocycle

variable {Q : Cube.CubeData D d m} {K : Cube.ControlData D d m}
  {C : Gal(D.L/D.F) → Cube.BoolVal D m} {v : B0198.Arithmetic.Place D.F}
  {Cl : decomposition D.L v → Cube.BoolVal D m}

theorem interpolant_mem (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl) (g : decomposition D.L v)
    (ε : Algebra.Cube (Cube.Position m)) : Cl g ε ∈ Lat D d.lattice :=
  mem_of_normalised (hCl.2.1 g) ε

theorem difference_high (hGL : Cube.IsGlobalLift Q K C)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl) (g : decomposition D.L v)
    (ε : Algebra.Cube (Cube.Position m)) :
    C g ε - Cl g ε ∈ latPow D d.lattice (m - 1) := by
  have h1 := global_mem hGL g ε
  have h2 := interpolant_mem hCl g ε
  have h : Cube.toResidue D d.lattice (m - 1) (C g ε) =
      Cube.toResidue D d.lattice (m - 1) (Cl g ε) := by rw [hGL.2.2.1, hCl.2.2.2.2]
  rw [toResidue_of_mem h1, toResidue_of_mem h2, mk_eq_mk_iff] at h
  exact h

theorem interpolant_defect (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl)
    (g h : decomposition D.L v) (ε : Algebra.Cube (Cube.Position m)) :
    Cl g ε + Q.cubeAction g (Cl h) ε - Cl (g * h) ε ∈ latPow D d.lattice (m + 1) := by
  obtain ⟨y, hy, e⟩ := hCl.2.2.1 g h ε
  refine ⟨-y, neg_mem hy, ?_⟩
  change (lam D ^ (m + 1)) (-y) = _
  rw [map_neg, ← e]
  unfold Cube.CubeData.cubeAction
  abel

variable (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
  (hBR : Algebra.BooleanExpansion) (hCI : Algebra.CochainIdentity)
include hBC hOC hBR hCI

theorem jv_cocycle (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl) (g h k : decomposition D.L v) :
    cyclotomicModP D g * Cube.JvValue Q K C v Cl h k - Cube.JvValue Q K C v Cl (g * h) k +
      Cube.JvValue Q K C v Cl g (h * k) - Cube.JvValue Q K C v Cl g h = 0 := by
  have hT := lattice_stable d
  have hm := Q.three_le
  set X : decomposition D.L v → Cube.BoolVal D m := fun g ε => C g ε - Cl g ε with hXdef
  have hXh : ∀ g ε, X g ε ∈ latPow D d.lattice (m - 1) := difference_high hGL hCl
  have hAC : ∀ (g : Gal(D.L/D.F)) (k : Gal(D.L/D.F)) ε, Q.cubeAction g (C k) ε ∈ Lat D d.lattice :=
    fun g k ε => lat_twist D d.lattice _ g _ (global_mem hGL k ε)
  have hP : ∀ g h : decomposition D.L v, Cube.torsionValue D.p (Algebra.topPairing
      (Cube.scaledForm D d.lattice) D.Z m (X g) (Q.cubeAction g (C h))) =
      Cube.toZModP D.p ((D.p : ℚ_[D.p]) * cupRep d (X g) (Q.cubeAction g (C h))) :=
    fun g h => torsionValue_cupRep Q hOC (hXh g) (hAC g h)
  have hJ : ∀ g h : decomposition D.L v, Cube.JvValue Q K C v Cl g h =
      Cube.toZModP D.p ((D.p : ℚ_[D.p]) * cupRep d (X g) (Q.cubeAction g (C h))) -
        Hval Q K g h := fun g h => by
    rw [← hP]
    rfl
  have hdC : Cube.toZModP D.p ((D.p : ℚ_[D.p]) *
      cupRep d (dCube Q C g h) (Q.cubeAction (g * h) (C k))) =
      cyclotomicModP D g * Hval Q K h k - Hval Q K (g * h) k + Hval Q K g (h * k) -
        Hval Q K g h := by
    rw [← torsionValue_cupRep Q hOC (fun ε => lamPowSet_iff.mp (dCube_high hGL g h ε))
      (hAC _ k)]
    exact global_identity hBC hOC hBR hCI hGL hRH g h k
  have hdCl : ‖cupRep d (fun ε => Cl g ε + Q.cubeAction g (Cl h) ε - Cl (g * h) ε)
      (Q.cubeAction (g * h) (C k))‖ ≤ 1 :=
    cupRep_deep (interpolant_defect hCl g h) (hAC _ k)
  have hAdC : ∀ ε, Q.cubeAction g (dCube Q C h k) ε ∈ latPow D d.lattice (m - 1) := fun ε =>
    latPow_map D d.lattice (lat_twist D d.lattice _ g) (twist_commute_lam D _ g) (m - 1) _
      (lamPowSet_iff.mp (dCube_high hGL h k ε))
  have hthird : Cube.toZModP D.p ((D.p : ℚ_[D.p]) *
      cupRep d (X g) (Q.cubeAction g (dCube Q C h k))) = 0 := by
    rw [← torsionValue_cupRep Q hOC (hXh g) (fun ε => latPow_le_lat D d.lattice _ (hAdC ε)),
      topPairing_high hBR hT hm (card_position hm) _ _
        (fun ε => latPow_le_lat D d.lattice _ (hXh g ε))
        (fun ε => latPow_le_lat D d.lattice _ (hAdC ε)) (fun ε => lamPowSet_iff.mpr (hXh g ε))
        (fun ε => lamPowSet_iff.mpr (hAdC ε)), torsionValue_zero]
  have hleib : (cyclotomicP D.p D.L g.1 : ℚ_[D.p]) * cupRep d (X h) (Q.cubeAction h (C k)) -
      cupRep d (X (g * h)) (Q.cubeAction (g * h) (C k)) +
      cupRep d (X g) (Q.cubeAction g (C (h * k))) - cupRep d (X g) (Q.cubeAction g (C h)) =
      cupRep d (dCube Q C g h) (Q.cubeAction (g * h) (C k)) -
        cupRep d (fun ε => Cl g ε + Q.cubeAction g (Cl h) ε - Cl (g * h) ε)
          (Q.cubeAction (g * h) (C k)) -
        cupRep d (X g) (Q.cubeAction g (dCube Q C h k)) := by
    have e1 : (cyclotomicP D.p D.L g.1 : ℚ_[D.p]) * cupRep d (X h) (Q.cubeAction h (C k)) =
        cupRep d (Q.cubeAction g (X h)) (Q.cubeAction (g * h) (C k)) := by
      rw [cubeAction_mul, cupRep_action]
    have e2 : Q.cubeAction g (C (h * k)) = fun ε => Q.cubeAction g (C h) ε +
        Q.cubeAction (g * h) (C k) ε - Q.cubeAction g (dCube Q C h k) ε := by
      funext ε
      unfold dCube
      rw [cubeAction_mul]
      unfold Cube.CubeData.cubeAction
      rw [map_sub, map_add]
      abel
    rw [e1, e2]
    unfold dCube
    simp only [hXdef, Subgroup.coe_mul, cubeAction_sub, cubeAction_add, cupRep_add_left,
      cupRep_sub_left, cupRep_add_right, cupRep_sub_right]
    ring
  have hb1 := cupRep_high Q hOC (hXh h) (hAC h k)
  have hb2 := cupRep_high Q hOC (hXh (g * h)) (hAC (g * h) k)
  have hb3 := cupRep_high Q hOC (hXh g) (hAC g (h * k))
  have hb4 := cupRep_high Q hOC (hXh g) (hAC g h)
  have hb5 := cupRep_high Q hOC (fun ε => lamPowSet_iff.mp (dCube_high hGL g h ε))
    (hAC ((g : Gal(D.L/D.F)) * h) k)
  have hb6 := cupRep_high Q hOC (hXh g) (fun ε => latPow_le_lat D d.lattice _ (hAdC ε))
  have hb7 : ‖(D.p : ℚ_[D.p]) * cupRep d (fun ε => Cl g ε + Q.cubeAction g (Cl h) ε -
      Cl (g * h) ε) (Q.cubeAction (g * h) (C k))‖ ≤ 1 := norm_p_mul_le_one hdCl
  have key : (cyclotomicP D.p D.L g.1) * toPadicInt _ hb1 - toPadicInt _ hb2 + toPadicInt _ hb3 -
      toPadicInt _ hb4 = toPadicInt _ hb5 - toPadicInt _ hb7 - toPadicInt _ hb6 := by
    apply PadicInt.ext
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, coe_toPadicInt]
    linear_combination (D.p : ℚ_[D.p]) * hleib
  have key' := congrArg PadicInt.toZMod key
  simp only [map_sub, map_add, map_mul, toZMod_toPadicInt] at key'
  rw [hdC, toZModP_p_mul hdCl, hthird,
    show cyclotomicModP D g = PadicInt.toZMod (cyclotomicP D.p D.L g.1) from rfl] at key'
  rw [hJ, hJ, hJ, hJ]
  change PadicInt.toZMod (cyclotomicP D.p D.L g.1) * _ - _ + _ - _ = 0
  linear_combination key'

end Cocycle

end B0199.Moment.Local
