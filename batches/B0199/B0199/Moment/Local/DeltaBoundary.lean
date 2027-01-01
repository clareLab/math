module

public import B0199.Moment.Local.DeltaInterpolant

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

section Invariance

theorem cupRep_deep_right {X Y : Cube.BoolVal D m} (hX : ∀ ε, X ε ∈ Lat D d.lattice)
    (hY : ∀ ε, Y ε ∈ latPow D d.lattice (m + 1)) : ‖cupRep d X Y‖ ≤ 1 := by
  have hT := lattice_stable d
  have hca : Commute (formScale D d.lattice) (adjLam D) :=
    ((formScale_commute_Z hT).pow_right (D.p - 1)).sub_right (Commute.one_right _)
  unfold cupRep
  refine norm_sum_le_one _ _ fun ε _ => ?_
  obtain ⟨z, hz, e⟩ := hY ε
  have e' : Y ε = (lam D ^ (m + 1)) z := e.symm
  have h : D.β (formScale D d.lattice ((lamInvP D ^ (m + 1)) (X ε))) (Y ε) ∈
      PadicInt.subring D.p := by
    rw [e', beta_lam_pow_right, ← mul_apply_eq_comp, ← (hca.pow_right (m + 1)).eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp (adjLam D ^ (m + 1)), adjLam_pow_mul]
    exact formScale_integral hT (lat_neg_Z_pow (m + 1) (hX ε)) hz
  exact norm_intCast_mul_le_one _ ((PadicInt.mem_subring_iff (p := D.p)).mp h)

theorem topPairing_congr {X X' Y Y' : Cube.BoolVal D m} (hX : ∀ ε, X ε ∈ Lat D d.lattice)
    (hY' : ∀ ε, Y' ε ∈ Lat D d.lattice) (hXX : CubeCong d (m + 1) X' X)
    (hYY : CubeCong d (m + 1) Y' Y) :
    Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m X' Y' =
      Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m X Y := by
  rw [topPairing_mk, topPairing_mk, QuotientAddGroup.eq]
  have e1 : cupRep d X' Y' = cupRep d (fun ε => X' ε - X ε) Y' + cupRep d X Y' := by
    rw [cupRep_sub_left]
    ring
  have e2 : cupRep d X Y' = cupRep d X (fun ε => Y' ε - Y ε) + cupRep d X Y := by
    rw [cupRep_sub_right]
    ring
  have h1 := cupRep_deep (d := d) hXX hY'
  have h2 := cupRep_deep_right (d := d) hX hYY
  rw [e1, e2]
  have e3 : -(cupRep d (fun ε => X' ε - X ε) Y' + (cupRep d X (fun ε => Y' ε - Y ε) +
      cupRep d X Y)) + cupRep d X Y = -(cupRep d (fun ε => X' ε - X ε) Y' +
      cupRep d X (fun ε => Y' ε - Y ε)) := by ring
  rw [e3]
  exact neg_mem (add_mem ((PadicInt.mem_subring_iff (p := D.p)).mpr h1)
    ((PadicInt.mem_subring_iff (p := D.p)).mpr h2))

variable {u : Gal(D.L/D.F)} (hu_chi : ∀ ε, (Q.χ ε).1 u = 1)
  (hu_tw : ∀ ε, ∀ x ∈ Lat D d.lattice,
    twistP D.p D.ρ D.Z (Q.χ ε).1 u x - x ∈ latPow D d.lattice (m + 1))

include hu_chi in
theorem eta_of_chi (s : Cube.Position m) : Q.η s u = 0 := by
  classical
  set ε : Algebra.Cube (Cube.Position m) := fun x => decide (x = s)
  have hc : Algebra.cornerSet ε = {s} := by
    ext x
    simp [Algebra.cornerSet, ε]
  have h := Q.char_eq ε u
  rw [hc, sum_singleton, hu_chi ε, hu_chi (fun _ => false), toAdd_one, zero_add] at h
  exact h.symm

include hu_chi hu_tw in
theorem residueAct_of_fix (x : Residue D d.lattice 1) : residueAct D d.lattice 1 u x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk ⟨D.ρ u y, lat_rho D d.lattice u y y.2⟩ : Residue D d.lattice 1) =
    Submodule.Quotient.mk y
  rw [mk_eq_mk_iff]
  have h := hu_tw (fun _ => false) y y.2
  have e : twistP D.p D.ρ D.Z (Q.χ fun _ => false).1 u y = D.ρ u y := by
    rw [twistP, hu_chi, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
  rw [e] at h
  exact latPow_mono D d.lattice (by omega) h

include hu_chi hu_tw in
theorem prefixAct_of_fix (f : PrefixRingP D d.lattice (m - 2)) : Q.prefixAct u f = f := by
  funext J
  change ∑ I ∈ J.powerset, (∏ i ∈ I, Q.η (Sum.inl i) u).val •
    residueAct D d.lattice 1 u (f (J \ I)) = f J
  rw [sum_eq_single ∅]
  · rw [prod_empty, sdiff_empty, ZMod.val_one, one_smul, residueAct_of_fix hu_chi hu_tw]
  · intro I _ hI
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hI
    rw [prod_eq_zero hi (eta_of_chi hu_chi _), ZMod.val_zero, zero_smul]
  · intro h
    exact absurd (empty_mem_powerset J) h

variable (hRH : Cube.ValueHyp Q C K)
  (hu_inv : ∀ g, C (g * u) = C g ∧ K.ZA (g * u) = K.ZA g ∧ K.ZB (g * u) = K.ZB g)
include hRH hu_inv

omit hu_chi hu_tw in
theorem coeff_of_fix (g : Gal(D.L/D.F)) : K.coeff (g * u) = K.coeff g := by
  funext J
  rw [← hRH.1, ← hRH.1, (hu_inv g).1]

omit hu_chi hu_tw in
theorem data_of_fix (g : Gal(D.L/D.F)) :
    K.F (g * u) = K.F g ∧ K.Y (g * u) = K.Y g ∧ K.Z (g * u) = K.Z g ∧
      K.mixed (g * u) = K.mixed g ∧ K.α (g * u) = K.α g ∧ K.u (g * u) = K.u g ∧
      K.v' (g * u) = K.v' g := by
  have hr := coeff_of_fix hRH hu_inv g
  have hA := (hu_inv g).2.1
  have hB := (hu_inv g).2.2
  simp only [Cube.ControlData.ZA, Cube.ControlData.ZB, Prod.mk.injEq] at hA hB
  refine ⟨funext fun J => ?_, funext fun J => ?_, funext fun J => ?_, funext fun J => ?_,
    hA.1, neg_inj.mp hA.2.2, neg_inj.mp hB.2.2⟩
  · rw [← coeff_emb, ← coeff_emb, hr]
  · rw [← coeff_insertA, ← coeff_insertA, hr]
  · rw [← coeff_insertB, ← coeff_insertB, hr]
  · rw [← coeff_insertAB, ← coeff_insertAB, hr]

include hu_chi hu_tw in
theorem hval_first (g h : Gal(D.L/D.F)) : Hval Q K (g * u) h = Hval Q K g h := by
  obtain ⟨hF, hY, hZ, hmx, hα, huu, hv⟩ := data_of_fix hRH hu_inv g
  have hP : ∀ f, Q.prefixAct (g * u) f = Q.prefixAct g f := fun f => by
    rw [prefixAct_mul, prefixAct_of_fix hu_chi hu_tw]
  unfold Hval Cube.cochainH
  rw [hF, hY, hZ, hmx, hα, huu, hv, hP, hP]

omit hu_chi hu_tw in
theorem hval_second (g h : Gal(D.L/D.F)) : Hval Q K g (h * u) = Hval Q K g h := by
  obtain ⟨hF, hY, -, -, -, -, hv⟩ := data_of_fix hRH hu_inv h
  unfold Hval Cube.cochainH
  rw [hF, hY, hv]

variable {v : B0198.Arithmetic.Place D.F} {Cl : decomposition D.L v → Cube.BoolVal D m}

include hu_chi hu_tw in
theorem jv_first (hGL : Cube.IsGlobalLift Q K C) (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl)
    {g g' : decomposition D.L v} (hg' : g'.1 = g.1 * u) (hc : CubeCong d (m + 1) (Cl g') (Cl g))
    (h : decomposition D.L v) : Cube.JvValue Q K C v Cl g' h = Cube.JvValue Q K C v Cl g h := by
  change Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m
    (fun ε => C g'.1 ε - Cl g' ε) (Q.cubeAction g'.1 (C h.1))) - Hval Q K g'.1 h.1 =
    Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m
    (fun ε => C g.1 ε - Cl g ε) (Q.cubeAction g.1 (C h.1))) - Hval Q K g.1 h.1
  rw [hg', hval_first hu_chi hu_tw hRH hu_inv, (hu_inv g.1).1]
  congr 2
  refine topPairing_congr (fun ε => sub_mem (global_mem hGL g.1 ε) (interpolant_mem hCl g ε))
    (fun ε => lat_twist D d.lattice _ _ _ (global_mem hGL h.1 ε)) (fun ε => ?_) ?_
  · rw [sub_sub_sub_cancel_left, ← neg_sub]
    exact neg_mem (hc ε)
  · intro ε
    have e : Q.cubeAction (g.1 * u) (C h.1) ε - Q.cubeAction g.1 (C h.1) ε =
        twistP D.p D.ρ D.Z (Q.χ ε).1 g.1
          (twistP D.p D.ρ D.Z (Q.χ ε).1 u (C h.1 ε) - C h.1 ε) := by
      unfold Cube.CubeData.cubeAction
      rw [B0199.Moment.twist_mul D, map_sub]
    rw [e]
    exact twist_latPow d.lattice (m + 1) (Q.χ ε) g.1 (hu_tw ε _ (global_mem hGL h.1 ε))

omit hu_chi hu_tw in
theorem jv_second {h h' : decomposition D.L v} (hh' : h'.1 = h.1 * u)
    (g : decomposition D.L v) : Cube.JvValue Q K C v Cl g h' = Cube.JvValue Q K C v Cl g h := by
  change Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m
    (fun ε => C g.1 ε - Cl g ε) (Q.cubeAction g.1 (C h'.1))) - Hval Q K g.1 h'.1 =
    Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m
    (fun ε => C g.1 ε - Cl g ε) (Q.cubeAction g.1 (C h.1))) - Hval Q K g.1 h.1
  rw [hh', hval_second hRH hu_inv, (hu_inv h.1).1]

end Invariance

end B0199.Moment.Local
