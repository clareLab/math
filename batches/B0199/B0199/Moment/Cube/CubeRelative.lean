module

public import B0199.Moment.Cube.CubeUnits
public import B0199.Moment.Cube.CubeDataOfCube
public import B0199.Moment.Cube.PrefixExistence

public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Levels

variable {T : Set (SpaceP D.p D.n)}

theorem iterate_residueLam_mk (N j : ℕ) (y : Lat D T) :
    (residueLam D T N)^[j] (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((latLam D T ^ j) y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]
    rfl

theorem iterate_residueLam_eq_zero {N j k : ℕ} (hk : N ≤ j + k) {x : SpaceP D.p D.n}
    (hx : x ∈ latPow D T k) : (residueLam D T N)^[j] (toResidue D T N x) = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hmem := B0199.Moment.lat_lam_pow D T k y hy
  have e : (⟨(lam D ^ k) y, hmem⟩ : Lat D T) = (latLam D T ^ k) ⟨y, hy⟩ :=
    Subtype.ext (B0199.Moment.latLam_pow_coe D T k ⟨y, hy⟩).symm
  change (residueLam D T N)^[j] (toResidue D T N ((lam D ^ k) y)) = 0
  rw [Local.toResidue_of_mem hmem, e, iterate_residueLam_mk, ← mul_apply_eq_comp, ← pow_add,
    Submodule.Quotient.mk_eq_zero]
  exact lamLat_anti D T hk ⟨⟨y, hy⟩, rfl⟩

end Levels

section Lift

variable {Q : CubeData D d m} {K : ControlData D d m} {C : Gal(D.L/D.F) → BoolVal D m}
  {Cl : ∀ v : B0198.Arithmetic.Place D.F, decomposition D.L v → BoolVal D m}

theorem dCube_toResidue (hGL : IsGlobalLift Q K C) (ε : Algebra.Cube (Position m))
    (g k : Gal(D.L/D.F)) :
    toResidue D d.lattice (m + 1) (Local.dCube Q C g k ε) =
      toResidue D d.lattice (m + 1) (C g ε) +
      twistedAct D d.lattice (m + 1) (Q.χ ε) g (toResidue D d.lattice (m + 1) (C k ε)) -
      toResidue D d.lattice (m + 1) (C (g * k) ε) := by
  have h1 := Local.global_mem hGL g ε
  have h2 := lat_twist D d.lattice (Q.χ ε).1 g _ (Local.global_mem hGL k ε)
  have h3 := Local.global_mem hGL (g * k) ε
  unfold Local.dCube CubeData.cubeAction
  rw [Local.toResidue_sub' (add_mem h1 h2) h3, Local.toResidue_add' h1 h2,
    Local.toResidue_twist _ _ (Local.global_mem hGL k ε)]

noncomputable def cornerLift (hGL : IsGlobalLift Q K C)
    (hCl : ∀ v, IsNormalisedLocalInterpolant Q v (Cl v)) (ε : Algebra.Cube (Position m))
    (h : PairingLawsP d (Q.χ ε) m) (h' : ConditionLawsP d (Q.χ ε) m h)
    (τ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (hτ : ∀ g, residueMap D d.lattice (show 2 ≤ m - 1 by have := Q.three_le; omega) (Q.c ε g) =
      τ g) :
    LamLift (conditionsLP d (Q.χ ε) m h h') (m - 1) (fun g => embedP D d.lattice m (τ g)) where
  u g := toResidue D d.lattice (m + 1) (C g ε)
  continuous := hGL.1.comp fun X => toResidue D d.lattice (m + 1) (X ε)
  reduction g := by
    have hx := Local.global_mem hGL g ε
    change (residueLam D d.lattice (m + 1))^[m - 1] (toResidue D d.lattice (m + 1) (C g ε)) = _
    rw [← hτ g, ← hGL.2.2.1 g ε, Local.toResidue_of_mem hx, Local.toResidue_of_mem hx,
      iterate_residueLam_mk]
    rfl
  crossed g k := by
    have hm := Q.three_le
    have h1 := Local.global_mem hGL g ε
    have h2 := lat_twist D d.lattice (Q.χ ε).1 g _ (Local.global_mem hGL k ε)
    have h3 := Local.global_mem hGL (g * k) ε
    have z := iterate_residueLam_eq_zero (N := m + 1) (j := 2) (by omega)
      (Local.lamPowSet_iff.mp (Local.dCube_high hGL g k ε))
    rw [dCube_toResidue hGL ε g k] at z
    exact z
  y v g := toResidue D d.lattice (m + 1) (Cl v g ε)
  admissible v := AddSubgroup.subset_closure ((hCl v).2.2.2.1 ε)
  matchAt v g := by
    have hm := Q.three_le
    have h1 := Local.global_mem hGL g.1 ε
    have h2 := Local.interpolant_mem (hCl v) g ε
    change (residueLam D d.lattice (m + 1))^[2] (toResidue D d.lattice (m + 1) (C g.1 ε) -
      toResidue D d.lattice (m + 1) (Cl v g ε)) = 0
    rw [← Local.toResidue_sub' h1 h2]
    exact iterate_residueLam_eq_zero (by omega) (Local.difference_high hGL (hCl v) g ε)

variable (hGL : IsGlobalLift Q K C) (hCl : ∀ v, IsNormalisedLocalInterpolant Q v (Cl v))
  (ε : Algebra.Cube (Position m)) (h : PairingLawsP d (Q.χ ε) m) (h' : ConditionLawsP d (Q.χ ε) m h)
  (τ : Gal(D.L/D.F) → Residue D d.lattice 2)
  (hτ : ∀ g, residueMap D d.lattice (show 2 ≤ m - 1 by have := Q.three_le; omega) (Q.c ε g) =
    τ g)

theorem cornerLift_pair_fst (g k l : Gal(D.L/D.F)) :
    (cornerLift hGL hCl ε h h' τ hτ).pair.1 g k l =
      levelFormP d m (toResidue D d.lattice (m + 1) (Local.dCube Q C g k ε))
        (toResidue D d.lattice (m + 1) (Q.cubeAction (g * k) (C l) ε)) := by
  have h1 := Local.global_mem hGL g ε
  have h2 := lat_twist D d.lattice (Q.χ ε).1 g _ (Local.global_mem hGL k ε)
  have h3 := Local.global_mem hGL (g * k) ε
  change levelFormP d m (toResidue D d.lattice (m + 1) (C g ε) +
      twistedAct D d.lattice (m + 1) (Q.χ ε) g (toResidue D d.lattice (m + 1) (C k ε)) -
      toResidue D d.lattice (m + 1) (C (g * k) ε))
    (twistedAct D d.lattice (m + 1) (Q.χ ε) (g * k) (toResidue D d.lattice (m + 1) (C l ε))) = _
  unfold Local.dCube CubeData.cubeAction
  rw [Local.toResidue_sub' (add_mem h1 h2) h3, Local.toResidue_add' h1 h2,
    Local.toResidue_twist _ _ (Local.global_mem hGL k ε),
    Local.toResidue_twist _ _ (Local.global_mem hGL l ε)]

theorem cornerLift_pair_snd (v : B0198.Arithmetic.Place D.F) (g k : decomposition D.L v) :
    (cornerLift hGL hCl ε h h' τ hτ).pair.2 v g k =
      levelFormP d m (toResidue D d.lattice (m + 1) (C g ε - Cl v g ε))
        (toResidue D d.lattice (m + 1) (Q.cubeAction g (C k) ε)) := by
  change levelFormP d m (toResidue D d.lattice (m + 1) (C g ε) -
      toResidue D d.lattice (m + 1) (Cl v g ε))
    (twistedAct D d.lattice (m + 1) (Q.χ ε) g (toResidue D d.lattice (m + 1) (C k ε))) = _
  unfold CubeData.cubeAction
  rw [Local.toResidue_sub' (Local.global_mem hGL g ε) (Local.interpolant_mem (hCl v) g ε),
    Local.toResidue_twist _ _ (Local.global_mem hGL k ε)]

end Lift

section Sums

theorem sum_levelFormP (hOC : Algebra.OperatorCoefficients) (Q : CubeData D d m)
    (X Y : BoolVal D m) (hX : ∀ ε, X ε ∈ latPow D d.lattice (m - 1))
    (hY : ∀ ε, Y ε ∈ Lat D d.lattice) :
    ∑ ε, cornerSign m ε • levelFormP d m (toResidue D d.lattice (m + 1) (X ε))
        (toResidue D d.lattice (m + 1) (Y ε)) =
      Local.rootIncl D.p D.L (rootPow D (torsionValue D.p
        (Algebra.topPairing (scaledForm D d.lattice) D.Z m X Y))) := by
  have hT := lattice_stable d
  have e1 : ∀ ε, levelFormP d m (toResidue D d.lattice (m + 1) (X ε))
      (toResidue D d.lattice (m + 1) (Y ε)) = Local.rootHom D (Algebra.levelPairing
        (scaledForm D d.lattice) D.Z (m + 1) (X ε) (Y ε)) := by
    intro ε
    have hx := latPow_le_lat D d.lattice (m - 1) (hX ε)
    rw [Local.toResidue_of_mem hx, Local.toResidue_of_mem (hY ε), Local.levelFormP_mk,
      Local.rootHom_apply, Local.cube_scaledForm_eq]
  rw [Finset.sum_congr rfl fun ε _ => by rw [e1 ε, ← map_zsmul], ← map_sum]
  have e2 : ∑ ε, cornerSign m ε • Algebra.levelPairing (scaledForm D d.lattice) D.Z (m + 1)
      (X ε) (Y ε) = Algebra.topPairing (scaledForm D d.lattice) D.Z m X Y := by
    unfold Algebra.topPairing cornerSign
    rw [Local.card_position Q.three_le]
  rw [e2, Local.torsionValue_cupRep Q hOC hX hY, Local.topPairing_mk,
    rootHom_mk (Local.cupRep_high Q hOC hX hY)]

end Sums

section Continuity

variable {Q : CubeData D d m} {K : ControlData D d m} {C : Gal(D.L/D.F) → BoolVal D m}

theorem eta_locallyConstant (Q : CubeData D d m) (s : Position m) :
    IsLocallyConstant (Q.η s) := by
  have e : Q.η s = fun g => Multiplicative.toAdd
      ((Q.χ (Function.update (fun _ => false) s true)).1 g) -
      Multiplicative.toAdd ((Q.χ fun _ => false).1 g) := by
    funext g
    rw [Q.char_eq, Shape.cornerSet_single, Finset.sum_singleton]
    abel
  rw [e]
  exact ((Q.χ _).2.comp _).sub ((Q.χ _).2.comp _)

theorem prefixAct_locallyConstant (Q : CubeData D d m) :
    IsLocallyConstant fun g => Q.prefixAct g := by
  have hT := lattice_stable d
  have := residue_one_finite hT
  have hA : IsLocallyConstant fun g i => Q.prefixDifferences i g :=
    isLocallyConstant_pi _ fun i => eta_locallyConstant Q (.inl i)
  have hB : IsLocallyConstant fun g x => residueAct D d.lattice 1 g x :=
    isLocallyConstant_pi _ fun x => residueAct_locallyConstant hT 1 x
  exact hA.comp₂ hB fun (a : Fin (m - 2) → ZMod D.p)
    (b : Residue D d.lattice 1 → Residue D d.lattice 1) (f : PrefixRingP D d.lattice (m - 2))
    (J : Finset (Fin (m - 2))) => ∑ I ∈ J.powerset, (∏ i ∈ I, a i).val • b (f (J \ I))

theorem evaluation_locallyConstant (hGL : IsGlobalLift Q K C) (hRH : ValueHyp Q C K) :
    IsLocallyConstant K.F ∧ IsLocallyConstant K.Y ∧ IsLocallyConstant K.Z ∧
      IsLocallyConstant K.mixed := by
  have e0 := fun g => Local.coeff_funs (K := K) g
  have hR : ∀ J, IsLocallyConstant fun g => K.coeff g J := fun J => by
    simp only [← hRH.1]
    exact hGL.1.comp fun X => boolResidue D d.lattice X J
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : K.F = fun g I => K.coeff g (Local.emb I) := funext fun g => (e0 g).2.2.2.symm
    rw [e]
    exact isLocallyConstant_pi _ fun I => hR _
  · have e : K.Y = fun g I => K.coeff g (insert (posA m) (Local.emb I)) :=
      funext fun g => (e0 g).2.1.symm
    rw [e]
    exact isLocallyConstant_pi _ fun I => hR _
  · have e : K.Z = fun g I => K.coeff g (insert (posB m) (Local.emb I)) :=
      funext fun g => (e0 g).2.2.1.symm
    rw [e]
    exact isLocallyConstant_pi _ fun I => hR _
  · have e : K.mixed = fun g I => K.coeff g (insert (posA m) (insert (posB m) (Local.emb I))) :=
      funext fun g => (e0 g).1.symm
    rw [e]
    exact isLocallyConstant_pi _ fun I => hR _

theorem hval_locallyConstant {E : Set Gal(D.L/D.F)} (hGL : IsGlobalLift Q K C)
    (hRH : ValueHyp Q C K) (hK : IsControlP Q E K) :
    IsLocallyConstant (Function.uncurry (Local.Hval Q K)) := by
  obtain ⟨hF, hY, hZ, hM⟩ := evaluation_locallyConstant hGL hRH
  have hα : IsLocallyConstant K.α := hK.2.2.2.1
  have hu : IsLocallyConstant K.u := by
    have e : K.u = Q.η (posA m) := funext fun g => ((hK.2.2.1) g).1
    rw [e]
    exact eta_locallyConstant Q _
  have hv : IsLocallyConstant K.v' := by
    have e : K.v' = Q.η (posB m) := funext fun g => ((hK.2.2.1) g).2
    rw [e]
    exact eta_locallyConstant Q _
  have hP := prefixAct_locallyConstant Q
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g₀, h₀⟩
  have f1 := (hF.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  have f2 := (hF.comp_continuous continuous_snd).eventually_eq (g₀, h₀)
  have f3 := (hY.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  have f4 := (hY.comp_continuous continuous_snd).eventually_eq (g₀, h₀)
  have f5 := (hZ.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  have f6 := (hα.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  have f7 := (hu.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  have f8 := (hv.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  have f9 := (hv.comp_continuous continuous_snd).eventually_eq (g₀, h₀)
  have f10 := (hM.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  have f11 := (hP.comp_continuous continuous_fst).eventually_eq (g₀, h₀)
  filter_upwards [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] with x e1 e2 e3 e4 e5 e6 e7 e8 e9
    e10 e11
  obtain ⟨g, h⟩ := x
  simp only [Function.comp_apply] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  simp only [Function.uncurry_apply_pair, Local.Hval, cochainH]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

end Continuity

section Cycle

theorem d₃_d₂ (X : DiscreteModule) (H : X.Two) : X.d₃ (X.d₂ H) = 0 := by
  funext g h k l
  simp only [DiscreteModule.d₃, DiscreteModule.d₂, smul_sub, smul_add, mul_smul, mul_assoc,
    Pi.zero_apply]
  abel

theorem continuous₃_d₂ (X : DiscreteModule) (H : X.Two) (hH : X.Continuous₂ H) :
    X.Continuous₃ (X.d₂ H) := by
  have t1 : IsLocallyConstant fun p : X.G × X.G × X.G => p.1 • H p.2.1 p.2.2 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p₀
    have a1 := (hH.comp_continuous (show Continuous fun p : X.G × X.G × X.G => (p.2.1, p.2.2) from
      continuous_snd.fst.prodMk continuous_snd.snd)).eventually_eq p₀
    have a2 := ((X.orbit (H p₀.2.1 p₀.2.2)).comp_continuous continuous_fst).eventually_eq p₀
    filter_upwards [a1, a2] with p e1 e2
    simp only [Function.comp_apply, Function.uncurry_apply_pair] at e1 e2
    rw [e1]
    exact e2
  have t2 := hH.comp_continuous (show Continuous fun p : X.G × X.G × X.G => (p.1 * p.2.1, p.2.2)
    from (continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd)
  have t3 := hH.comp_continuous (show Continuous fun p : X.G × X.G × X.G => (p.1, p.2.1 * p.2.2)
    from continuous_fst.prodMk (continuous_snd.fst.mul continuous_snd.snd))
  have t4 := hH.comp_continuous (show Continuous fun p : X.G × X.G × X.G => (p.1, p.2.1) from
    continuous_fst.prodMk continuous_snd.fst)
  exact ((t1.sub t2).add t3).sub t4

noncomputable def boundaryCycle (H : (unitsModule D.F D.L).Two)
    (hH : (unitsModule D.F D.L).Continuous₂ H) : relativeCycles (localL D.F D.L) :=
  ⟨((unitsModule D.F D.L).d₂ H, fun _ g h => H g.1 h.1), continuous₃_d₂ _ H hH, d₃_d₂ _ H,
    fun _ => ⟨hH.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val),
      fun _ _ _ => rfl⟩⟩

theorem d₂_rootIncl (f : Gal(D.L/D.F) → Gal(D.L/D.F) → ZMod D.p) (g h k : Gal(D.L/D.F)) :
    (unitsModule D.F D.L).d₂ (fun g h => Local.rootIncl D.p D.L (rootPow D (f g h))) g h k =
      Local.rootIncl D.p D.L (rootPow D (cyclotomicModP D g * f h k - f (g * h) k + f g (h * k) -
        f g h)) := by
  show (Additive.ofMul (g • Additive.toMul (Local.rootIncl D.p D.L (rootPow D (f h k)))) :
      Additive D.Lˣ) - Local.rootIncl D.p D.L (rootPow D (f (g * h) k)) +
      Local.rootIncl D.p D.L (rootPow D (f g (h * k))) -
        Local.rootIncl D.p D.L (rootPow D (f g h)) = _
  rw [rootIncl_rootPow_smul, ← rootIncl_rootPow_sub, ← rootIncl_rootPow_add, ← rootIncl_rootPow_sub]

theorem boundaryCycle_mem (H : (unitsModule D.F D.L).Two)
    (hH : (unitsModule D.F D.L).Continuous₂ H) :
    boundaryCycle H hH ∈ relativeBoundaries (localL D.F D.L) :=
  ⟨H, hH, rfl, fun _ => ⟨0, IsLocallyConstant.const 0, fun g h => by
    simp [DiscreteModule.d₁, localL, boundaryCycle]
    rfl⟩⟩

variable {Q : CubeData D d m} {K : ControlData D d m} {C : Gal(D.L/D.F) → BoolVal D m}
  {Cl : ∀ v : B0198.Arithmetic.Place D.F, decomposition D.L v → BoolVal D m}

theorem exists_cube_cycle (hOC : Algebra.OperatorCoefficients)
    (hBC : Algebra.BooleanCoefficients) (hBR : Algebra.BooleanExpansion)
    (hCI : Algebra.CochainIdentity) (hAP : Local.AdmissiblePhaseP) {E : Set Gal(D.L/D.F)}
    (hGL : IsGlobalLift Q K C) (hRH : ValueHyp Q C K) (hK : IsControlP Q E K)
    (hCl : ∀ v, IsNormalisedLocalInterpolant Q v (Cl v))
    (τ : Algebra.Cube (Position m) → Gal(D.L/D.F) → Residue D d.lattice 2)
    (hτ : ∀ ε g, residueMap D d.lattice (show 2 ≤ m - 1 by have := Q.three_le; omega)
      (Q.c ε g) = τ ε g)
    (hrep : ∀ ε, τ ε ∈ representatives D d.lattice 2 (Q.χ ε))
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle) :
    ∃ w : relativeCycles (localL D.F D.L), w.val.1 = 0 ∧
      (∀ v g h, w.val.2 v g h = JvUnits Q K C v (Cl v) g h) ∧
      ∑ ε, cornerSign m ε • phaseValueP d (Q.χ ε) m F₀ (τ ε) = F₀ (QuotientAddGroup.mk w) := by
  have hm := Q.three_le
  choose hP hC hrest using fun ε => hAP D d (Q.χ ε) m hm Q.parity
  have hz : ∀ ε, ∃ z : relativeCycles (localL D.F D.L),
      z.val = (cornerLift hGL hCl ε (hP ε) (hC ε) (τ ε) (hτ ε)).pair ∧
      F₀ (QuotientAddGroup.mk z) = phaseValueP d (Q.χ ε) m F₀ (τ ε) :=
    fun ε => (hrest ε).2.1 (τ ε) (hrep ε) F₀ _
  choose z hzv hzF using hz
  set Hu : Gal(D.L/D.F) → Gal(D.L/D.F) → Additive D.Lˣ := fun g h =>
    Local.rootIncl D.p D.L (rootPow D (Local.Hval Q K g h)) with hHu
  have hHc : (unitsModule D.F D.L).Continuous₂ Hu :=
    (hval_locallyConstant hGL hRH hK).comp fun a => Local.rootIncl D.p D.L (rootPow D a)
  set w := (∑ ε, cornerSign m ε • z ε) - boundaryCycle Hu hHc with hw
  have hwv : w.val = (∑ ε, cornerSign m ε • (z ε).val) - (boundaryCycle Hu hHc).val := by
    have e1 := map_sum (relativeCycles (localL D.F D.L)).subtype
      (fun ε => cornerSign m ε • z ε) univ
    simp only [map_zsmul, AddSubgroup.coe_subtype] at e1
    rw [hw, AddSubgroup.coe_sub, e1]
  refine ⟨w, ?_, ?_, ?_⟩
  · funext g h k
    rw [hwv]
    simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, hzv, Pi.zero_apply]
    rw [Finset.sum_congr rfl fun ε _ => congrArg (cornerSign m ε • ·)
      (cornerLift_pair_fst hGL hCl ε (hP ε) (hC ε) (τ ε) (hτ ε) g h k)]
    erw [sum_levelFormP hOC Q (Local.dCube Q C g h) (Q.cubeAction (g * h) (C k))
      (fun ε => Local.lamPowSet_iff.mp (Local.dCube_high hGL g h ε))
      (fun ε => lat_twist D d.lattice (Q.χ ε).1 (g * h) _ (Local.global_mem hGL k ε))]
    erw [Local.global_identity hBC hOC hBR hCI hGL hRH]
    refine sub_eq_zero.mpr ?_
    exact (d₂_rootIncl _ g h k).symm
  · intro v g h
    rw [hwv]
    simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, hzv]
    rw [Finset.sum_congr rfl fun ε _ => congrArg (cornerSign m ε • ·)
      (cornerLift_pair_snd hGL hCl ε (hP ε) (hC ε) (τ ε) (hτ ε) v g h)]
    erw [sum_levelFormP hOC Q (fun ε => C g.1 ε - Cl v g ε) (Q.cubeAction g.1 (C h.1))
      (fun ε => Local.difference_high hGL (hCl v) g ε)
      (fun ε => lat_twist D d.lattice (Q.χ ε).1 g.1 _ (Local.global_mem hGL h.1 ε))]
    change _ - Hu g.1 h.1 = Local.rootIncl D.p D.L (Jv Q K C v (Cl v) g h)
    simp only [hHu]
    erw [← rootIncl_rootPow_sub]
    rfl
  · rw [QuotientAddGroup.mk_sub, map_sub, (QuotientAddGroup.eq_zero_iff _).mpr
      (boundaryCycle_mem Hu hHc), map_zero, sub_zero, QuotientAddGroup.mk_sum, map_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [QuotientAddGroup.mk_zsmul, map_zsmul, hzF]

end Cycle

end B0199.Moment.Cube
