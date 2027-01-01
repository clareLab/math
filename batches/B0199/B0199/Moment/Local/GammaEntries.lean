module

public import B0199.Moment.Local.GammaData
public import B0199.Moment.Local.UnitsBoundary

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem boolResidue_of_pow {T : Set (SpaceP D.p D.n)} {X : Cube.BoolVal D m} {k : ℕ}
    (hX : ∀ ε, X ε ∈ latPow D T (k + 1)) {J : Finset (Cube.Position m)} (hJ : J.card ≤ k) :
    Cube.boolResidue D T X J = 0 := by
  have hmob : Algebra.mobius X J ∈ latPow D T (k + 1) :=
    Cube.mobius_mem X J (latPow D T (k + 1)).toAddSubgroup hX
  obtain ⟨y, hy, e⟩ := hmob
  have hx : (Ring.inverse (lam D) ^ J.card) (Algebra.mobius X J) =
      (lam D ^ 1) ((lam D ^ (k - J.card)) y) := by
    rw [← e, inverse_lam]
    change (lamInvP D ^ J.card) ((lam D ^ (k + 1)) y) = _
    rw [show k + 1 = J.card + (1 + (k - J.card)) by omega, pow_add, mul_apply_eq_comp,
      lamInvP_pow_lam_pow, pow_add, mul_apply_eq_comp]
  have hmem : (lam D ^ 1) ((lam D ^ (k - J.card)) y) ∈ Lat D T :=
    lat_lam_pow D T 1 _ (lat_lam_pow D T _ y hy)
  unfold Cube.boolResidue
  rw [hx, toResidue_of_mem hmem, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff]
  exact ⟨_, lat_lam_pow D T _ y hy, rfl⟩

theorem boolResidue_indep {T : Set (SpaceP D.p D.n)} (X : Cube.BoolVal D m)
    {J : Finset (Cube.Position m)} {t : Cube.Position m} (ht : t ∈ J)
    (hX : ∀ ε b, X (Function.update ε t b) = X ε) : Cube.boolResidue D T X J = 0 := by
  unfold Cube.boolResidue
  rw [Cube.mobius_eq_zero_of_indep _ J t ht hX, map_zero, toResidue_of_mem (zero_mem _)]
  rfl

theorem Z_pow_sub_one_latPow {y : SpaceP D.p D.n} (hy : y ∈ latPow D d.lattice 1) (a : ℕ) :
    (D.Z ^ a - 1) y ∈ latPow D d.lattice 2 := by
  obtain ⟨y', hy', rfl⟩ := hy
  set P : Module.End ℚ_[D.p] (SpaceP D.p D.n) := ∑ j ∈ range a, D.Z ^ j with hPdef
  have hP : D.Z ^ a - 1 = P * lam D := by
    rw [show lam D = D.Z - 1 from rfl]
    exact (geom_sum_mul D.Z a).symm
  have hPl : ∀ y ∈ Lat D d.lattice, P y ∈ Lat D d.lattice := fun y hy => by
    rw [hPdef, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => lat_Z_pow D d.lattice _ y hy
  have hPc : Commute P (lam D) :=
    Commute.sum_left _ _ _ fun j _ => ((lam_commute_Z D).symm.pow_left j)
  rw [hP, mul_apply_eq_comp]
  refine latPow_map D d.lattice hPl hPc 2 _ ⟨y', hy', ?_⟩
  change (lam D ^ 2) y' = lam D ((lam D ^ 1) y')
  rw [pow_succ', mul_apply_eq_comp]

theorem prefixForm_zero_left (hOC : Algebra.OperatorCoefficients)
    (Y : PrefixRingP D d.lattice (m - 2)) : Cube.prefixForm D d.lattice (m - 2) 0 Y = 0 := by
  rw [← prefixPair_eq hOC, map_zero, LinearMap.zero_apply]

theorem prefixForm_zero_right (hOC : Algebra.OperatorCoefficients)
    (X : PrefixRingP D d.lattice (m - 2)) : Cube.prefixForm D d.lattice (m - 2) X 0 = 0 := by
  rw [← prefixPair_eq hOC, map_zero]

theorem prefixAct_locallyConstant (hGL : Cube.IsGlobalLift Q K C)
    (f : PrefixRingP D d.lattice (m - 2)) :
    IsLocallyConstant fun g : Gal(D.L/D.F) => Q.prefixAct g f := by
  obtain ⟨-, -, -, -, -, M, hMfin, -, -, hMtw, -⟩ := hGL
  have := hMfin
  set U : Subgroup Gal(D.L/D.F) := M.fixingSubgroup ⊓ ⨅ ε, (Q.χ ε).1.ker with hUdef
  have hUo : IsOpen (U : Set Gal(D.L/D.F)) := by
    refine M.fixingSubgroup_isOpen.inter ?_
    refine open_subgroup_iInf _ fun ε => ?_
    rw [MonoidHom.coe_ker]
    exact (Q.χ ε).2.isOpen_fiber 1
  have hfix : ∀ u ∈ U, ∀ g, Q.prefixAct (g * u) f = Q.prefixAct g f := by
    intro u hu g
    have hchi : ∀ ε, (Q.χ ε).1 u = 1 := fun ε =>
      MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hu.2 ε)
    have htw : ∀ ε, ∀ x ∈ Lat D d.lattice,
        twistP D.p D.ρ D.Z (Q.χ ε).1 u x - x ∈ latPow D d.lattice (m + 1) :=
      fun ε x hx => inLamPow_iff.mp (hMtw ε u hu.1 x hx)
    rw [prefixAct_mul, prefixAct_of_fix hchi htw f]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g0
  have ht : Filter.Tendsto (fun g => g0⁻¹ * g) (nhds g0) (nhds 1) := by
    have h := (show Continuous fun g : Gal(D.L/D.F) => g0⁻¹ * g from
      continuous_const.mul continuous_id).tendsto g0
    rwa [inv_mul_cancel] at h
  filter_upwards [ht (hUo.mem_nhds U.one_mem)] with g hg
  have h := hfix _ hg g0
  rwa [mul_inv_cancel_left] at h

section Gamma

variable (i : Fin (m - 2)) (ν : Bool)
  {Cl : decomposition D.L (.inl (Q.cand (.inl i) ν)) → Cube.BoolVal D m}

theorem cand_indep
    (hsel : ∀ g ε ε', ε (.inl i) = ν → ε' (.inl i) = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε (.inl i) ≠ ν →
      Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a) ε = 0)
    {t : Cube.Position m} (ht : t ≠ .inl i) (a : ℕ) (ε : Algebra.Cube (Cube.Position m))
    (b : Bool) :
    Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a)
        (Function.update ε t b) =
      Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a) ε := by
  have hu : Function.update ε t b (.inl i) = ε (.inl i) := Function.update_of_ne (Ne.symm ht) _ _
  by_cases hε : ε (.inl i) = ν
  · exact hsel _ _ _ (hu.trans hε) hε
  · rw [hopp a _ (by rw [hu]; exact hε), hopp a _ hε]

theorem gamma_tau_deep (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (.inl i) ν)) Cl)
    (hopp : ∀ (a : ℕ) ε, ε (.inl i) ≠ ν →
      Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a) ε = 0)
    (ε : Algebra.Cube (Cube.Position m)) :
    Cl ⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ε ∈ latPow D d.lattice 2 := by
  have hm := Q.three_le
  set τD : decomposition D.L (.inl (Q.cand (.inl i) ν)) :=
    ⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ with hτD
  by_cases hε : ε (.inl i) = ν
  · obtain ⟨y, z, hz, hres, hlab⟩ := Q.label_value (.inl i) ε
    rw [hε] at hres
    have hy : (y : SpaceP D.p D.n) ∈ latPow D d.lattice 1 := by
      rw [← mk_eq_zero_iff, ← hlab, Q.prefix_label]
    have hz2 : (z : SpaceP D.p D.n) ∈ latPow D d.lattice 2 := by
      rw [hz]
      exact Z_pow_sub_one_latPow hy _
    have hmem := interpolant_mem hCl τD ε
    have h1 : Cube.toResidue D d.lattice (m - 1) (Cl τD ε) =
        Q.c ε (selTau D (Q.cand (.inl i) ν)) := hCl.2.2.2.2 τD ε
    rw [toResidue_of_mem hmem] at h1
    have h2 := congrArg (residueMap D d.lattice (show 2 ≤ m - 1 by omega)) h1
    rw [residueMap_mk, hres, mk_eq_mk_iff] at h2
    rw [← sub_add_cancel (Cl τD ε) (z : SpaceP D.p D.n)]
    exact add_mem h2 hz2
  · have h := hopp 1 ε hε
    rw [pow_one] at h
    rw [h]
    exact zero_mem _

theorem gamma_F_tau (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (.inl i) ν)) Cl)
    (hsel : ∀ g ε ε', ε (.inl i) = ν → ε' (.inl i) = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε (.inl i) ≠ ν →
      Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a) ε = 0) :
    K.F (selTau D (Q.cand (.inl i) ν)) = 0 := by
  funext J
  have hF := F_low hGL hRH hCl ⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ J
  refine hF.trans ?_
  have hc : (emb J : Finset (Cube.Position m)).card = J.card := card_map _
  by_cases hJ : J.card ≤ 1
  · exact boolResidue_of_pow (k := 1) (gamma_tau_deep i ν hCl hopp) (by rw [hc]; exact hJ)
  · obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < J.card) i
    refine boolResidue_indep _ (t := Sum.inl j) ((inl_mem_emb j J).mpr hj) fun ε b => ?_
    have h := cand_indep i ν hsel hopp (t := Sum.inl j) (fun e => hji (Sum.inl_injective e)) 1 ε b
    simpa only [pow_one] using h

theorem gamma_mixed_tau
    (hsel : ∀ g ε ε', ε (.inl i) = ν → ε' (.inl i) = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε (.inl i) ≠ ν →
      Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a) ε = 0) (a : ℕ) :
    interpolantMixed d
      (Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a)) = 0 := by
  funext J
  show Cube.boolResidue D d.lattice _ (insert (Cube.posA m) _) = 0
  exact boolResidue_indep _ (mem_insert_self _ _)
    (cand_indep i ν hsel hopp (by simp [Cube.posA]) a)

theorem gamma_relation (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
    (hBR : Algebra.BooleanExpansion) (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (.inl i) ν)) Cl)
    (hcol : ∀ g ∈ decomposition D.L (.inl (Q.cand (.inl i) ν)), K.ZA g = 0 ∧ K.ZB g = 0)
    (hsel : ∀ g ε ε', ε (.inl i) = ν → ε' (.inl i) = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε (.inl i) ≠ ν →
      Cl (⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ ^ a) ε = 0)
    (φD : decomposition D.L (.inl (Q.cand (.inl i) ν))) (N : ℕ) :
    relationError φD ⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ N
      (Cube.JvValue Q K C (.inl (Q.cand (.inl i) ν)) Cl) = 0 := by
  set τD : decomposition D.L (.inl (Q.cand (.inl i) ν)) :=
    ⟨selTau D (Q.cand (.inl i) ν), cand_tau_mem Q (.inl i) ν⟩ with hτD
  have hF : K.F τD.1 = 0 := gamma_F_tau i ν hGL hRH hCl hsel hopp
  have hM : interpolantMixed d (Cl (τD ^ N)) = 0 := gamma_mixed_tau i ν hsel hopp N
  unfold relationError
  simp only [jv_gamma hBC hOC hBR hGL hRH hCl hcol, hF, prefixAct_zero, hM,
    prefixForm_zero_left hOC, prefixForm_zero_right hOC, neg_zero, sum_const_zero, sub_zero,
    add_zero]

theorem gamma_entry (hAC : Main.LevelColumnsP) (hBC : Algebra.BooleanCoefficients)
    (hOC : Algebra.OperatorCoefficients) (hBR : Algebra.BooleanExpansion)
    (hCI : Algebra.CochainIdentity) (hR : Algebra.RelationErrorTame)
    (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hcol : ∀ g ∈ decomposition D.L (.inl (Q.cand (.inl i) ν)), K.ZA g = 0 ∧ K.ZB g = 0) :
    ∃ Cl : decomposition D.L (.inl (Q.cand (.inl i) ν)) → Cube.BoolVal D m,
      Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (.inl i) ν)) Cl ∧
      IsBoundary (show ((unitsModule D.F D.L).restrict
          (decomposition D.L (.inl (Q.cand (.inl i) ν)))).Two from
        Cube.JvUnits Q K C (.inl (Q.cand (.inl i) ν)) Cl) := by
  obtain ⟨Cl, hCl, hsel, hopp, htame, -⟩ := cand_interpolant hAC hBC hGL (.inl i) ν
  have hqp := Q.cand_coprime (.inl i) ν
  have hqS := Q.cand_not_bad (.inl i) ν
  have hN := Q.cand_norm (.inl i) ν
  obtain ⟨hφF, hφD⟩ := selPhi_spec D (Q.cand (.inl i) ν)
  set ω := Cube.JvValue Q K C (.inl (Q.cand (.inl i) ν)) Cl with hωdef
  have hκ : ∀ g : decomposition D.L (.inl (Q.cand (.inl i) ν)), cyclotomicModP D g.1 = 1 :=
    fun g => cyclotomicModP_eq_one D g.1
      (zeta_fixed d hqp hN g.1 (stabilizer_le_decomposition d hqS hqp g.2))
  have hcoc : ∀ g h k, ω g h + ω (g * h) k = ω h k + ω g (h * k) := by
    intro g h k
    have e := jv_cocycle hBC hOC hBR hCI hGL hRH hCl g h k
    rw [hκ g] at e
    linear_combination -e
  have hlc : IsLocallyConstant (Function.uncurry ω) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨g0, h0⟩
    have h1 := (IsLocallyConstant.iff_eventually_eq _).mp hCl.1 g0
    have h2 := (IsLocallyConstant.iff_eventually_eq _).mp hCl.1 h0
    have h3 := (IsLocallyConstant.iff_eventually_eq _).mp
      (prefixAct_locallyConstant hGL (K.F h0.1)) g0.1
    filter_upwards [(continuous_fst.tendsto (g0, h0)).eventually h1,
      (continuous_snd.tendsto (g0, h0)).eventually h2,
      ((continuous_subtype_val.comp continuous_fst).tendsto (g0, h0)).eventually h3]
      with x hx1 hx2 hx3
    change Cl x.1 = Cl g0 at hx1
    change Cl x.2 = Cl h0 at hx2
    change Q.prefixAct x.1.1 (K.F h0.1) = Q.prefixAct g0.1 (K.F h0.1) at hx3
    show ω x.1 x.2 = ω g0 h0
    rw [hωdef, jv_gamma hBC hOC hBR hGL hRH hCl hcol, jv_gamma hBC hOC hBR hGL hRH hCl hcol]
    have hF : K.F x.2.1 = K.F h0.1 := funext fun J => by
      rw [F_low hGL hRH hCl, F_low hGL hRH hCl, hx2]
    rw [hF, hx1, hx3]
  have hinf : ∀ g h k k' : decomposition D.L (.inl (Q.cand (.inl i) ν)),
      k.1 ∈ tameKernel D.p D.F D.L (Q.cand (.inl i) ν) →
      k'.1 ∈ tameKernel D.p D.F D.L (Q.cand (.inl i) ν) → ω (g * k) (h * k') = ω g h :=
    fun g h k k' hk hk' =>
      jv_gamma_inflated (.inl i) ν hBC hOC hBR hGL hRH hCl htame hcol g h k k' hk hk'
  have h0 := gamma_relation i ν hBC hOC hBR hGL hRH hCl hcol hsel hopp
    ⟨selPhi D (Q.cand (.inl i) ν), hφD⟩ (Ideal.absNorm (Q.cand (.inl i) ν).asIdeal)
  obtain ⟨f, hf, hfe⟩ := tame_boundary hR D.odd (zetaL_spec D) hqp hN
    (selTau D (Q.cand (.inl i) ν)) (selPhi D (Q.cand (.inl i) ν))
    (cand_tau Q (.inl i) ν) hφD hφF ω hlc hcoc hinf h0
  refine ⟨Cl, hCl, jvUnits_isBoundary f hf fun g h => ?_⟩
  rw [← hωdef, hfe g h, hκ g, one_mul]

end Gamma

end B0199.Moment.Local
