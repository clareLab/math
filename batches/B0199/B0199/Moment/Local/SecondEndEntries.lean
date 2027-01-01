module

public import B0199.Moment.Local.FirstEndEntries

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem boolResidue_of_mobius {T : Set (SpaceP D.p D.n)} {X : Cube.BoolVal D m} {k : ℕ}
    {J : Finset (Cube.Position m)} (hmob : Algebra.mobius X J ∈ latPow D T (k + 1))
    (hJ : J.card ≤ k) : Cube.boolResidue D T X J = 0 := by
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

theorem prefixForm_nsmul_left (hOC : Algebra.OperatorCoefficients) (N : ℕ)
    (X Y : PrefixRingP D d.lattice (m - 2)) :
    Cube.prefixForm D d.lattice (m - 2) (N • X) Y =
      (N : ZMod D.p) * Cube.prefixForm D d.lattice (m - 2) X Y := by
  rw [← prefixPair_eq hOC, ← prefixPair_eq hOC, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]

theorem prefixForm_single_empty_left (hOC : Algebra.OperatorCoefficients) {t : ℕ}
    (y : Residue D d.lattice 1) (X : PrefixRingP D d.lattice t) :
    Cube.prefixForm D d.lattice t (Pi.single ∅ y) X =
      (-1) ^ t * Cube.residueForm D d.lattice y (X univ) := by
  have hT := lattice_stable d
  unfold Cube.prefixForm
  rw [sum_eq_single ∅]
  · rw [sdiff_empty, card_univ, Fintype.card_fin, Pi.single_eq_same]
  · intro J _ hJ
    rw [Pi.single_eq_of_ne hJ, rf_zero_left hOC hT, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem eta_locallyConstant (Q : Cube.CubeData D d m) (s : Cube.Position m) :
    IsLocallyConstant (Q.η s) := by
  classical
  set ε : Algebra.Cube (Cube.Position m) := fun x => decide (x = s)
  have hc : Algebra.cornerSet ε = {s} := by
    ext x
    simp [Algebra.cornerSet, ε]
  have e : Q.η s = fun g => Multiplicative.toAdd ((Q.χ ε).1 g) -
      Multiplicative.toAdd ((Q.χ fun _ => false).1 g) := by
    funext g
    rw [Q.char_eq ε g, hc, sum_singleton]
    abel
  rw [e]
  exact IsLocallyConstant.comp₂ (Q.χ ε).2 (Q.χ fun _ => false).2
    (fun a b => Multiplicative.toAdd a - Multiplicative.toAdd b)

section SecondEnd

variable (ν : Bool) {Cl : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)) → Cube.BoolVal D m}

theorem second_prefixAct (g : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)))
    (f : PrefixRingP D d.lattice (m - 2)) : Q.prefixAct g.1 f = f :=
  prefixAct_cand (Cube.posB m) ν g.2
    (fun i => Q.η_other _ _ ν (by simp [Cube.posB]) g.1 g.2) f

theorem second_u (hRH : Cube.ValueHyp Q C K)
    (g : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) : K.u g.1 = 0 := by
  rw [(hRH.2.2.2 g.1).1]
  exact Q.η_other _ _ ν posA_ne_posB.symm g.1 g.2

theorem second_Z_hom (hRH : Cube.ValueHyp Q C K)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posB m) ν)), K.F g = 0)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) :
    K.Z (g * h).1 = K.Z g.1 + K.Z h.1 := by
  have e := (hRH.2.2.1 g.1 h.1).2.2.2.1
  simp only [second_prefixAct ν g, hF h.1 h.2, smul_zero, add_zero] at e
  exact e

theorem second_Y_hom (hRH : Cube.ValueHyp Q C K)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posB m) ν)), K.F g = 0)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) :
    K.Y (g * h).1 = K.Y g.1 + K.Y h.1 := by
  have e := (hRH.2.2.1 g.1 h.1).2.2.1
  simp only [second_prefixAct ν g, hF h.1 h.2, smul_zero, add_zero] at e
  exact e

theorem second_alpha_hom (hOC : Algebra.OperatorCoefficients) (hRH : Cube.ValueHyp Q C K)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posB m) ν)), K.F g = 0)
    (hκ : ∀ g : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)), cyclotomicModP D g.1 = 1)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) :
    K.α (g * h).1 = K.α g.1 + K.α h.1 := by
  have e := (hRH.2.2.1 g.1 h.1).2.2.2.2.1
  simp only [hF g.1 g.2, hκ g, prefixForm_zero_left hOC, one_mul, sub_zero, mul_zero,
    add_zero] at e
  exact e

theorem second_v_hom (hRH : Cube.ValueHyp Q C K)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) :
    K.v' (g * h).1 = K.v' g.1 + K.v' h.1 :=
  (hRH.2.2.1 g.1 h.1).2.1

theorem second_ZA_inertia {E : Set Gal(D.L/D.F)} (hK : Cube.IsControlP Q E K)
    {k : Gal(D.L/D.F)} (hk : k ∈ Cube.inertiaAt D (Q.cand (Cube.posB m) ν)) :
    K.α k = 0 ∧ K.u k = 0 ∧ K.Y k = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hZAI, -, -, -⟩ := hK
  have hne : ∀ ν', Q.cand (Cube.posB m) ν ≠ Q.cand (Cube.posA m) ν' := fun ν' h =>
    posA_ne_posB (congrArg Prod.fst (@Q.cand_injective (Cube.posB m, ν) (Cube.posA m, ν') h)).symm
  exact zA_zero (hZAI _ (Q.cand_not_enlarged _ ν) hne k hk)

theorem jv_second_end (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
    (hBR : Algebra.BooleanExpansion) (hGL : Cube.IsGlobalLift Q K C)
    (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (Cube.posB m) ν)) Cl)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posB m) ν)), K.F g = 0)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) :
    Cube.JvValue Q K C (.inl (Q.cand (Cube.posB m) ν)) Cl g h =
      -Cube.residueForm D d.lattice
          (K.Z g univ - Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posA m)))
          (K.Y h ∅) -
        Cube.residueForm D d.lattice
          (K.Y g univ - Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posB m)))
          (K.Z h ∅) +
        Cube.prefixForm D d.lattice (m - 2) (K.Z g) (K.Y h) + 2 * K.α g * K.v' h := by
  have hP := second_prefixAct (Q := Q) ν g
  have hFg := hF g.1 g.2
  have hFh := hF h.1 h.2
  have hug := second_u ν hRH g
  have hH : Cube.cochainH Q K g h =
      -Cube.prefixForm D d.lattice (m - 2) (K.Z g) (K.Y h) - 2 * K.α g * K.v' h := by
    unfold Cube.cochainH Cube.cochainValue
    simp only [hFg, hFh, hP, hug, ← prefixPair_eq hOC, map_zero]
    ring
  rw [jv_local hBC hOC hBR hGL hRH hCl, hH]
  simp only [hP, hFh, hug, Pi.zero_apply, smul_zero, add_zero, ZMod.val_zero,
    prefixForm_zero_right hOC]
  ring

theorem second_residue_shift
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (Cube.posB m) ν)) Cl)
    (hsel : ∀ g ε ε', ε (Cube.posB m) = ν → ε' (Cube.posB m) = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε (Cube.posB m) ≠ ν →
      Cl (⟨selTau D (Q.cand (Cube.posB m) ν), cand_tau_mem Q (Cube.posB m) ν⟩ ^ a) ε = 0)
    (g : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) (a : ℕ) :
    Cube.boolResidue D d.lattice
        (Cl (g * ⟨selTau D (Q.cand (Cube.posB m) ν), cand_tau_mem Q (Cube.posB m) ν⟩ ^ a))
        (univ.erase (Cube.posB m)) =
      Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posB m)) := by
  have hm := Q.three_le
  set τD : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)) :=
    ⟨selTau D (Q.cand (Cube.posB m) ν), cand_tau_mem Q (Cube.posB m) ν⟩ with hτD
  set W : Cube.BoolVal D m := fun ε => twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (Cl (τD ^ a) ε) with hW
  have hWi : ∀ ε b, W (Function.update ε (Cube.posA m) b) = W ε := by
    intro ε b
    have hu : Function.update ε (Cube.posA m) b (Cube.posB m) = ε (Cube.posB m) :=
      Function.update_of_ne posA_ne_posB.symm _ _
    have hχ : (Q.χ (Function.update ε (Cube.posA m) b)).1 g.1 = (Q.χ ε).1 g.1 := by
      apply Multiplicative.toAdd.injective
      rw [chi_cand Q (Cube.posB m) ν (Function.update ε (Cube.posA m) b) g.2,
        chi_cand Q (Cube.posB m) ν ε g.2, hu]
    have hc := cand_indep_at (Cube.posB m) ν hsel hopp posA_ne_posB a ε b
    rw [← hτD] at hc
    simp only [hW]
    unfold twistP
    rw [hχ, hc]
  have hdiff : ∀ ε, Cl (g * τD ^ a) ε - Cl g ε - W ε ∈ latPow D d.lattice (m + 1) := fun ε =>
    inLamPow_iff.mp (hCl.2.2.1 g (τD ^ a) ε)
  have hmob : Algebra.mobius (fun ε => Cl (g * τD ^ a) ε - Cl g ε) (univ.erase (Cube.posB m)) ∈
      latPow D d.lattice (m - 1 + 1) := by
    have e : (fun ε => Cl (g * τD ^ a) ε - Cl g ε) =
        fun ε => W ε + (Cl (g * τD ^ a) ε - Cl g ε - W ε) := by
      funext ε
      abel
    rw [e, mobius_add', Cube.mobius_eq_zero_of_indep W _ (Cube.posA m)
      (mem_erase.mpr ⟨posA_ne_posB, mem_univ _⟩) hWi, zero_add]
    exact latPow_mono D d.lattice (by omega)
      (Cube.mobius_mem _ _ (latPow D d.lattice (m + 1)).toAddSubgroup hdiff)
  have h0 := boolResidue_of_mobius hmob
    (le_of_eq (by rw [card_erase_of_mem (mem_univ _), card_univ, card_position hm]))
  rw [boolResidue_sub (hCl.2.1 _) (hCl.2.1 g), sub_eq_zero] at h0
  exact h0

theorem relationError_jvUnits {v : B0198.Arithmetic.Place D.F}
    {Cl' : decomposition D.L v → Cube.BoolVal D m} (φ τ : decomposition D.L v) (N : ℕ) :
    ((Additive.toMul (relationError φ τ N (Cube.JvUnits Q K C v Cl')) : D.Lˣ) : D.L) =
      (zetaL D : D.L) ^ (relationError φ τ N (Cube.JvValue Q K C v Cl')).val := by
  have e : Cube.JvUnits Q K C v Cl' = fun g h => ((rootIncl D.p D.L).comp
      (rootLog (zetaL_spec D)).symm.toAddMonoidHom) (Cube.JvValue Q K C v Cl' g h) := by
    funext g h
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ← rootPow_eq]
    rfl
  rw [e, relationError_map, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change (((Additive.toMul ((rootLog (zetaL_spec D)).symm _) : rootsOfUnity D.p D.L) : D.Lˣ) :
    D.L) = _
  rw [rootLog_symm_apply, Units.val_pow_eq_pow_val]

theorem second_relation (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
    (hBR : Algebra.BooleanExpansion) {E : Set Gal(D.L/D.F)} (hK : Cube.IsControlP Q E K)
    (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (Cube.posB m) ν)) Cl)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posB m) ν)), K.F g = 0)
    (hsel : ∀ g ε ε', ε (Cube.posB m) = ν → ε' (Cube.posB m) = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε (Cube.posB m) ≠ ν →
      Cl (⟨selTau D (Q.cand (Cube.posB m) ν), cand_tau_mem Q (Cube.posB m) ν⟩ ^ a) ε = 0)
    (htop : Algebra.mobius (Cl ⟨selPhi D (Q.cand (Cube.posB m) ν),
      (selPhi_spec D (Q.cand (Cube.posB m) ν)).2⟩) univ = 0) (a : ℕ)
    (hφ : selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a ∈
      decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) :
    relationError (⟨selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a,
        hφ⟩ : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)))
      ⟨selTau D (Q.cand (Cube.posB m) ν), cand_tau_mem Q (Cube.posB m) ν⟩
      (Ideal.absNorm (Q.cand (Cube.posB m) ν).asIdeal)
      (Cube.JvValue Q K C (.inl (Q.cand (Cube.posB m) ν)) Cl) =
      -2 * Cube.c₁ D * Cube.endSign D.p ν * Cube.xiForm D d.lattice (m - 2)
        (K.ZA (selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a))
        Q.zB := by
  have hm := Q.three_le
  have hT := lattice_stable d
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZBτ⟩ := id hK
  set τD : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)) :=
    ⟨selTau D (Q.cand (Cube.posB m) ν), cand_tau_mem Q (Cube.posB m) ν⟩ with hτD
  set φ0D : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)) :=
    ⟨selPhi D (Q.cand (Cube.posB m) ν), (selPhi_spec D (Q.cand (Cube.posB m) ν)).2⟩ with hφ0D
  have hφeq : (⟨selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a,
      hφ⟩ : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) = φ0D * τD ^ a :=
    Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_pow])
  have hτI : τD.1 ∈ Cube.inertiaAt D (Q.cand (Cube.posB m) ν) := (cand_tau Q (Cube.posB m) ν).1
  have hIpow : ∀ n : ℕ, (τD ^ n).1 ∈ Cube.inertiaAt D (Q.cand (Cube.posB m) ν) := fun n => by
    rw [Subgroup.coe_pow]
    exact Subgroup.pow_mem _ hτI n
  have hYpow : ∀ n : ℕ, K.Y (τD ^ n).1 = 0 := fun n => (second_ZA_inertia ν hK (hIpow n)).2.2
  have hYτ : K.Y τD.1 = 0 := (second_ZA_inertia ν hK hτI).2.2
  have hαpow : ∀ n : ℕ, K.α (τD ^ n).1 = 0 := fun n => (second_ZA_inertia ν hK (hIpow n)).1
  have hY1 : K.Y (1 : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))).1 = 0 := by
    simpa only [pow_zero] using hYpow 0
  have hα1 : K.α (1 : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))).1 = 0 := by
    simpa only [pow_zero] using hαpow 0
  have hZhom := second_Z_hom ν hRH hF
  have hZ1 : K.Z (1 : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))).1 = 0 := by
    have e := hZhom 1 1
    rw [mul_one] at e
    have e2 : K.Z (1 : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))).1 +
        K.Z (1 : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))).1 =
        K.Z (1 : decomposition D.L (.inl (Q.cand (Cube.posB m) ν))).1 + 0 := by
      rw [add_zero]
      exact e.symm
    exact add_left_cancel e2
  have hZpow : ∀ n : ℕ, K.Z (τD ^ n).1 = n • K.Z τD.1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, zero_smul]; exact hZ1
    | succ n ih => rw [pow_succ, hZhom, ih, succ_nsmul]
  have hFτ := hF _ (cand_tau_mem Q (Cube.posB m) ν)
  have hzτ : K.Z τD.1 = Pi.single ∅
      (Cube.endSign D.p ν • ((Q.γ (Cube.posB m)).val • Q.label (Cube.posB m))) := by
    have h2 := congrArg (fun X => X.2.1) (hZBτ ν)
    simp only [Cube.ControlData.ZB, hFτ, smul_zero, sub_zero] at h2
    cases ν
    · simp only [Bool.false_eq_true, ↓reduceIte, Cube.CubeData.zB, Prod.snd_neg, Prod.fst_neg,
        Cube.endSign, neg_smul, one_smul, Pi.single_neg] at h2 ⊢
      exact h2
    · simp only [↓reduceIte, Cube.CubeData.zB, Cube.endSign, one_smul] at h2 ⊢
      exact h2
  have hvτ : K.v' τD.1 = Cube.endSign D.p ν * Q.γ (Cube.posB m) := by
    have h3 := congrArg (fun X => X.2.2) (hZBτ ν)
    simp only [Cube.ControlData.ZB] at h3
    cases ν
    · simp only [Bool.false_eq_true, ↓reduceIte, Cube.CubeData.zB, Prod.snd_neg,
        Cube.endSign] at h3 ⊢
      linear_combination -h3
    · simp only [↓reduceIte, Cube.CubeData.zB, Cube.endSign] at h3 ⊢
      linear_combination -h3
  have hAB : Cube.posA m ≠ Cube.posB m := posA_ne_posB
  obtain ⟨j0⟩ : Nonempty (Fin (m - 2)) := ⟨⟨0, by omega⟩⟩
  have hjA : (Sum.inl j0 : Cube.Position m) ≠ Cube.posA m := by simp [Cube.posA]
  have hjB : (Sum.inl j0 : Cube.Position m) ≠ Cube.posB m := by simp [Cube.posB]
  have hRA : ∀ n : ℕ, Cube.boolResidue D d.lattice (Cl (τD ^ n))
      (univ.erase (Cube.posA m)) = 0 := fun n =>
    boolResidue_indep _ (mem_erase.mpr ⟨hjA, mem_univ _⟩)
      (cand_indep_at (Cube.posB m) ν hsel hopp hjB n)
  have hRB : ∀ n : ℕ, Cube.boolResidue D d.lattice (Cl (τD ^ n))
      (univ.erase (Cube.posB m)) = 0 := fun n =>
    boolResidue_indep _ (mem_erase.mpr ⟨hAB, mem_univ _⟩)
      (cand_indep_at (Cube.posB m) ν hsel hopp hAB n)
  have hRA1 : Cube.boolResidue D d.lattice (Cl 1) (univ.erase (Cube.posA m)) = 0 := by
    simpa only [pow_zero] using hRA 0
  have hRB1 : Cube.boolResidue D d.lattice (Cl 1) (univ.erase (Cube.posB m)) = 0 := by
    simpa only [pow_zero] using hRB 0
  have hRBφ : Cube.boolResidue D d.lattice
      (Cl ⟨selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a, hφ⟩)
      (univ.erase (Cube.posB m)) = 0 := by
    have hs := second_residue_shift ν hCl hsel hopp φ0D a
    rw [← hτD] at hs
    rw [hφeq, hs]
    have hmf := mobius_face (Cl φ0D) (Cube.posB m) ν (Cl φ0D fun _ => ν)
      (fun ε hε => hsel φ0D ε (fun _ => ν) hε rfl) htop
      ⟨Cube.posA m, mem_erase.mpr ⟨hAB, mem_univ _⟩⟩
    unfold Cube.boolResidue
    rw [hmf, map_zero, toResidue_of_mem (zero_mem _)]
    rfl
  have huniv : (univ : Finset (Fin (m - 2))) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨j0, mem_univ j0⟩
  have hsu : (Pi.single ∅ (Cube.endSign D.p ν • ((Q.γ (Cube.posB m)).val •
      Q.label (Cube.posB m))) : PrefixRingP D d.lattice (m - 2)) univ = 0 :=
    by rw [Pi.single_eq_of_ne huniv]
  have huφ : K.u (selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a) =
    0 := second_u ν hRH ⟨_, hφ⟩
  have hFφ : K.F (selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a) =
    0 := hF _ hφ
  have hN1 : (Ideal.absNorm (Q.cand (Cube.posB m) ν).asIdeal : ZMod D.p) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Q.cand_norm _ ν
  have raw : relationError (⟨selPhi D (Q.cand (Cube.posB m) ν) *
        selTau D (Q.cand (Cube.posB m) ν) ^ a, hφ⟩ :
        decomposition D.L (.inl (Q.cand (Cube.posB m) ν))) τD
      (Ideal.absNorm (Q.cand (Cube.posB m) ν).asIdeal)
      (Cube.JvValue Q K C (.inl (Q.cand (Cube.posB m) ν)) Cl) =
      -Cube.residueForm D d.lattice
          (K.Y (selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a) univ)
          (Cube.endSign D.p ν • ((Q.γ (Cube.posB m)).val • Q.label (Cube.posB m))) +
        2 * K.α (selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a) *
          (Cube.endSign D.p ν * Q.γ (Cube.posB m)) -
        (Ideal.absNorm (Q.cand (Cube.posB m) ν).asIdeal : ZMod D.p) * ((-1) ^ (m - 2) *
          Cube.residueForm D d.lattice
            (Cube.endSign D.p ν • ((Q.γ (Cube.posB m)).val • Q.label (Cube.posB m)))
            (K.Y (selPhi D (Q.cand (Cube.posB m) ν) *
              selTau D (Q.cand (Cube.posB m) ν) ^ a) univ)) := by
    unfold relationError
    simp only [jv_second_end ν hBC hOC hBR hGL hRH hCl hF, hYpow, hYτ, hY1, hα1, hαpow, hZpow,
      hzτ, hZ1, hvτ, hRA, hRB, hRA1, hRB1, hRBφ, Pi.single_eq_same, Pi.smul_apply, hsu,
      smul_zero, Pi.zero_apply, sub_zero, rf_zero_left hOC hT, rf_zero_right hOC hT,
      prefixForm_zero_left hOC, prefixForm_zero_right hOC, prefixForm_nsmul_left hOC,
      prefixForm_single_empty_left hOC, neg_zero, sub_self, sum_const_zero, add_zero,
      mul_zero, zero_mul]
    ring
  have hpar : (-1 : ZMod D.p) ^ (m - 2) * ((levelSign D d.lattice : ℤ) : ZMod D.p) = 1 := by
    rw [← Q.parity]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [hk, Nat.add_sub_cancel, ← pow_add]
    exact Even.neg_one_pow ⟨k + 1, by omega⟩
  rw [raw, hN1, rf_symm hOC hT (K.Y (selPhi D (Q.cand (Cube.posB m) ν) *
    selTau D (Q.cand (Cube.posB m) ν) ^ a) univ), rf_smul_right hOC hT]
  simp only [Cube.xiForm, Cube.ControlData.ZA, Cube.CubeData.zB, huφ, hFφ, ZMod.val_zero,
    zero_smul, sub_zero, neg_zero, prefixForm_single_empty hOC, show Cube.c₁ D = 1 from rfl]
  linear_combination (-(Cube.endSign D.p ν * Cube.residueForm D d.lattice
    (K.Y (selPhi D (Q.cand (Cube.posB m) ν) * selTau D (Q.cand (Cube.posB m) ν) ^ a) univ)
    ((Q.γ (Cube.posB m)).val • Q.label (Cube.posB m)))) * hpar

theorem second_entry (hAC : Main.LevelColumnsP) (hBC : Algebra.BooleanCoefficients)
    (hOC : Algebra.OperatorCoefficients) (hBR : Algebra.BooleanExpansion)
    {E : Set Gal(D.L/D.F)} (hK : Cube.IsControlP Q E K) (hGL : Cube.IsGlobalLift Q K C)
    (hRH : Cube.ValueHyp Q C K)
    (hcol : Cube.ColourHyp K (.inl (Q.cand (Cube.posB m) ν)) (.secondEnd ν)) :
    ∃ Cl : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)) → Cube.BoolVal D m,
      Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (Cube.posB m) ν)) Cl ∧
      IsTameInflated D.p D.F D.L (Q.cand (Cube.posB m) ν)
        (Cube.JvUnits Q K C (.inl (Q.cand (Cube.posB m) ν)) Cl) ∧
      ∀ φ ∈ frobLifts D (Q.cand (Cube.posB m) ν),
        ∀ (hφ : φ ∈ decomposition D.L (.inl (Q.cand (Cube.posB m) ν)))
          (hτ : selTau D (Q.cand (Cube.posB m) ν) ∈
            decomposition D.L (.inl (Q.cand (Cube.posB m) ν))),
          (zetaL D : D.L) ^ (-2 * Cube.c₁ D * Cube.endSign D.p ν *
            Cube.xiForm D d.lattice (m - 2) (K.ZA φ) Q.zB).val =
          ((Additive.toMul (relationError
            (⟨φ, hφ⟩ : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)))
            ⟨selTau D (Q.cand (Cube.posB m) ν), hτ⟩
            (Ideal.absNorm (Q.cand (Cube.posB m) ν).asIdeal)
            (Cube.JvUnits Q K C (.inl (Q.cand (Cube.posB m) ν)) Cl)) : D.Lˣ) : D.L) := by
  obtain ⟨hF, -⟩ := hcol
  obtain ⟨Cl, hCl, hsel, hopp, htame, htop⟩ := cand_interpolant hAC hBC hGL (Cube.posB m) ν
  have hqp := Q.cand_coprime (Cube.posB m) ν
  have hqS := Q.cand_not_bad (Cube.posB m) ν
  have hN := Q.cand_norm (Cube.posB m) ν
  obtain ⟨-, -, -, -, -, -, hlcZ, -, -, -, -, -, -⟩ := id hK
  have hκ : ∀ g : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)),
      cyclotomicModP D g.1 = 1 := fun g => cyclotomicModP_eq_one D g.1
    (zeta_fixed d hqp hN g.1 (stabilizer_le_decomposition d hqS hqp g.2))
  have hZk : ∀ k ∈ tameKernel D.p D.F D.L (Q.cand (Cube.posB m) ν), K.Z k = 0 := by
    have := residue_finite (lattice_stable d) 1
    intro k hk
    refine inertia_hom_vanishing D _ hqp (PrefixRingP D d.lattice (m - 2)) K.Z hlcZ
      (fun g hg h hh => ?_) k (tameKernel_le_inertia hk) ?_
    · exact second_Z_hom ν hRH hF ⟨g, Ideal.inertia_le_stabilizer _ hg⟩
        ⟨h, Ideal.inertia_le_stabilizer _ hh⟩
    · intro π y hπ hy
      exact ((mem_tameKernel D.p D.F D.L _ k).mp hk).2 1 π y hπ (by rw [pow_one]; exact hy)
  have hvk : ∀ k ∈ tameKernel D.p D.F D.L (Q.cand (Cube.posB m) ν), K.v' k = 0 := by
    intro k hk
    rw [(hRH.2.2.2 k).2]
    exact eta_of_chi (Q := Q) (fun ε => chi_tameKernel (Q.χ ε) hqp hk) (Cube.posB m)
  have hinf : ∀ g h k k' : decomposition D.L (.inl (Q.cand (Cube.posB m) ν)),
      k.1 ∈ tameKernel D.p D.F D.L (Q.cand (Cube.posB m) ν) →
      k'.1 ∈ tameKernel D.p D.F D.L (Q.cand (Cube.posB m) ν) →
      Cube.JvValue Q K C (.inl (Q.cand (Cube.posB m) ν)) Cl (g * k) (h * k') =
        Cube.JvValue Q K C (.inl (Q.cand (Cube.posB m) ν)) Cl g h := by
    intro g h k k' hk hk'
    have hkI := second_ZA_inertia ν hK (tameKernel_le_inertia hk)
    have hk'I := second_ZA_inertia ν hK (tameKernel_le_inertia hk')
    rw [jv_second_end ν hBC hOC hBR hGL hRH hCl hF, jv_second_end ν hBC hOC hBR hGL hRH hCl hF]
    simp only [second_Y_hom ν hRH hF, second_Z_hom ν hRH hF, second_alpha_hom ν hOC hRH hF hκ,
      second_v_hom ν hRH, hkI.1, hkI.2.2, hk'I.2.2, hZk k.1 hk, hZk k'.1 hk',
      hvk k'.1 hk', add_zero, boolResidue_tame (Cube.posB m) ν hCl htame g k hk]
  refine ⟨Cl, hCl, fun g h k k' hk hk' => ?_, ?_⟩
  · unfold Cube.JvUnits Cube.Jv
    rw [hinf g h k k' hk hk']
  · intro φ hφL hφ hτ
    obtain ⟨a, rfl⟩ := hφL
    rw [relationError_jvUnits]
    exact congrArg (fun x : ZMod D.p => (zetaL D : D.L) ^ x.val)
      (second_relation ν hBC hOC hBR hK hGL hRH hCl hF hsel hopp htop a hφ).symm

end SecondEnd

end B0199.Moment.Local
