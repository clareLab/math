module

public import B0199.Moment.Local.GammaEntries

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem mobius_face {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M]
    (X : Algebra.Cube S → M) (s : S) (ν : Bool) (c : M) (hX : ∀ ε, ε s = ν → X ε = c)
    (htop : Algebra.mobius X univ = 0) (hne : (univ.erase s).Nonempty) :
    Algebra.mobius X (univ.erase s) = 0 := by
  obtain ⟨t, ht⟩ := hne
  set W : Algebra.Cube S → M := fun ε => X ε - c with hW
  have hWX : ∀ J : Finset S, t ∈ J → Algebra.mobius W J = Algebra.mobius X J := fun J hJ => by
    rw [hW, Cube.mobius_sub, Cube.mobius_eq_zero_of_indep (fun _ => c) J t hJ fun _ _ => rfl,
      sub_zero]
  have hW0 : ∀ ε, ε s = ν → W ε = 0 := fun ε hε => by
    rw [hW]
    simp only [hX ε hε, sub_self]
  rw [← hWX _ ht]
  rw [← hWX _ (mem_univ t)] at htop
  have hcs : ∀ ε : Algebra.Cube S, Algebra.cornerSet ε ⊆ univ.erase s ↔ ε s = false := by
    intro ε
    constructor
    · intro h
      by_contra h'
      have hs : s ∈ Algebra.cornerSet ε := by
        simp only [Algebra.cornerSet, mem_filter, mem_univ, true_and]
        simpa using h'
      exact (mem_erase.mp (h hs)).1 rfl
    · intro h x hx
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      simp [Algebra.cornerSet, h] at hx
  cases ν
  · unfold Algebra.mobius
    refine sum_eq_zero fun ε hε => ?_
    rw [hW0 ε ((hcs ε).mp (mem_filter.mp hε).2), smul_zero]
  · have key : Algebra.mobius W univ = -Algebra.mobius W (univ.erase s) := by
      unfold Algebra.mobius
      rw [← sum_filter_add_sum_filter_not (univ.filter fun ε : Algebra.Cube S =>
        Algebra.cornerSet ε ⊆ univ) (fun ε => ε s = false)]
      have h1 : ∑ ε ∈ (univ.filter fun ε : Algebra.Cube S => Algebra.cornerSet ε ⊆ univ).filter
          (fun ε => ¬ ε s = false),
          ((-1 : ℤ) ^ ((univ : Finset S).card - (Algebra.cornerSet ε).card)) • W ε = 0 := by
        refine sum_eq_zero fun ε hε => ?_
        have hε' : ε s = true := by simpa using (mem_filter.mp hε).2
        rw [hW0 ε hε', smul_zero]
      rw [h1, add_zero, ← sum_neg_distrib]
      have hset : (univ.filter fun ε : Algebra.Cube S => Algebra.cornerSet ε ⊆ univ).filter
          (fun ε => ε s = false) =
          univ.filter fun ε : Algebra.Cube S => Algebra.cornerSet ε ⊆ univ.erase s := by
        ext ε
        simp only [mem_filter, mem_univ, true_and, subset_univ, hcs ε]
      rw [hset]
      refine sum_congr rfl fun ε hε => ?_
      have hsub := card_le_card (mem_filter.mp hε).2
      rw [card_erase_of_mem (mem_univ s)] at hsub ⊢
      have hpos : 1 ≤ (univ : Finset S).card := card_pos.mpr ⟨s, mem_univ s⟩
      rw [show (univ : Finset S).card - (Algebra.cornerSet ε).card =
        ((univ : Finset S).card - 1 - (Algebra.cornerSet ε).card) + 1 by omega, pow_succ,
        mul_neg_one, neg_smul]
    rw [key, neg_eq_zero] at htop
    exact htop

theorem prefixForm_single_empty (hOC : Algebra.OperatorCoefficients) {t : ℕ}
    (X : PrefixRingP D d.lattice t) (y : Residue D d.lattice 1) :
    Cube.prefixForm D d.lattice t X (Pi.single ∅ y) =
      Cube.residueForm D d.lattice (X univ) y := by
  have hT := lattice_stable d
  unfold Cube.prefixForm
  rw [sum_eq_single univ]
  · rw [Finset.sdiff_self, card_empty, pow_zero, one_mul, Pi.single_eq_same]
  · intro J _ hJ
    have hne : univ \ J ≠ ∅ := fun h => hJ (eq_univ_of_forall fun x => by
      by_contra hx
      have hx' : x ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ x, hx⟩
      rw [h] at hx'
      simp at hx')
    rw [Pi.single_eq_of_ne hne, rf_zero_right hOC hT, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

section Candidate

variable (s : Cube.Position m) (ν : Bool)
  {Cl : decomposition D.L (.inl (Q.cand s ν)) → Cube.BoolVal D m}

theorem cand_indep_at
    (hsel : ∀ g ε ε', ε s = ν → ε' s = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε s ≠ ν →
      Cl (⟨selTau D (Q.cand s ν), cand_tau_mem Q s ν⟩ ^ a) ε = 0)
    {t : Cube.Position m} (ht : t ≠ s) (a : ℕ) (ε : Algebra.Cube (Cube.Position m))
    (b : Bool) :
    Cl (⟨selTau D (Q.cand s ν), cand_tau_mem Q s ν⟩ ^ a) (Function.update ε t b) =
      Cl (⟨selTau D (Q.cand s ν), cand_tau_mem Q s ν⟩ ^ a) ε := by
  have hu : Function.update ε t b s = ε s := Function.update_of_ne (Ne.symm ht) _ _
  by_cases hε : ε s = ν
  · exact hsel _ _ _ (hu.trans hε) hε
  · rw [hopp a _ (by rw [hu]; exact hε), hopp a _ hε]

theorem residueAct_cand {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl (Q.cand s ν)))
    (x : Residue D d.lattice 1) : residueAct D d.lattice 1 g x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk ⟨D.ρ g y, lat_rho D d.lattice g y y.2⟩ : Residue D d.lattice 1) =
    Submodule.Quotient.mk y
  rw [mk_eq_mk_iff]
  exact latPow_mono D d.lattice (by omega) (kprime_rho (cand_decomposition Q s ν hg) y.2)

theorem prefixAct_cand {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl (Q.cand s ν)))
    (hη : ∀ i, Q.η (Sum.inl i) g = 0) (f : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct g f = f := by
  funext J
  change ∑ I ∈ J.powerset, (∏ i ∈ I, Q.η (Sum.inl i) g).val •
    residueAct D d.lattice 1 g (f (J \ I)) = f J
  rw [sum_eq_single ∅]
  · rw [prod_empty, sdiff_empty, ZMod.val_one, one_smul, residueAct_cand s ν hg]
  · intro I _ hI
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hI
    rw [prod_eq_zero hi (hη i), ZMod.val_zero, zero_smul]
  · intro h
    exact absurd (empty_mem_powerset J) h

end Candidate

section FirstEnd

variable (ν : Bool) {Cl : decomposition D.L (.inl (Q.cand (Cube.posA m) ν)) → Cube.BoolVal D m}

theorem first_prefixAct (g : decomposition D.L (.inl (Q.cand (Cube.posA m) ν)))
    (f : PrefixRingP D d.lattice (m - 2)) : Q.prefixAct g.1 f = f :=
  prefixAct_cand (Cube.posA m) ν g.2
    (fun i => Q.η_other _ _ ν (by simp [Cube.posA]) g.1 g.2) f

theorem first_v (hRH : Cube.ValueHyp Q C K)
    (g : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))) : K.v' g.1 = 0 := by
  rw [(hRH.2.2.2 g.1).2]
  exact Q.η_other _ _ ν posA_ne_posB g.1 g.2

theorem first_Y_hom (hRH : Cube.ValueHyp Q C K)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posA m) ν)), K.F g = 0)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))) :
    K.Y (g * h).1 = K.Y g.1 + K.Y h.1 := by
  have e := (hRH.2.2.1 g.1 h.1).2.2.1
  simp only [first_prefixAct ν g, hF h.1 h.2, smul_zero, add_zero] at e
  exact e

theorem first_Z_hom (hRH : Cube.ValueHyp Q C K)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posA m) ν)), K.F g = 0)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))) :
    K.Z (g * h).1 = K.Z g.1 + K.Z h.1 := by
  have e := (hRH.2.2.1 g.1 h.1).2.2.2.1
  simp only [first_prefixAct ν g, hF h.1 h.2, smul_zero, add_zero] at e
  exact e

theorem first_Z_inertia {E : Set Gal(D.L/D.F)} (hK : Cube.IsControlP Q E K) {k : Gal(D.L/D.F)}
    (hk : k ∈ Cube.inertiaAt D (Q.cand (Cube.posA m) ν)) : K.Z k = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hZBI, -, -⟩ := hK
  have hne : ∀ ν', Q.cand (Cube.posA m) ν ≠ Q.cand (Cube.posB m) ν' := fun ν' h =>
    posA_ne_posB (congrArg Prod.fst (@Q.cand_injective (Cube.posA m, ν) (Cube.posB m, ν') h))
  exact (zB_zero (hZBI _ (Q.cand_not_enlarged _ ν) hne k hk)).2.2

theorem jv_first_end (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
    (hBR : Algebra.BooleanExpansion) (hGL : Cube.IsGlobalLift Q K C)
    (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (Cube.posA m) ν)) Cl)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posA m) ν)), K.F g = 0)
    (g h : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))) :
    Cube.JvValue Q K C (.inl (Q.cand (Cube.posA m) ν)) Cl g h =
      -Cube.residueForm D d.lattice
          (K.Z g univ - Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posA m)))
          (K.Y h ∅) -
        Cube.residueForm D d.lattice
          (K.Y g univ - Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posB m)))
          (K.Z h ∅) +
        Cube.prefixForm D d.lattice (m - 2) (K.Z g) (K.Y h) := by
  have hP := first_prefixAct (Q := Q) ν g
  have hFg := hF g.1 g.2
  have hFh := hF h.1 h.2
  have hvg := first_v ν hRH g
  have hvh := first_v ν hRH h
  have hH : Cube.cochainH Q K g h = -Cube.prefixForm D d.lattice (m - 2) (K.Z g) (K.Y h) := by
    unfold Cube.cochainH Cube.cochainValue
    simp only [hFg, hFh, hP, hvg, hvh, ← prefixPair_eq hOC, map_zero]
    ring
  rw [jv_local hBC hOC hBR hGL hRH hCl, hH]
  simp only [hP, hFh, hvg, Pi.zero_apply, smul_zero, add_zero, ZMod.val_zero,
    prefixForm_zero_right hOC]
  ring

theorem first_relation (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
    (hBR : Algebra.BooleanExpansion) {E : Set Gal(D.L/D.F)} (hK : Cube.IsControlP Q E K)
    (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (Cube.posA m) ν)) Cl)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posA m) ν)), K.F g = 0)
    (hsel : ∀ g ε ε', ε (Cube.posA m) = ν → ε' (Cube.posA m) = ν → Cl g ε = Cl g ε')
    (hopp : ∀ (a : ℕ) ε, ε (Cube.posA m) ≠ ν →
      Cl (⟨selTau D (Q.cand (Cube.posA m) ν), cand_tau_mem Q (Cube.posA m) ν⟩ ^ a) ε = 0)
    (htop : Algebra.mobius (Cl ⟨selPhi D (Q.cand (Cube.posA m) ν),
      (selPhi_spec D (Q.cand (Cube.posA m) ν)).2⟩) univ = 0) (N : ℕ) :
    relationError (⟨selPhi D (Q.cand (Cube.posA m) ν), (selPhi_spec D (Q.cand (Cube.posA m) ν)).2⟩ :
        decomposition D.L (.inl (Q.cand (Cube.posA m) ν)))
      ⟨selTau D (Q.cand (Cube.posA m) ν), cand_tau_mem Q (Cube.posA m) ν⟩ N
      (Cube.JvValue Q K C (.inl (Q.cand (Cube.posA m) ν)) Cl) = 0 := by
  have hm := Q.three_le
  have hT := lattice_stable d
  set τD : decomposition D.L (.inl (Q.cand (Cube.posA m) ν)) :=
    ⟨selTau D (Q.cand (Cube.posA m) ν), cand_tau_mem Q (Cube.posA m) ν⟩ with hτD
  set φD : decomposition D.L (.inl (Q.cand (Cube.posA m) ν)) :=
    ⟨selPhi D (Q.cand (Cube.posA m) ν), (selPhi_spec D (Q.cand (Cube.posA m) ν)).2⟩ with hφD
  have hτI : τD.1 ∈ Cube.inertiaAt D (Q.cand (Cube.posA m) ν) := (cand_tau Q (Cube.posA m) ν).1
  have hZpow : ∀ n : ℕ, K.Z (τD ^ n).1 = 0 := fun n =>
    first_Z_inertia ν hK (by rw [Subgroup.coe_pow]; exact Subgroup.pow_mem _ hτI n)
  have hZτ : K.Z τD.1 = 0 := first_Z_inertia ν hK hτI
  have hZ1 : K.Z (1 : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))).1 = 0 := by
    simpa only [pow_zero] using hZpow 0
  have hYhom := first_Y_hom ν hRH hF
  have hY1 : K.Y (1 : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))).1 = 0 := by
    have e := hYhom 1 1
    rw [mul_one] at e
    have e2 : K.Y (1 : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))).1 +
        K.Y (1 : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))).1 =
        K.Y (1 : decomposition D.L (.inl (Q.cand (Cube.posA m) ν))).1 + 0 := by
      rw [add_zero]
      exact e.symm
    exact add_left_cancel e2
  have hYpow : ∀ n : ℕ, K.Y (τD ^ n).1 = n • K.Y τD.1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, zero_smul]; exact hY1
    | succ n ih => rw [pow_succ, hYhom, ih, succ_nsmul]
  have hYτ : ∃ y, K.Y τD.1 = Pi.single ∅ y := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hZAτ, -⟩ := hK
    have h2 := congrArg (fun X => X.2.1) (hZAτ ν)
    have hFτ := hF _ (cand_tau_mem Q (Cube.posA m) ν)
    simp only [Cube.ControlData.ZA, hFτ, smul_zero, sub_zero] at h2
    cases ν
    · simp only [Bool.false_eq_true, ↓reduceIte, Cube.CubeData.zA, Prod.snd_neg] at h2
      exact ⟨_, h2.trans (Pi.single_neg _ _).symm⟩
    · simp only [↓reduceIte, Cube.CubeData.zA] at h2
      exact ⟨_, h2⟩
  have hAB : Cube.posB m ≠ Cube.posA m := posA_ne_posB.symm
  obtain ⟨j0⟩ : Nonempty (Fin (m - 2)) := ⟨⟨0, by omega⟩⟩
  have hjA : (Sum.inl j0 : Cube.Position m) ≠ Cube.posA m := by simp [Cube.posA]
  have hjB : (Sum.inl j0 : Cube.Position m) ≠ Cube.posB m := by simp [Cube.posB]
  have hRA : ∀ n : ℕ, Cube.boolResidue D d.lattice (Cl (τD ^ n))
      (univ.erase (Cube.posA m)) = 0 := fun n =>
    boolResidue_indep _ (mem_erase.mpr ⟨hAB, mem_univ _⟩)
      (cand_indep_at (Cube.posA m) ν hsel hopp hAB n)
  have hRB : ∀ n : ℕ, Cube.boolResidue D d.lattice (Cl (τD ^ n))
      (univ.erase (Cube.posB m)) = 0 := fun n =>
    boolResidue_indep _ (mem_erase.mpr ⟨hjB, mem_univ _⟩)
      (cand_indep_at (Cube.posA m) ν hsel hopp hjA n)
  have hRA1 : Cube.boolResidue D d.lattice (Cl 1) (univ.erase (Cube.posA m)) = 0 := by
    simpa only [pow_zero] using hRA 0
  have hRB1 : Cube.boolResidue D d.lattice (Cl 1) (univ.erase (Cube.posB m)) = 0 := by
    simpa only [pow_zero] using hRB 0
  have hRAφ : Cube.boolResidue D d.lattice (Cl φD) (univ.erase (Cube.posA m)) = 0 := by
    have hmf := mobius_face (Cl φD) (Cube.posA m) ν (Cl φD fun _ => ν)
      (fun ε hε => hsel φD ε (fun _ => ν) hε rfl) htop
      ⟨Cube.posB m, mem_erase.mpr ⟨hAB, mem_univ _⟩⟩
    unfold Cube.boolResidue
    rw [hmf, map_zero, toResidue_of_mem (zero_mem _)]
    rfl
  obtain ⟨y, hy⟩ := hYτ
  have huniv : (univ : Finset (Fin (m - 2))) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨j0, mem_univ j0⟩
  have hsu : (Pi.single ∅ y : PrefixRingP D d.lattice (m - 2)) univ = 0 :=
    by rw [Pi.single_eq_of_ne huniv]
  unfold relationError
  simp only [jv_first_end ν hBC hOC hBR hGL hRH hCl hF, hZpow, hZτ, hZ1, hRA, hRB, hRA1, hRB1,
    hRAφ, hYpow, hy, hY1, Pi.single_eq_same, Pi.smul_apply, hsu, smul_zero, Pi.zero_apply,
    sub_zero, rf_zero_left hOC hT, rf_zero_right hOC hT, prefixForm_zero_left hOC,
    prefixForm_single_empty hOC, neg_zero, sub_self, sum_const_zero, add_zero]
  ring

theorem first_entry (hAC : Main.LevelColumnsP) (hBC : Algebra.BooleanCoefficients)
    (hOC : Algebra.OperatorCoefficients) (hBR : Algebra.BooleanExpansion)
    (hCI : Algebra.CochainIdentity) (hR : Algebra.RelationErrorTame) {E : Set Gal(D.L/D.F)}
    (hK : Cube.IsControlP Q E K) (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hF : ∀ g ∈ decomposition D.L (.inl (Q.cand (Cube.posA m) ν)), K.F g = 0) :
    ∃ Cl : decomposition D.L (.inl (Q.cand (Cube.posA m) ν)) → Cube.BoolVal D m,
      Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand (Cube.posA m) ν)) Cl ∧
      IsBoundary (show ((unitsModule D.F D.L).restrict
          (decomposition D.L (.inl (Q.cand (Cube.posA m) ν)))).Two from
        Cube.JvUnits Q K C (.inl (Q.cand (Cube.posA m) ν)) Cl) := by
  obtain ⟨Cl, hCl, hsel, hopp, htame, htop⟩ := cand_interpolant hAC hBC hGL (Cube.posA m) ν
  have hqp := Q.cand_coprime (Cube.posA m) ν
  have hqS := Q.cand_not_bad (Cube.posA m) ν
  have hN := Q.cand_norm (Cube.posA m) ν
  obtain ⟨hφF, hφD⟩ := selPhi_spec D (Q.cand (Cube.posA m) ν)
  obtain ⟨-, -, -, -, -, hlcY, hlcZ, -, -, -, -, -, -⟩ := id hK
  set ω := Cube.JvValue Q K C (.inl (Q.cand (Cube.posA m) ν)) Cl with hωdef
  have hκ : ∀ g : decomposition D.L (.inl (Q.cand (Cube.posA m) ν)),
      cyclotomicModP D g.1 = 1 := fun g => cyclotomicModP_eq_one D g.1
    (zeta_fixed d hqp hN g.1 (stabilizer_le_decomposition d hqS hqp g.2))
  have hcoc : ∀ g h k, ω g h + ω (g * h) k = ω h k + ω g (h * k) := by
    intro g h k
    have e := jv_cocycle hBC hOC hBR hCI hGL hRH hCl g h k
    rw [hκ g] at e
    linear_combination -e
  have hYk : ∀ k ∈ tameKernel D.p D.F D.L (Q.cand (Cube.posA m) ν), K.Y k = 0 := by
    have := residue_finite (lattice_stable d) 1
    intro k hk
    refine inertia_hom_vanishing D _ hqp (PrefixRingP D d.lattice (m - 2)) K.Y hlcY
      (fun g hg h hh => ?_) k (tameKernel_le_inertia hk) ?_
    · exact first_Y_hom ν hRH hF ⟨g, Ideal.inertia_le_stabilizer _ hg⟩
        ⟨h, Ideal.inertia_le_stabilizer _ hh⟩
    · intro π y hπ hy
      exact ((mem_tameKernel D.p D.F D.L _ k).mp hk).2 1 π y hπ (by rw [pow_one]; exact hy)
  have hlc : IsLocallyConstant (Function.uncurry ω) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨g0, h0⟩
    have h1 := (IsLocallyConstant.iff_eventually_eq _).mp hCl.1 g0
    have h2 := (IsLocallyConstant.iff_eventually_eq _).mp hlcY g0.1
    have h3 := (IsLocallyConstant.iff_eventually_eq _).mp hlcZ g0.1
    have h4 := (IsLocallyConstant.iff_eventually_eq _).mp hlcY h0.1
    have h5 := (IsLocallyConstant.iff_eventually_eq _).mp hlcZ h0.1
    filter_upwards [(continuous_fst.tendsto (g0, h0)).eventually h1,
      ((continuous_subtype_val.comp continuous_fst).tendsto (g0, h0)).eventually h2,
      ((continuous_subtype_val.comp continuous_fst).tendsto (g0, h0)).eventually h3,
      ((continuous_subtype_val.comp continuous_snd).tendsto (g0, h0)).eventually h4,
      ((continuous_subtype_val.comp continuous_snd).tendsto (g0, h0)).eventually h5]
      with x hx1 hx2 hx3 hx4 hx5
    change Cl x.1 = Cl g0 at hx1
    change K.Y x.1.1 = K.Y g0.1 at hx2
    change K.Z x.1.1 = K.Z g0.1 at hx3
    change K.Y x.2.1 = K.Y h0.1 at hx4
    change K.Z x.2.1 = K.Z h0.1 at hx5
    show ω x.1 x.2 = ω g0 h0
    rw [hωdef, jv_first_end ν hBC hOC hBR hGL hRH hCl hF,
      jv_first_end ν hBC hOC hBR hGL hRH hCl hF, hx1, hx2, hx3, hx4, hx5]
  have hinf : ∀ g h k k' : decomposition D.L (.inl (Q.cand (Cube.posA m) ν)),
      k.1 ∈ tameKernel D.p D.F D.L (Q.cand (Cube.posA m) ν) →
      k'.1 ∈ tameKernel D.p D.F D.L (Q.cand (Cube.posA m) ν) → ω (g * k) (h * k') = ω g h := by
    intro g h k k' hk hk'
    rw [hωdef, jv_first_end ν hBC hOC hBR hGL hRH hCl hF,
      jv_first_end ν hBC hOC hBR hGL hRH hCl hF]
    simp only [first_Y_hom ν hRH hF, first_Z_hom ν hRH hF, hYk k.1 hk, hYk k'.1 hk',
      first_Z_inertia ν hK (tameKernel_le_inertia hk),
      first_Z_inertia ν hK (tameKernel_le_inertia hk'), add_zero,
      boolResidue_tame (Cube.posA m) ν hCl htame g k hk]
  have h0 := first_relation ν hBC hOC hBR hK hGL hRH hCl hF hsel hopp htop
    (Ideal.absNorm (Q.cand (Cube.posA m) ν).asIdeal)
  obtain ⟨f, hf, hfe⟩ := tame_boundary hR D.odd (zetaL_spec D) hqp hN
    (selTau D (Q.cand (Cube.posA m) ν)) (selPhi D (Q.cand (Cube.posA m) ν))
    (cand_tau Q (Cube.posA m) ν) hφD hφF ω hlc hcoc hinf h0
  refine ⟨Cl, hCl, jvUnits_isBoundary f hf fun g h => ?_⟩
  rw [← hωdef, hfe g h, hκ g, one_mul]

end FirstEnd

end B0199.Moment.Local
