module

public import B0199.Moment.Cube.GlobalLift

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem exists_globalLift (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) (hbox : Algebra.BoxDivisibilityCore)
    (hpu : Algebra.PrefixUniquenessAbstract) (hOC : Algebra.OperatorCoefficients)
    (Q : CubeData D d m) {E : Set Gal(D.L/D.F)} (hE : IsSeparatingSet d ↑Q.inactive E)
    {K : ControlData D d m} (hK : IsControlP Q E K)
    (hsepc : ∀ g ∈ E, ∀ ε, Q.c ε g = Q.c (fun _ => false) g)
    (htop : ∀ g, mobius (fun ε => Q.c ε g) univ = 0)
    (hχI : ∀ q, q ∉ enlargedSet D → q ∉ Q.inactive → ∀ ε, (∀ s, q ≠ Q.cand s (ε s)) →
      ∀ k ∈ inertiaAt D q, (Q.χ ε).1 k = 1) :
    ∃ (M : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2)) (C : Gal(D.L/D.F) → BoolVal D m),
      IsGlobalLift Q { K with mixed := M } C ∧ ValueHyp Q C { K with mixed := M } := by
  classical
  have hm := Q.three_le
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := B0199.Moment.lattice_stable d
  have hKc := hK
  obtain ⟨hPP, hlaw, huv, hα, hα', hY, hZ, hEK, -, hIA, hIB, -, -⟩ := hK
  have hsel : ∀ s₀ ν s, s ≠ s₀ → ∀ (ε : Cube (Position m)) b,
      Q.c (Function.update ε s b) (selTau D (Q.cand s₀ ν)) = Q.c ε (selTau D (Q.cand s₀ ν)) := by
    intro s₀ ν s hs ε b
    have e : Function.update ε s b s₀ = ε s₀ := Function.update_of_ne hs.symm _ _
    by_cases h : ε s₀ = ν
    · have h1 := Q.c_tame s₀ (Function.update ε s b) ε
      rw [e, h] at h1
      exact h1
    · rw [c_unselected hT hS Q hχI s₀ ν _ (by rw [e]; exact h),
        c_unselected hT hS Q hχI s₀ ν ε h]
  have hzero : ∀ q, q ∉ enlargedSet D → q ∉ Q.inactive → (∀ s ν, q ≠ Q.cand s ν) →
      ∀ ε, ∀ k ∈ inertiaAt D q, Q.c ε k = 0 := by
    intro q hq hqZ hqc ε k hk
    exact localAllowed_inertia (fun h => hq ((hS D).1 h))
      (hχI q hq hqZ ε fun s => hqc s (ε s)) ((Q.c_mem ε).2.2 (.inl q))
      ⟨k, inertia_le_decomposition q hk⟩ hk
  have htau : ∀ q, q ∉ enlargedSet D → q ∉ (↑Q.inactive : Set (PrimeIdeal D.F)) →
      ∀ J : Finset (Position m), 2 ≤ J.card → ∃ s ∈ J, ∀ ε b,
        Q.c (Function.update ε s b) (selTau D q) = Q.c ε (selTau D q) := by
    intro q hq hqZ J hJ
    by_cases hx : ∃ s₀ ν, q = Q.cand s₀ ν
    · obtain ⟨s₀, ν, rfl⟩ := hx
      obtain ⟨s, hs, hne⟩ := exists_mem_ne (by omega : 1 < J.card) s₀
      exact ⟨s, hs, hsel s₀ ν s hne⟩
    · simp only [not_exists] at hx
      obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < J.card)
      have hτ := selTau_mem_inertia hT hS hq
      exact ⟨s, hs, fun ε b => by rw [hzero q hq hqZ hx _ _ hτ, hzero q hq hqZ hx _ _ hτ]⟩
  have hdiv : ∀ g (J : Finset (Position m)), J.card ≤ m - 1 →
      mobius (fun ε => residueLift D d.lattice (Q.c ε g)) J ∈
        Algebra.lamPowSet D.Z (latSub D d.lattice) J.card := fun g J hJ =>
    cube_divisibility hT hS hL hbox d (show 1 ≤ m - 1 by omega) (↑Q.inactive) E hE Q.χ Q.η
      Q.char_eq Q.c (fun ε => (Q.c_mem ε).1) (fun ε => (Q.c_mem ε).2.1) Q.c_column hsepc htau
      J hJ g
  have htop' : ∀ g, mobius (fun ε => residueLift D d.lattice (Q.c ε g)) univ ∈
      Algebra.lamPowSet D.Z (latSub D d.lattice) (m - 1) := by
    intro g
    let X : Cube (Position m) → Lat D d.lattice := fun ε => Quotient.out (Q.c ε g)
    have e1 : mobius (fun ε => residueLift D d.lattice (Q.c ε g)) univ =
        ((mobius X univ : Lat D d.lattice) : SpaceP D.p D.n) :=
      (mobius_map (Lat D d.lattice).subtype.toAddMonoidHom X univ).symm
    have e3 : (fun ε => Submodule.mkQ (lamLat D d.lattice (m - 1)) (X ε)) =
        fun ε => Q.c ε g := funext fun ε => Quotient.out_eq _
    have e2 : Submodule.mkQ (lamLat D d.lattice (m - 1)) (mobius X univ) = 0 := by
      have h := mobius_map (Submodule.mkQ (lamLat D d.lattice (m - 1))).toAddMonoidHom X univ
      simp only [LinearMap.toAddMonoidHom_coe] at h
      rw [h, e3]
      exact htop g
    rw [e1, mem_lamPowSet_iff, ← toResidue_eq_zero_iff (mobius X univ).2,
      toResidue_of_mem (mobius X univ).2]
    exact e2
  obtain ⟨C, hC⟩ : ∃ C : Gal(D.L/D.F) → BoolVal D m,
      C = fun g => globalLift (fun ε => Q.c ε g) (K.Y g) (K.Z g) := ⟨_, rfl⟩
  have hmem : ∀ g ε, C g ε ∈ Lat D d.lattice := fun g ε => by
    rw [hC]
    exact globalLift_mem hm (hdiv g) (htop' g) ε
  have hres : ∀ g ε, toResidue D d.lattice (m - 1) (C g ε) = Q.c ε g := fun g ε => by
    rw [hC]
    exact toResidue_globalLift hm (hdiv g) (htop' g) ε
  have hn : ∀ g, Algebra.NormalisedB D.Z (latSub D d.lattice) (C g) := fun g => by
    rw [hC]
    exact normalised_globalLift hm (hdiv g)
  have hClc : IsLocallyConstant C := by
    rw [hC]
    exact (isLocallyConstant_pi (fun ε g => Q.c ε g) fun ε => (Q.c_mem ε).1).comp₂
      (hY.comp₂ hZ Prod.mk) fun a b => globalLift a b.1 b.2
  have hsmall : ∀ g (J : Finset (Position m)), J.card ≤ m - 2 →
      boolResidue D d.lattice (C g) J = toResidue D d.lattice 1 ((Ring.inverse (lam D) ^ J.card)
        (mobius (fun ε => residueLift D d.lattice (Q.c ε g)) J)) := fun g J hJ => by
    rw [hC]
    exact boolResidue_globalLift_small J hJ
  have hconst : ∀ g (J : Finset (Position m)), J.card ≤ m - 2 → J.Nonempty →
      (∀ ε, Q.c ε g = Q.c (fun _ => false) g) → boolResidue D d.lattice (C g) J = 0 := by
    intro g J hJ hne hcg
    obtain ⟨s, hs⟩ := hne
    rw [hsmall g J hJ, mobius_eq_zero_of_indep _ J s hs fun ε b => by rw [hcg, hcg ε], map_zero,
      toResidue_of_mem (zero_mem _)]
    rfl
  let 𝒥 : Set (Finset (Position m)) := {J | ¬(posA m ∈ J ∧ posB m ∈ J) ∧ J.card ≤ m - 2}
  have hread : ∀ J ∈ 𝒥, ∀ g, K.coeff g J = boolResidue D d.lattice (C g) J := by
    refine eq_of_laws (fun δ => IsLocallyConstant δ ∧ (∀ g ∈ E, δ g = 0) ∧
        (∀ q, q ∉ enlargedSet D → q ∉ Q.inactive → (∀ s ν, q ≠ Q.cand s ν) →
          ∀ g ∈ inertiaAt D q, δ g = 0) ∧ ∀ s ν, δ (selTau D (Q.cand s ν)) = 0)
      ?_ Q.η 𝒥 ?_ (fun g J => boolResidue D d.lattice (C g) J) K.coeff ?_ ?_ ?_ ?_
    · rintro δ ⟨h1, h2, h3, h4⟩ hc
      exact cocycle_eq_zero_of_separating hT hS hL Q hE δ h1 h2 h3 h4 hc
    · intro J hJ I hI
      exact ⟨fun h => hJ.1 ⟨hI h.1, hI h.2⟩, (card_le_card hI).trans hJ.2⟩
    · intro g h J hJ
      exact boolResidue_law hpu Q C hmem hn hres g h J (by have := hJ.2; omega)
    · intro g h J hJ
      exact coeff_law hKc g h J hJ.1
    · intro g
      rw [hsmall g ∅ (by simp)]
      simp only [card_empty, pow_zero, one_apply_eq_self, mobius_empty]
      rw [toResidue_residueLift_map (show 1 ≤ m - 1 by omega), Q.c_column]
      have e : K.coeff g ∅ = K.F g ∅ := by
        have := Local.coeff_emb K g ∅
        simpa [Local.emb] using this
      rw [e, hPP.2.2.1 g]
    · intro J hJ hne
      refine ⟨(coeff_locallyConstant hKc hJ.1).comp₂
        (hClc.comp fun X => boolResidue D d.lattice X J) fun a b => a - b, ?_, ?_, ?_⟩
      · intro g hg
        beta_reduce
        have hZA := (hEK g hg).1
        have hZB := (hEK g hg).2
        rw [coeff_eq_zero hJ.1 hne (fun I hI => hPP.2.2.2.1 g hg I hI)
          (ControlData.Y_eq_zero hZA) (ControlData.Z_eq_zero hZB),
          hconst g J hJ.2 hne fun ε => hsepc g hg ε, sub_zero]
      · intro q hq hqZ hqc k hk
        beta_reduce
        have hFk : K.F k = 0 := hPP.2.2.2.2.1 q hq (fun i => ⟨hqc _ _, hqc _ _⟩) k hk
        rw [coeff_eq_zero hJ.1 hne (fun I _ => by rw [hFk]; rfl)
          (ControlData.Y_eq_zero (hIA q hq (fun ν => hqc _ ν) k hk))
          (ControlData.Z_eq_zero (hIB q hq (fun ν => hqc _ ν) k hk)),
          hconst k J hJ.2 hne fun ε => by
            rw [hzero q hq hqZ hqc ε k hk, hzero q hq hqZ hqc _ k hk], sub_zero]
      · intro s ν
        simp only
        rw [coeff_selTau hT hS hKc s ν J hJ.1 hne, hsmall _ J hJ.2,
          mobius_selTau hT hS Q hχI s ν J hne, sub_self]
  let M : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2) := fun g I =>
    boolResidue D d.lattice (C g) (insert (posA m) (insert (posB m) (Local.emb I)))
  have hRead : ∀ g J, boolResidue D d.lattice (C g) J =
      ({ K with mixed := M } : ControlData D d m).coeff g J := by
    intro g J
    by_cases hAB : posA m ∈ J ∧ posB m ∈ J
    · rw [eq_insertAB_emb hAB.1 hAB.2, Local.coeff_insertAB]
    · by_cases hJc : J.card ≤ m - 2
      · rw [← hread J ⟨hAB, hJc⟩ g]
        unfold ControlData.coeff
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hAB
        all_goals rfl
      · by_cases hB : posB m ∈ J
        · have hA : posA m ∉ J := fun hA => hAB ⟨hA, hB⟩
          have hJe : J = univ.erase (posA m) := eq_of_subset_of_card_le
            (fun x hx => mem_erase.mpr ⟨fun h => hA (h ▸ hx), mem_univ x⟩)
            (by rw [card_erase_position hm]; omega)
          rw [hJe]
          conv_rhs => rw [Local.erase_posA, Local.coeff_insertB]
          rw [hC]
          exact boolResidue_globalLift_eraseA hm
        · have hJe : J = univ.erase (posB m) := eq_of_subset_of_card_le
            (fun x hx => mem_erase.mpr ⟨fun h => hB (h ▸ hx), mem_univ x⟩)
            (by rw [card_erase_position hm]; omega)
          rw [hJe]
          conv_rhs => rw [Local.erase_posB, Local.coeff_insertA]
          rw [hC]
          exact boolResidue_globalLift_eraseB hm
  have hZAlc : IsLocallyConstant K.ZA := by
    have hu : IsLocallyConstant K.u := by
      have e : K.u = Q.η (posA m) := funext fun g => (huv g).1
      rw [e]
      exact eta_locallyConstant Q _
    exact (hα.comp₂ (hY.comp₂ (hu.comp₂ hPP.1 Prod.mk) Prod.mk) Prod.mk).comp
      fun t => (t.1, t.2.1 - t.2.2.1.val • t.2.2.2, -t.2.2.1)
  have hZBlc : IsLocallyConstant K.ZB := by
    have hv : IsLocallyConstant K.v' := by
      have e : K.v' = Q.η (posB m) := funext fun g => (huv g).2
      rw [e]
      exact eta_locallyConstant Q _
    exact (hα'.comp₂ (hZ.comp₂ (hv.comp₂ hPP.1 Prod.mk) Prod.mk) Prod.mk).comp
      fun t => (t.1, t.2.1 - t.2.2.1.val • t.2.2.2, -t.2.2.1)
  have hclc : IsLocallyConstant fun g => fun ε => Q.c ε g :=
    isLocallyConstant_pi (fun ε g => Q.c ε g) fun ε => (Q.c_mem ε).1
  have : Finite (Residue D d.lattice (m + 1)) := residue_finite hstab (m + 1)
  have htwlc : IsLocallyConstant fun g => fun ε (x : Residue D d.lattice (m + 1)) =>
      twistedAct D d.lattice (m + 1) (Q.χ ε) g x :=
    isLocallyConstant_pi _ fun ε => isLocallyConstant_pi _ fun x =>
      IsLocallyConstant.iff_isOpen_fiber.mpr fun y =>
        isOpen_setOf_twistedAct_eq hstab (m + 1) (Q.χ ε) x y
  let V := fun g => (C g, K.ZA g, K.ZB g, (fun ε => Q.c ε g),
    fun ε (x : Residue D d.lattice (m + 1)) => twistedAct D d.lattice (m + 1) (Q.χ ε) g x)
  have hV : IsLocallyConstant V :=
    hClc.comp₂ (hZAlc.comp₂ (hZBlc.comp₂ (hclc.comp₂ htwlc Prod.mk) Prod.mk) Prod.mk) Prod.mk
  obtain ⟨Mf, hfin, hgal, hfix⟩ := exists_galois_of_locallyConstant hV
  refine ⟨M, C, ⟨hClc, hn, hres, fun g => ?_, fun g s hA hB => ?_, Mf, hfin, hgal, ?_, ?_, ?_⟩,
    hRead, hPP.2.1, hlaw, huv⟩
  · rw [hC]
    exact mobius_globalLift_univ hm
  · rw [hC]
    exact mobius_globalLift_erase hm s hA hB
  · intro g k hk
    rw [hfix] at hk
    have e := invarianceSubgroup_right hk g
    simp only [V, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4, -⟩ := e
    exact ⟨e1, e2, e3, fun ε => congrFun e4 ε⟩
  · intro ε k hk x hx
    rw [hfix] at hk
    have e := invarianceSubgroup_right hk 1
    simp only [V, Prod.mk.injEq, one_mul] at e
    have e5 := congrFun (congrFun e.2.2.2.2 ε) (toResidue D d.lattice (m + 1) x)
    rw [twistedAct_one', ← Local.toResidue_twist _ _ hx] at e5
    exact (toResidue_eq_iff (lat_twist D d.lattice _ k x hx) hx).mp e5
  · intro q hq hqZ hqc
    rw [hfix]
    intro k hk
    rw [mem_invarianceSubgroup]
    have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
    have hρk : D.ρ k = 1 := rho_inertia hqS hk
    have hχk : ∀ ε, (Q.χ ε).1 k = 1 := fun ε => hχI q hq hqZ ε (fun s => hqc s (ε s)) k hk
    have htwk : ∀ ε j (z : Residue D d.lattice j), twistedAct D d.lattice j (Q.χ ε) k z = z := by
      intro ε j z
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [twistedAct_mk]
      congr 1
      refine Subtype.ext ?_
      change twistP D.p D.ρ D.Z (Q.χ ε).1 k (w : SpaceP D.p D.n) = w
      rw [twistP, hχk ε, hρk, toAdd_one, ZMod.val_zero, pow_zero, one_mul, one_apply_eq_self]
    have hck : ∀ ε, Q.c ε k = 0 := fun ε => hzero q hq hqZ hqc ε k hk
    have hηk : ∀ s, Q.η s k = 0 := by
      intro s
      have h := Q.char_eq (Function.update (fun _ => false) s true) k
      rw [cornerSet_update, sum_singleton, hχk, hχk, toAdd_one, zero_add] at h
      exact h.symm
    have hresk : ∀ z : Residue D d.lattice 1, residueAct D d.lattice 1 k z = z :=
      residueAct_eq_self d.lattice hρk
    have hpak : ∀ f : PrefixRingP D d.lattice (m - 2), Q.prefixAct k f = f := by
      intro f
      funext J
      simp only [CubeData.prefixAct, prefixActionP, CubeData.prefixDifferences]
      rw [sum_eq_single ∅]
      · simp only [prod_empty, sdiff_empty, Local.residue_val_one_nsmul, hresk]
      · intro I _ hI
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hI
        rw [prod_eq_zero hi (hηk _), ZMod.val_zero, zero_smul]
      · intro h
        exact absurd (empty_mem_powerset J) h
    have hκk : cyclotomicModP D k = 1 :=
      Local.cyclotomic_triv d (inertia_le_residualField hS hζ hstab q hq hk)
    have hFk : K.F k = 0 := hPP.2.2.2.2.1 q hq (fun i => ⟨hqc _ _, hqc _ _⟩) k hk
    have hZAk : K.ZA k = 0 := hIA q hq (fun ν => hqc _ ν) k hk
    have hZBk : K.ZB k = 0 := hIB q hq (fun ν => hqc _ ν) k hk
    have hYk : K.Y k = 0 := ControlData.Y_eq_zero hZAk
    have hZk : K.Z k = 0 := ControlData.Z_eq_zero hZBk
    have huk : K.u k = 0 := by
      have h := congrArg (fun t => t.2.2) hZAk
      simpa [ControlData.ZA] using h
    have hvk : K.v' k = 0 := by
      have h := congrArg (fun t => t.2.2) hZBk
      simpa [ControlData.ZB] using h
    have hαk : K.α k = 0 := by
      have h := congrArg Prod.fst hZAk
      simpa [ControlData.ZA] using h
    have hα'k : K.α' k = 0 := by
      have h := congrArg Prod.fst hZBk
      simpa [ControlData.ZB] using h
    have hpf0 : ∀ X : PrefixRingP D d.lattice (m - 2), prefixForm D d.lattice (m - 2) 0 X = 0 :=
      fun X => by rw [Local.prefixForm_eq hOC hstab, map_zero, LinearMap.zero_apply]
    have hpak' : ∀ f, prefixActionP D d.lattice Q.prefixDifferences k f = f := hpak
    have hFl : ∀ y, K.F (k * y) = K.F y := fun y => by rw [hPP.2.1, hFk, hpak', zero_add]
    have hYl : ∀ y, K.Y (k * y) = K.Y y := fun y => by
      rw [(hlaw k y).2.2.1, hYk, huk, hpak, ZMod.val_zero, zero_smul, zero_add, add_zero]
    have hZl : ∀ y, K.Z (k * y) = K.Z y := fun y => by
      rw [(hlaw k y).2.2.2.1, hZk, hvk, hpak, ZMod.val_zero, zero_smul, zero_add, add_zero]
    have hul : ∀ y, K.u (k * y) = K.u y := fun y => by rw [(hlaw k y).1, huk, zero_add]
    have hvl : ∀ y, K.v' (k * y) = K.v' y := fun y => by rw [(hlaw k y).2.1, hvk, zero_add]
    have hαl : ∀ y, K.α (k * y) = K.α y := fun y => by
      rw [(hlaw k y).2.2.2.2.1, hαk, hκk, hFk, hpf0, hpf0, one_mul, zero_add, sub_zero,
        mul_zero, add_zero]
    have hα'l : ∀ y, K.α' (k * y) = K.α' y := fun y => by
      rw [(hlaw k y).2.2.2.2.2, hα'k, hκk, hFk, hpf0, hpf0, one_mul, zero_add, sub_zero,
        mul_zero, add_zero]
    have hcl : ∀ ε y, Q.c ε (k * y) = Q.c ε y := fun ε y => by
      rw [Local.c_cocycle, hck, htwk, zero_add]
    intro x y
    have hFe : K.F (x * k * y) = K.F (x * y) := by rw [mul_assoc, hPP.2.1, hFl, ← hPP.2.1]
    have hYe : K.Y (x * k * y) = K.Y (x * y) := by
      rw [mul_assoc, (hlaw x (k * y)).2.2.1, hYl, hFl, ← (hlaw x y).2.2.1]
    have hZe : K.Z (x * k * y) = K.Z (x * y) := by
      rw [mul_assoc, (hlaw x (k * y)).2.2.2.1, hZl, hFl, ← (hlaw x y).2.2.2.1]
    have hue : K.u (x * k * y) = K.u (x * y) := by
      rw [mul_assoc, (hlaw x (k * y)).1, hul, ← (hlaw x y).1]
    have hve : K.v' (x * k * y) = K.v' (x * y) := by
      rw [mul_assoc, (hlaw x (k * y)).2.1, hvl, ← (hlaw x y).2.1]
    have hαe : K.α (x * k * y) = K.α (x * y) := by
      rw [mul_assoc, (hlaw x (k * y)).2.2.2.2.1, hαl, hYl, hul, hFl, ← (hlaw x y).2.2.2.2.1]
    have hα'e : K.α' (x * k * y) = K.α' (x * y) := by
      rw [mul_assoc, (hlaw x (k * y)).2.2.2.2.2, hα'l, hZl, hvl, hFl, ← (hlaw x y).2.2.2.2.2]
    have hce : ∀ ε, Q.c ε (x * k * y) = Q.c ε (x * y) := fun ε => by
      rw [mul_assoc, Local.c_cocycle, hcl, ← Local.c_cocycle]
    have htwe : ∀ ε (z : Residue D d.lattice (m + 1)),
        twistedAct D d.lattice (m + 1) (Q.χ ε) (x * k * y) z =
          twistedAct D d.lattice (m + 1) (Q.χ ε) (x * y) z := fun ε z => by
      rw [twistedAct_mul, twistedAct_mul, htwk, ← twistedAct_mul]
    have hCe : C (x * k * y) = C (x * y) := by
      rw [hC]
      simp only
      rw [show (fun ε => Q.c ε (x * k * y)) = fun ε => Q.c ε (x * y) from funext hce, hYe, hZe]
    have hZAe : K.ZA (x * k * y) = K.ZA (x * y) := by
      simp only [ControlData.ZA, hαe, hYe, hue, hFe]
    have hZBe : K.ZB (x * k * y) = K.ZB (x * y) := by
      simp only [ControlData.ZB, hα'e, hZe, hve, hFe]
    simp only [V]
    rw [hCe, hZAe, hZBe, show (fun ε => Q.c ε (x * k * y)) = fun ε => Q.c ε (x * y) from
      funext hce, show (fun ε (z : Residue D d.lattice (m + 1)) =>
        twistedAct D d.lattice (m + 1) (Q.χ ε) (x * k * y) z) = fun ε z =>
        twistedAct D d.lattice (m + 1) (Q.χ ε) (x * y) z from funext fun ε => funext (htwe ε)]

end B0199.Moment.Cube
