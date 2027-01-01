module

public import B0199.Moment.Local.CandidateInterpolant

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem reduce_two (hAC : Main.LevelColumnsP) {χ : PChar D.p D.F D.L}
    {v : B0198.Arithmetic.Place D.F}
    (hm : 3 ≤ m) {X : decomposition D.L v → SpaceP D.p D.n} (hX : ∀ g, X g ∈ Lat D d.lattice)
    (hA : (fun g => Cube.toResidue D d.lattice (m + 1) (X g)) ∈
      localAllowed D d.lattice (m + 1) χ v) :
    (fun g => Cube.toResidue D d.lattice (m - 1) (X g)) ∈ localAllowed D d.lattice (m - 1) χ v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 := ((hAC D d (k + 2) (by omega) χ).2.1 v).1 _ hA
  have h2 := ((hAC D d (k + 1) (by omega) χ).2.1 v).1 _ h1
  show (fun g => Cube.toResidue D d.lattice (k + 1) (X g)) ∈ localAllowed D d.lattice (k + 1) χ v
  convert h2 using 1
  funext g
  rw [toResidue_of_mem (hX g), toResidue_of_mem (hX g)]
  rfl

theorem cand_interpolant (hAC : Main.LevelColumnsP) (hBC : Algebra.BooleanCoefficients)
    (hGL : Cube.IsGlobalLift Q K C) (s : Cube.Position m) (ν : Bool) :
    ∃ Cl : decomposition D.L (.inl (Q.cand s ν)) → Cube.BoolVal D m,
      Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand s ν)) Cl ∧
      (∀ g ε ε', ε s = ν → ε' s = ν → Cl g ε = Cl g ε') ∧
      (∀ (a : ℕ) ε, ε s ≠ ν →
        Cl (⟨selTau D (Q.cand s ν), cand_tau_mem Q s ν⟩ ^ a) ε = 0) ∧
      (∀ g n, n.1 ∈ tameKernel D.p D.F D.L (Q.cand s ν) →
        CubeCong d (m + 1) (Cl (g * n)) (Cl g)) ∧
      Algebra.mobius (Cl ⟨selPhi D (Q.cand s ν), (selPhi_spec D (Q.cand s ν)).2⟩) univ = 0 := by
  have hm := Q.three_le
  have hT := lattice_stable d
  set q := Q.cand s ν with hqdef
  have hqp := Q.cand_coprime s ν
  have hqS := Q.cand_not_bad s ν
  set τD : decomposition D.L (.inl q) := ⟨selTau D q, cand_tau_mem Q s ν⟩ with hτDdef
  obtain ⟨hφF, hφD⟩ := selPhi_spec D q
  set φ := selPhi D q with hφdef
  set φD : decomposition D.L (.inl q) := ⟨φ, hφD⟩ with hφDdef
  obtain ⟨w, hwL, hw, hwc⟩ := sel_data Q s ν hAC
  set χs := Q.χ (εstar s ν) with hχsdef
  set u : decomposition D.L (.inl q) → SpaceP D.p D.n :=
    fun g => twistP D.p D.ρ D.Z χs.1 g.1 w - w with hudef
  have hu_cont : Continuous u :=
    ((B0199.Moment.continuous_twist_apply D χs w).comp continuous_subtype_val).sub continuous_const
  set Ur : decomposition D.L (.inl q) → Residue D d.lattice (m + 1) :=
    fun g => Submodule.Quotient.mk ⟨u g, hw g⟩ with hUrdef
  have hUr : IsLocallyConstant Ur := reduction_locallyConstant d (m + 1) u hu_cont hw
  set U : decomposition D.L (.inl q) → SpaceP D.p D.n :=
    fun g => Cube.residueLift D d.lattice (Ur g) with hUdef
  have hU_mem : ∀ g, U g ∈ Lat D d.lattice := fun g => residueLift_mem _
  have hU_cong : ∀ g, U g - u g ∈ latPow D d.lattice (m + 1) := fun g =>
    residueLift_sub_mem ⟨u g, hw g⟩
  obtain ⟨e, he_lc, he_lt, he_one, he0, he_inv, he_add, he_tw⟩ := opp_exponent Q s ν
  set a : Algebra.Cube (Cube.Position m) → ℕ :=
    fun ε => (Multiplicative.toAdd ((Q.χ ε).1 φ)).val with hadef
  have hZa : ∀ ε, ∀ y ∈ Lat D d.lattice, (D.Z ^ a ε) y ∈ Lat D d.lattice :=
    fun ε y hy => lat_Z_pow D d.lattice _ y hy
  set Φ0 : Algebra.Cube (Cube.Position m) → SpaceP D.p D.n :=
    fun ε => Cube.residueLift D d.lattice (Q.c ε φ) with hΦ0def
  set Cl0 : decomposition D.L (.inl q) → Cube.BoolVal D m :=
    fun g ε => if ε s = ν then U g else geoSum (D.Z ^ a ε) (Φ0 ε) (e g.1) with hCl0def
  have hres_sel : ∀ g : decomposition D.L (.inl q), ∀ ε, ε s = ν →
      Cube.toResidue D d.lattice (m - 1) (U g) = Q.c ε g.1 := by
    intro g ε hε
    rw [hwc ε hε g, ← toResidue_of_mem (hw g)]
    exact toResidue_cong (hU_mem g) (hw g) (latPow_mono D d.lattice (by omega) (hU_cong g))
  have hCl0φ : ∀ ε, Cube.toResidue D d.lattice (m - 1) (Cl0 φD ε) =
      Cube.toResidue D d.lattice (m - 1) (C φ ε) := by
    intro ε
    rw [hGL.2.2.1]
    simp only [hCl0def]
    split_ifs with hε
    · exact hres_sel φD ε hε
    · rw [he_one, geoSum_one]
      exact toResidue_residueLift _
  have hCl0mem : ∀ g ε, Cl0 g ε ∈ Lat D d.lattice := by
    intro g ε
    simp only [hCl0def]
    split_ifs
    · exact hU_mem g
    · exact geoSum_mem (hZa ε) (residueLift_mem _) _
  have htop0 : Algebra.mobius (Cl0 φD) univ ∈ latPow D d.lattice (m - 1) := by
    have h1 : Algebra.mobius (Cl0 φD) univ =
        Algebra.mobius (fun ε => Cl0 φD ε - C φ ε) univ + Algebra.mobius (C φ) univ := by
      rw [Cube.mobius_sub]
      abel
    rw [h1, hGL.2.2.2.1 φ, add_zero]
    exact lamPowSet_iff.mp (Cube.mobius_mem _ univ _ fun ε => lamPowSet_iff.mpr
      (residue_congr (hCl0mem φD ε) (global_mem hGL φ ε) (hCl0φ ε)))
  obtain ⟨y0, hy0, ey0⟩ := htop0
  set ε1 := εstar s (!ν) with hε1def
  have hε1 : ε1 s ≠ ν := by rw [hε1def, εstar_self]; cases ν <;> simp
  set sgn : ℤ := (-1) ^ (Fintype.card (Cube.Position m) - (Algebra.cornerSet ε1).card) with hsgn
  set Φ : Algebra.Cube (Cube.Position m) → SpaceP D.p D.n :=
    fun ε => if ε = ε1 then Φ0 ε - sgn • (lam D ^ (m - 1)) y0 else Φ0 ε with hΦdef
  have hΦ_mem : ∀ ε, Φ ε ∈ Lat D d.lattice := by
    intro ε
    simp only [hΦdef]
    split_ifs
    · exact sub_mem (residueLift_mem _) (Submodule.smul_of_tower_mem _ _
        (lat_lam_pow D d.lattice _ y0 hy0))
    · exact residueLift_mem _
  have hΦ_res : ∀ ε, Cube.toResidue D d.lattice (m - 1) (Φ ε) = Q.c ε φ := by
    intro ε
    simp only [hΦdef]
    split_ifs
    · rw [← toResidue_residueLift (Q.c ε φ)]
      refine toResidue_cong (hΦ_mem ε |> fun h => by simpa [hΦdef, *] using h)
        (residueLift_mem _) ?_
      rw [sub_sub_cancel_left]
      exact neg_mem (Submodule.smul_of_tower_mem _ _ ⟨y0, hy0, rfl⟩)
    · exact toResidue_residueLift _
  set Cl : decomposition D.L (.inl q) → Cube.BoolVal D m :=
    fun g ε => if ε s = ν then U g else geoSum (D.Z ^ a ε) (Φ ε) (e g.1) with hCldef
  have hCl_sel : ∀ g ε, ε s = ν → Cl g ε = U g := fun g ε hε => by
    simp only [hCldef, hε, ↓reduceIte]
  have hCl_opp : ∀ g ε, ε s ≠ ν → Cl g ε = geoSum (D.Z ^ a ε) (Φ ε) (e g.1) := fun g ε hε => by
    simp only [hCldef, hε, ↓reduceIte]
  have hCl_mem : ∀ g ε, Cl g ε ∈ Lat D d.lattice := by
    intro g ε
    by_cases hε : ε s = ν
    · rw [hCl_sel g ε hε]
      exact hU_mem g
    · rw [hCl_opp g ε hε]
      exact geoSum_mem (hZa ε) (hΦ_mem ε) _
  have hClφ_eq : Cl φD = fun ε => Cl0 φD ε -
      (Pi.single ε1 (sgn • (lam D ^ (m - 1)) y0) : Cube.BoolVal D m) ε := by
    funext ε
    by_cases hε : ε s = ν
    · have hne : ε ≠ ε1 := fun h => hε1 (h ▸ hε)
      rw [hCl_sel φD ε hε, Pi.single_eq_of_ne hne, sub_zero]
      simp only [hCl0def, hε, ↓reduceIte]
    · rw [hCl_opp φD ε hε]
      simp only [hCl0def, hε, ↓reduceIte]
      rw [he_one, geoSum_one, geoSum_one]
      by_cases h1 : ε = ε1
      · subst h1
        simp only [hΦdef, ↓reduceIte, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h1, sub_zero]
        simp only [hΦdef, h1, ↓reduceIte]
  have htopφ : Algebra.mobius (Cl φD) univ = 0 := by
    rw [hClφ_eq, Cube.mobius_sub, mobius_single, ← hsgn, smul_smul]
    have hs2 : sgn * sgn = 1 := by
      rw [hsgn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hs2, one_smul]
    have ey0' : (lam D ^ (m - 1)) y0 = Algebra.mobius (Cl0 φD) univ := ey0
    rw [ey0', sub_self]
  have hcoc_corner : ∀ g h ε, Cl (g * h) ε - Cl g ε -
      twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (Cl h ε) ∈ latPow D d.lattice (m + 1) := by
    intro g h ε
    by_cases hε : ε s = ν
    · rw [hCl_sel _ ε hε, hCl_sel _ ε hε, hCl_sel _ ε hε, twist_sel_eq Q s ν hε g.2]
      have hu0 : u (g * h) - u g - twistP D.p D.ρ D.Z χs.1 g.1 (u h) = 0 := by
        simp only [hudef, Subgroup.coe_mul]
        rw [B0199.Moment.twist_mul D, map_sub]
        abel
      have e1 : U (g * h) - U g - twistP D.p D.ρ D.Z χs.1 g.1 (U h) =
          (U (g * h) - u (g * h)) - (U g - u g) -
            twistP D.p D.ρ D.Z χs.1 g.1 (U h - u h) +
            (u (g * h) - u g - twistP D.p D.ρ D.Z χs.1 g.1 (u h)) := by
        rw [map_sub]
        abel
      rw [e1, hu0, add_zero]
      exact sub_mem (sub_mem (hU_cong _) (hU_cong _))
        (twist_latPow d.lattice (m + 1) χs g.1 (hU_cong h))
    · rw [hCl_opp _ ε hε, hCl_opp _ ε hε, hCl_opp _ ε hε]
      have hadd := he_add g.1 g.2 h.1 h.2
      set x := e g.1
      set y := e h.1
      have hsh := geoSum_shift (d := d) (m := m) (a ε) (hΦ_mem ε) ((x + y) % D.p ^ (m + 1))
        ((x + y) / D.p ^ (m + 1))
      rw [Nat.mod_add_div] at hsh
      have e1 : geoSum (D.Z ^ a ε) (Φ ε) (e (g * h).1) - geoSum (D.Z ^ a ε) (Φ ε) x -
          twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (geoSum (D.Z ^ a ε) (Φ ε) y) =
          -(geoSum (D.Z ^ a ε) (Φ ε) (x + y) - geoSum (D.Z ^ a ε) (Φ ε) ((x + y) %
            D.p ^ (m + 1))) + (geoSum (D.Z ^ a ε) (Φ ε) (x + y) - geoSum (D.Z ^ a ε) (Φ ε) x -
            ((D.Z ^ a ε) ^ x) (geoSum (D.Z ^ a ε) (Φ ε) y)) -
          (twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (geoSum (D.Z ^ a ε) (Φ ε) y) -
            ((D.Z ^ a ε) ^ x) (geoSum (D.Z ^ a ε) (Φ ε) y)) := by
        rw [Subgroup.coe_mul, hadd]
        abel
      have e2 : geoSum (D.Z ^ a ε) (Φ ε) (x + y) - geoSum (D.Z ^ a ε) (Φ ε) x -
          ((D.Z ^ a ε) ^ x) (geoSum (D.Z ^ a ε) (Φ ε) y) = 0 := by
        rw [geoSum_add]
        abel
      rw [e1, e2, add_zero]
      exact sub_mem (neg_mem hsh) (latPow_mono D d.lattice (by omega)
        (he_tw ε hε g.1 g.2 _ (geoSum_mem (hZa ε) (hΦ_mem ε) y)))
  have hτI : selTau D q ∈ Cube.inertiaAt D q := (selTau_spec D q hqp).1
  have hcoc : ∀ g h, CubeCong d (m + 1) (Cl (g * h))
      (fun ε => Cl g ε + Q.cubeAction g.1 (Cl h) ε) := by
    intro g h ε
    have e1 : Cl (g * h) ε - (Cl g ε + Q.cubeAction g.1 (Cl h) ε) =
        Cl (g * h) ε - Cl g ε - twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (Cl h ε) := by
      unfold Cube.CubeData.cubeAction
      abel
    rw [e1]
    exact hcoc_corner g h ε
  have hlc : IsLocallyConstant Cl :=
    IsLocallyConstant.comp₂ hUr (he_lc.comp_continuous continuous_subtype_val)
      (fun r n => fun ε => if ε s = ν then Cube.residueLift D d.lattice r
        else geoSum (D.Z ^ a ε) (Φ ε) n)
  have hallow_opp : ∀ ε, ε s ≠ ν → (fun g : decomposition D.L (.inl q) =>
      Cube.toResidue D d.lattice (m + 1) (Cl g ε)) ∈
      localAllowed D d.lattice (m + 1) (Q.χ ε) (.inl q) := by
    intro ε hε
    have hnr : ¬ ramifiedAt D.p D.L (Q.χ ε) q := fun ⟨k, hk, hne⟩ =>
      hne (opp_unramified Q s ν hε k hk)
    refine ((hAC D d (m + 1) (by omega) (Q.χ ε)).1 q hqS hnr _).mpr ⟨?_, ?_, ?_⟩
    · exact hlc.comp (fun X => Cube.toResidue D d.lattice (m + 1) (X ε))
    · intro g h
      rw [← toResidue_twist _ _ (hCl_mem _ ε), ← toResidue_add' (hCl_mem _ ε)
        (lat_twist D d.lattice _ g.1 _ (hCl_mem _ ε))]
      refine toResidue_cong (hCl_mem _ ε) (add_mem (hCl_mem _ ε)
        (lat_twist D d.lattice _ g.1 _ (hCl_mem _ ε))) ?_
      rw [sub_add_eq_sub_sub]
      exact hcoc_corner g h ε
    · intro g hg
      rw [hCl_opp g ε hε, he0 g.1 hg, geoSum_zero, toResidue_of_mem (zero_mem _)]
      rfl
  have hallow_sel : ∀ ε, ε s = ν → (fun g : decomposition D.L (.inl q) =>
      Cube.toResidue D d.lattice (m + 1) (Cl g ε)) ∈
      localAllowed D d.lattice (m + 1) (Q.χ ε) (.inl q) := by
    intro ε hε
    have hw' : ∀ g : decomposition D.L (.inl q),
        twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 w - w ∈ Lat D d.lattice := fun g => by
      rw [twist_sel_eq Q s ν hε g.2]
      exact hw g
    refine ((hAC D d (m + 1) (by omega) (Q.χ ε)).2.2.2.2 q hqS (sel_ramified Q s ν hε) _).mpr
      ⟨w, hwL, hw', fun g => ?_⟩
    rw [hCl_sel g ε hε, toResidue_cong (hU_mem g) (hw g) (hU_cong g), toResidue_of_mem (hw g)]
    congr 1
    apply Subtype.ext
    change twistP D.p D.ρ D.Z χs.1 g.1 w - w = twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 w - w
    rw [twist_sel_eq Q s ν hε g.2]
  have hres : ∀ g ε, Cube.toResidue D d.lattice (m - 1) (Cl g ε) = Q.c ε g.1 := by
    intro g ε
    by_cases hε : ε s = ν
    · rw [hCl_sel g ε hε]
      exact hres_sel g ε hε
    · have hnr : ¬ ramifiedAt D.p D.L (Q.χ ε) q := fun ⟨k, hk, hne⟩ =>
        hne (opp_unramified Q s ν hε k hk)
      have hφL : φ ∈ frobLifts D q := ⟨0, by rw [pow_zero, mul_one]⟩
      have hy : (fun g : decomposition D.L (.inl q) => Q.c ε g.1) ∈
          localAllowed D d.lattice (m - 1) (Q.χ ε) (.inl q) := (Q.c_mem ε).2.2 (.inl q)
      have heq := (hAC D d (m - 1) (by omega) (Q.χ ε)).2.2.2.1 q hqS hnr _
        (reduce_two hAC hm (fun g => hCl_mem g ε) (hallow_opp ε hε)) _ hy φ hφL hφD (by
          change Cube.toResidue D d.lattice (m - 1) (Cl φD ε) = Q.c ε φ
          rw [hCl_opp φD ε hε, he_one, geoSum_one]
          exact hΦ_res ε)
      exact congrFun heq g
  have hnormφ : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl φD) :=
    normalised_of_low hm (hCl_mem φD) (global_mem hGL φ)
      (fun ε => (hres φD ε).trans (hGL.2.2.1 φ ε).symm) (hGL.2.1 φ)
      (by rw [htopφ]; exact zero_mem _)
  obtain ⟨t, hts⟩ : ∃ t : Cube.Position m, t ≠ s := by
    by_cases h : s = Cube.posA m
    · exact ⟨Cube.posB m, fun h' => by rw [h] at h'; simp [Cube.posA, Cube.posB] at h'⟩
    · exact ⟨Cube.posA m, fun h' => h h'.symm⟩
  have heτ : e τD.1 = 0 := he0 _ hτI
  have hτtop : Algebra.mobius (Cl τD) univ = 0 := by
    refine Cube.mobius_eq_zero_of_indep (Cl τD) univ t (mem_univ t) fun ε b => ?_
    have hs : Function.update ε t b s = ε s := Function.update_of_ne (Ne.symm hts) b ε
    by_cases hε : ε s = ν
    · rw [hCl_sel _ _ (hs.trans hε), hCl_sel _ _ hε]
    · have hε' : Function.update ε t b s ≠ ν := by rw [hs]; exact hε
      rw [hCl_opp _ _ hε', hCl_opp _ _ hε, heτ, geoSum_zero, geoSum_zero]
  have hnormτ : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl τD) :=
    normalised_of_low hm (hCl_mem τD) (global_mem hGL _)
      (fun ε => (hres τD ε).trans (hGL.2.2.1 _ ε).symm) (hGL.2.1 _)
      (by rw [hτtop]; exact zero_mem _)
  have htame : ∀ g n, n.1 ∈ tameKernel D.p D.F D.L q → CubeCong d (m + 1) (Cl (g * n)) (Cl g) := by
    intro g n hn ε
    have hnI : n.1 ∈ Cube.inertiaAt D q := ((mem_tameKernel D.p D.F D.L q n.1).mp hn).1
    by_cases hε : ε s = ν
    · rw [hCl_sel _ ε hε, hCl_sel _ ε hε]
      have hn1 : twistP D.p D.ρ D.Z χs.1 n.1 w - w ∈ latPow D d.lattice (m + 2) := by
        have hc : Multiplicative.toAdd (χs.1 n.1) = 0 := by
          rw [chi_tameKernel χs hqp hn, toAdd_one]
        simp only [twistP, hc, ZMod.val_zero, pow_zero, one_mul]
        exact kprime_rho_frac (cand_decomposition Q s ν n.2) hwL
      have hu : u (g * n) - u g =
          twistP D.p D.ρ D.Z χs.1 g.1 (twistP D.p D.ρ D.Z χs.1 n.1 w - w) := by
        simp only [hudef, Subgroup.coe_mul]
        rw [B0199.Moment.twist_mul D, map_sub]
        abel
      have e1 : U (g * n) - U g = (U (g * n) - u (g * n)) - (U g - u g) + (u (g * n) - u g) := by
        abel
      rw [e1, hu]
      exact add_mem (sub_mem (hU_cong _) (hU_cong _))
        (twist_latPow d.lattice (m + 1) χs g.1 (latPow_mono D d.lattice (by omega) hn1))
    · rw [hCl_opp _ ε hε, hCl_opp _ ε hε, Subgroup.coe_mul, he_inv g.1 n.1 hnI, sub_self]
      exact zero_mem _
  refine ⟨Cl, ⟨hlc, fun g => normalised_everywhere hBC Q hqp hlc hCl_mem hcoc htame hnormτ hnormφ g,
    fun g h ε => inLamPow_iff.mpr (hcoc_corner g h ε), fun ε => ?_, hres⟩,
    fun g ε ε' hε hε' => by rw [hCl_sel g ε hε, hCl_sel g ε' hε'], fun k ε hε => ?_, htame,
    htopφ⟩
  · by_cases hε : ε s = ν
    · exact hallow_sel ε hε
    · exact hallow_opp ε hε
  · have hk : e (τD ^ k).1 = 0 := he0 _ (by rw [Subgroup.coe_pow]; exact Subgroup.pow_mem _ hτI k)
    rw [hCl_opp _ ε hε, hk, geoSum_zero]

end B0199.Moment.Local
