module

public import B0199.Moment.Cube.MissingCornerSums
public import B0199.Moment.Cube.PrefixExistence

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

theorem toResidue_mobius {T : Set (SpaceP D.p D.n)} {S : Type} [Fintype S] [DecidableEq S]
    (k : ℕ) (X : Cube S → SpaceP D.p D.n) (hX : ∀ ε, X ε ∈ Lat D T) (J : Finset S) :
    toResidue D T k (mobius X J) = mobius (fun ε => toResidue D T k (X ε)) J := by
  let X' : Cube S → Lat D T := fun ε => ⟨X ε, hX ε⟩
  have e : mobius X J = ((mobius X' J : Lat D T) : SpaceP D.p D.n) :=
    (mobius_map (Lat D T).subtype.toAddMonoidHom X' J).symm
  rw [e, toResidue_of_mem (mobius X' J).2]
  simp only [Subtype.coe_eta]
  have h := mobius_map (Submodule.mkQ (lamLat D T k)).toAddMonoidHom X' J
  simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply] at h
  rw [h]
  exact congrArg (fun f => mobius f J) (funext fun ε => (toResidue_of_mem (hX ε)).symm)

theorem toResidue_twistP {T : Set (SpaceP D.p D.n)} {k : ℕ} (χ : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    toResidue D T k (twistP D.p D.ρ D.Z χ.1 g y) = twistedAct D T k χ g (toResidue D T k y) := by
  rw [toResidue_of_mem (lat_twist D T χ.1 g y hy), toResidue_of_mem hy]
  rfl

theorem cubeOperator_update_false {S : Type} [Fintype S] [DecidableEq S]
    (A : Module.End ℚ_[D.p] (SpaceP D.p D.n)) (w : S → Polynomial ℤ) (s' : S) (ε : Cube S) :
    Algebra.cubeOperator D.Z A (fun s => if s = s' then 0 else w s) ε =
      Algebra.cubeOperator D.Z A w (Function.update ε s' false) := by
  have hc : cornerSet (Function.update ε s' false) = (cornerSet ε).erase s' := by
    ext i
    by_cases hi : i = s'
    · subst hi
      simp [cornerSet]
    · simp [cornerSet, hi]
  have hp : ∏ s ∈ cornerSet ε, (1 + (Polynomial.X - 1) * (if s = s' then 0 else w s)) =
      ∏ s ∈ cornerSet (Function.update ε s' false), (1 + (Polynomial.X - 1) * w s) := by
    rw [hc, ← Finset.prod_erase (cornerSet ε)
      (f := fun s => 1 + (Polynomial.X - 1) * (if s = s' then 0 else w s)) (a := s') (by simp)]
    refine Finset.prod_congr rfl fun s hs => ?_
    simp [Finset.ne_of_mem_erase hs]
  rw [Algebra.cubeOperator, Algebra.cubeOperator, hp]

theorem cubeOperator_eq_twist_of {S : Type} [Fintype S] [DecidableEq S]
    (χ : Cube S → PChar D.p D.F D.L) (η : S → Gal(D.L/D.F) → ZMod D.p)
    (hχ : ∀ ε g, Multiplicative.toAdd ((χ ε).1 g) =
      Multiplicative.toAdd ((χ fun _ => false).1 g) + ∑ i ∈ cornerSet ε, η i g)
    (g : Gal(D.L/D.F)) (ε : Cube S) :
    Algebra.cubeOperator D.Z (twistP D.p D.ρ D.Z (χ fun _ => false).1 g)
      (fun i => stepPoly (η i g).val) ε = twistP D.p D.ρ D.Z (χ ε).1 g := by
  have hc : Commute D.Z (D.ρ g) := D.commute g
  have e1 : Polynomial.aeval D.Z (∏ i ∈ cornerSet ε, (1 + (Polynomial.X - 1) *
      stepPoly (η i g).val)) = D.Z ^ (∑ i ∈ cornerSet ε, (η i g).val) := by
    simp only [one_add_stepPoly, Finset.prod_pow_eq_pow_sum, map_pow, Polynomial.aeval_X]
  have e2 : Multiplicative.toAdd ((χ ε).1 g) =
      (((Multiplicative.toAdd ((χ fun _ => false).1 g)).val +
        ∑ i ∈ cornerSet ε, (η i g).val : ℕ) : ZMod D.p) := by
    rw [hχ]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [Algebra.cubeOperator, e1, twistP, twistP, e2, ZMod.val_natCast, Z_pow_mod, pow_add,
    mul_assoc, mul_assoc, ((hc.pow_left _).symm).eq]

theorem missingCorner_cocycle (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hbox : Algebra.BoxDivisibilityCore)
    (hdef : Algebra.DefectDivisibility) (d : LowDatum D) {S : Type} [Fintype S]
    [DecidableEq S] {N : ℕ} (hN : 1 ≤ N) (hNS : N + 1 = Fintype.card S)
    (Z : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F)) (hE : IsSeparatingSet d Z E)
    (χ : Cube S → PChar D.p D.F D.L) (η : S → Gal(D.L/D.F) → ZMod D.p)
    (hχ : ∀ ε g, Multiplicative.toAdd ((χ ε).1 g) =
      Multiplicative.toAdd ((χ fun _ => false).1 g) + ∑ i ∈ cornerSet ε, η i g)
    (c : Cube S → Gal(D.L/D.F) → Residue D d.lattice N)
    (hlc : ∀ ε, IsLocallyConstant (c ε))
    (hcoc : ∀ ε, ε ≠ (fun _ => true) → ∀ g h,
      c ε (g * h) = c ε g + twistedAct D d.lattice N (χ ε) g (c ε h))
    (hlow : ∀ ε, ε ≠ (fun _ => true) → ∀ g,
      residueMap D d.lattice hN (c ε g) = residueMap D d.lattice hN (c (fun _ => false) g))
    (hsep : ∀ g ∈ E, ∀ ε, ε ≠ (fun _ => true) → c ε g = c (fun _ => false) g)
    (hone : ∀ q, q ∉ enlargedSet D → q ∉ Z → ∃ (s₀ : S) (a b : Residue D d.lattice N),
      ∀ ε, ε ≠ (fun _ => true) → c ε (selTau D q) = if ε s₀ = true then a else b) :
    (∀ s g, mobius (fun ε => c ε g) (univ.erase s) = 0) ∧
    ∀ g h, c (fun _ => true) (g * h) - mobius (fun ε => c ε (g * h)) univ =
      (c (fun _ => true) g - mobius (fun ε => c ε g) univ) +
        twistedAct D d.lattice N (χ fun _ => true) g
          (c (fun _ => true) h - mobius (fun ε => c ε h) univ) := by
  classical
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hZst := latSub_isZStableLattice D d.lattice hstab
  set T' := latSub D d.lattice
  have hSne : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let C : Cube S → Gal(D.L/D.F) → SpaceP D.p D.n := fun ε g =>
    residueLift D d.lattice (c ε g)
  have hC : ∀ ε g, C ε g ∈ Lat D d.lattice := fun ε g => residueLift_mem _
  let A : Gal(D.L/D.F) → Module.End ℚ_[D.p] (SpaceP D.p D.n) := fun g =>
    twistP D.p D.ρ D.Z (χ fun _ => false).1 g
  let w : Gal(D.L/D.F) → S → Polynomial ℤ := fun g i => stepPoly (η i g).val
  have hA : ∀ g, ∀ x ∈ T', A g x ∈ T' := fun g x hx =>
    lat_twist D d.lattice (χ fun _ => false).1 g x hx
  have hAZ : ∀ g, Commute (A g) D.Z := fun g =>
    (((Commute.refl D.Z).pow_left _).mul_left (D.commute g).symm)
  have hAρ : ∀ g, ∀ y ∈ Lat D d.lattice, InLamPow D d.lattice 1 (A g y - D.ρ g y) := by
    intro g y hy
    have e : A g y - D.ρ g y =
        (D.Z ^ (Multiplicative.toAdd ((χ fun _ => false).1 g)).val - 1) (D.ρ g y) := by
      simp only [A, twistP, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
    rw [e]
    exact Z_pow_sub_one_mem _ (lat_rho D d.lattice g y hy)
  have hcube : ∀ g ε, Algebra.cubeOperator D.Z (A g) (w g) ε = twistP D.p D.ρ D.Z (χ ε).1 g :=
    fun g ε => cubeOperator_eq_twist_of χ η hχ g ε
  have hCcoc : ∀ ε, ε ≠ (fun _ => true) → ∀ g h, C ε (g * h) - C ε g -
      Algebra.cubeOperator D.Z (A g) (w g) ε (C ε h) ∈ Algebra.lamPowSet D.Z T' N := by
    intro ε hε g h
    rw [hcube, mem_lamPowSet_iff]
    have hth : twistP D.p D.ρ D.Z (χ ε).1 g (C ε h) ∈ Lat D d.lattice :=
      lat_twist D d.lattice _ g _ (hC ε h)
    rw [← toResidue_eq_zero_iff (sub_mem (sub_mem (hC ε (g * h)) (hC ε g)) hth),
      toResidue_sub (sub_mem (hC ε (g * h)) (hC ε g)) hth, toResidue_sub (hC ε _) (hC ε _),
      toResidue_twistP _ _ (hC ε h)]
    simp only [C, toResidue_residueLift]
    rw [hcoc ε hε]
    abel
  have hlowC : ∀ ε, ε ≠ (fun _ => true) → ∀ g,
      InLamPow D d.lattice 1 (C ε g - C (fun _ => false) g) := by
    intro ε hε g
    rw [← toResidue_eq_iff (hC ε g) (hC _ g)]
    simp only [C, toResidue_residueLift_map hN, hlow ε hε]
  have hconst : ∀ (X : Cube S → SpaceP D.p D.n) (J : Finset S), J.Nonempty →
      (∀ ε, X ε = X fun _ => false) → mobius X J = 0 := by
    intro X J hJ hX
    obtain ⟨s, hs⟩ := hJ
    exact mobius_eq_zero_of_indep X J s hs fun ε b => by rw [hX, hX ε]
  have hface : ∀ J : Finset S, J ≠ univ → ∀ g,
      mobius (fun ε => C ε g) J ∈ Algebra.lamPowSet D.Z T' J.card := by
    intro J hJ
    obtain ⟨s', hs'⟩ : ∃ s', s' ∉ J := by
      by_contra h
      exact hJ (Finset.eq_univ_of_forall fun s => by_contra fun hs => h ⟨s, hs⟩)
    let up : Cube S → Cube S := fun ε => Function.update ε s' false
    have hup : ∀ ε, up ε ≠ fun _ => true := fun ε e => by
      simpa [up] using congrFun e s'
    have hup0 : up (fun _ => false) = fun _ => false := by
      simp only [up, Function.update_eq_self_iff]
    let C'' : Cube S → Gal(D.L/D.F) → SpaceP D.p D.n := fun ε g => C (up ε) g
    let w'' : Gal(D.L/D.F) → S → Polynomial ℤ := fun g s => if s = s' then 0 else w g s
    have hJcard : J.card ≤ N := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJ)
      rw [Finset.card_univ] at this
      omega
    have hcoc'' : ∀ ε g h, C'' ε (g * h) - C'' ε g -
        Algebra.cubeOperator D.Z (A g) (w'' g) ε (C'' ε h) ∈ Algebra.lamPowSet D.Z T' N := by
      intro ε g h
      rw [show Algebra.cubeOperator D.Z (A g) (w'' g) ε =
        Algebra.cubeOperator D.Z (A g) (w g) (up ε) from cubeOperator_update_false _ _ s' ε]
      exact hCcoc (up ε) (hup ε) g h
    have hcong : ∀ J' : Finset S, J'.Nonempty → ∀ g,
        mobius (fun ε => C'' ε g) J' ∈ Algebra.lamPowSet D.Z T' 1 := by
      intro J' hJ' g
      have e : mobius (fun ε => C'' ε g) J' =
          mobius (fun ε => C'' ε g - C (fun _ => false) g) J' := by
        rw [mobius_sub, hconst (fun _ => C (fun _ => false) g) J' hJ' fun _ => rfl, sub_zero]
      rw [e]
      exact mobius_mem _ J' _ fun ε => (mem_lamPowSet_iff 1 _).mpr (hlowC (up ε) (hup ε) g)
    have hstep : ∀ (J' : Finset S) (j : ℕ), 1 ≤ j → j < J'.card → j < N →
        (∀ g, mobius (fun ε => C'' ε g) J' ∈ Algebra.lamPowSet D.Z T' j) →
        (∀ g h, (Algebra.lamInv D.Z ^ j) (mobius (fun ε => C'' ε (g * h)) J') -
            (Algebra.lamInv D.Z ^ j) (mobius (fun ε => C'' ε g) J') -
            A g ((Algebra.lamInv D.Z ^ j) (mobius (fun ε => C'' ε h) J')) ∈
              Algebra.lamPowSet D.Z T' 1) →
        ∀ g, mobius (fun ε => C'' ε g) J' ∈ Algebra.lamPowSet D.Z T' (j + 1) := by
      intro J' j hj1 hjJ hjN hj hcj g
      let y : Gal(D.L/D.F) → SpaceP D.p D.n := fun g =>
        (Algebra.lamInv D.Z ^ j) (mobius (fun ε => C'' ε g) J')
      have hyj : ∀ g, InLamPow D d.lattice j (mobius (fun ε => C'' ε g) J') := fun g =>
        (mem_lamPowSet_iff j _).mp (hj g)
      have hy : ∀ g, y g ∈ Lat D d.lattice := fun g => by
        have := (hyj g).lamInv le_rfl
        rw [Nat.sub_self] at this
        exact this.mem
      let δ : Gal(D.L/D.F) → Residue D d.lattice 1 := fun g => toResidue D d.lattice 1 (y g)
      have hlcδ : IsLocallyConstant δ :=
        (isLocallyConstant_pi c hlc).comp fun v => toResidue D d.lattice 1
          ((Algebra.lamInv D.Z ^ j) (mobius (fun ε => residueLift D d.lattice (v (up ε))) J'))
      have hδc : ∀ g h, δ (g * h) = δ g + residueAct D d.lattice 1 g (δ h) := by
        intro g h
        have h1 := (mem_lamPowSet_iff 1 _).mp (hcj g h)
        have hAy : A g (y h) ∈ Lat D d.lattice := hA g _ (hy h)
        have e1 : toResidue D d.lattice 1 (y (g * h)) =
            toResidue D d.lattice 1 (y g) + toResidue D d.lattice 1 (A g (y h)) := by
          rw [← toResidue_add (hy g) hAy, toResidue_eq_iff (hy _) (add_mem (hy g) hAy),
            sub_add_eq_sub_sub]
          exact h1
        have e2 : toResidue D d.lattice 1 (A g (y h)) =
            residueAct D d.lattice 1 g (toResidue D d.lattice 1 (y h)) := by
          rw [toResidue_of_mem (hy h), residueAct_mk,
            toResidue_eq_iff hAy (lat_rho D d.lattice g _ (hy h)) |>.mpr (hAρ g _ (hy h)) |>.trans
              (toResidue_of_mem _)]
          rfl
        simp only [δ]
        rw [e1, e2]
      have hδ0 : δ = 0 := by
        refine hE.1 δ hlcδ hδc ?_ ?_
        · intro q hq hqZ g hg
          refine tame_vanish_inertia hT hS hL D d q hq δ hlcδ hδc ?_ g hg
          obtain ⟨s₀, a, b, hab⟩ := hone q hq hqZ
          obtain ⟨s, hs, hsi⟩ := Finset.exists_mem_ne (show 1 < J'.card by omega) s₀
          have hind : ∀ ε bb, (up (Function.update ε s bb)) s₀ = (up ε) s₀ := by
            intro ε bb
            by_cases h : s₀ = s'
            · subst h
              simp [up]
            · simp [up, Function.update_of_ne h, Function.update_of_ne hsi.symm]
          have : mobius (fun ε => C'' ε (selTau D q)) J' = 0 :=
            mobius_eq_zero_of_indep _ J' s hs fun ε bb => by
              simp only [C'', C, hab _ (hup _), hind]
          simp only [δ, y, this, map_zero]
          rw [toResidue_of_mem (zero_mem _)]
          rfl
        · intro g hg
          have : mobius (fun ε => C'' ε g) J' = 0 :=
            hconst _ J' (Finset.card_pos.mp (by omega)) fun ε => by
              simp only [C'', C, hsep g hg _ (hup ε), hsep g hg _ (hup _)]
          simp only [δ, y, this, map_zero]
          rw [toResidue_of_mem (zero_mem _)]
          rfl
      have h1 : InLamPow D d.lattice 1 (y g) := by
        rw [← toResidue_eq_zero_iff (hy g)]
        exact congrFun hδ0 g
      obtain ⟨u, hu, hue⟩ := h1
      rw [mem_lamPowSet_iff]
      refine ⟨u, hu, ?_⟩
      rw [← lam_pow_lamInv_pow (hyj g), pow_succ, mul_apply_eq_comp]
      exact congrArg _ (by simpa [y] using hue)
    have hdiv := (hbox D.p D.n D.Z T' S Gal(D.L/D.F) N D.cyclotomic hZst).2 A w'' C'' hA hAZ
      (fun ε g => hC _ g) hcoc'' hcong hstep J hJcard
    intro g
    have e : mobius (fun ε => C'' ε g) J = mobius (fun ε => C ε g) J := by
      unfold mobius
      refine Finset.sum_congr rfl fun ε hε => ?_
      have hsub := (Finset.mem_filter.mp hε).2
      have hf : ε s' = false := by
        by_contra h
        exact hs' (hsub (by simpa [cornerSet] using h))
      have hu : Function.update ε s' false = ε :=
        (Function.update_eq_self_iff (f := ε) (a := s') (b := false)).mpr hf.symm
      simp only [C'', up, hu]
    rw [← e]
    exact hdiv g
  let Ĉ : Cube S → Gal(D.L/D.F) → SpaceP D.p D.n := fun ε g =>
    Function.update (fun ε' => C ε' g) (fun _ => true)
      (C (fun _ => true) g - mobius (fun ε' => C ε' g) univ) ε
  have hmobC : ∀ g, mobius (fun ε => C ε g) univ ∈ Lat D d.lattice := fun g =>
    mobius_mem _ univ (latSub D d.lattice) fun ε => hC ε g
  have hĈ1 : ∀ g, Ĉ (fun _ => true) g = C (fun _ => true) g - mobius (fun ε => C ε g) univ :=
    fun g => by simp only [Ĉ, Function.update_self]
  have hĈne : ∀ ε, ε ≠ (fun _ => true) → ∀ g, Ĉ ε g = C ε g := fun ε hε g => by
    simp only [Ĉ, Function.update_of_ne hε]
  have hĈ : ∀ ε g, Ĉ ε g ∈ T' := by
    intro ε g
    by_cases h : ε = fun _ => true
    · subst h
      rw [hĈ1]
      exact sub_mem (hC _ g) (hmobC g)
    · rw [hĈne ε h]
      exact hC ε g
  have hres := (hdef D.p D.n D.Z T' S Gal(D.L/D.F) D.cyclotomic hZst A w Ĉ hA hAZ hĈ
    (fun g => by
      show mobius (Function.update (fun ε' => C ε' g) (fun _ => true) _) univ = 0
      rw [mobius_update_one]
      abel)
    (fun J hJ g => by
      show mobius (Function.update (fun ε' => C ε' g) (fun _ => true) _) J ∈ _
      rw [mobius_update_one_of_ne _ _ hJ]
      exact hface J hJ g)).2 N (by omega)
    (fun ε hε g h => by
      rw [hĈne ε hε, hĈne ε hε, hĈne ε hε]
      exact hCcoc ε hε g h)
  have hval : ∀ g, toResidue D d.lattice N (Ĉ (fun _ => true) g) =
      c (fun _ => true) g - mobius (fun ε => c ε g) univ := by
    intro g
    rw [hĈ1, toResidue_sub (hC _ g) (hmobC g), toResidue_mobius N _ (fun ε => hC ε g)]
    simp only [C, toResidue_residueLift]
  refine ⟨fun s g => ?_, fun g h => ?_⟩
  · have hcard : (univ.erase s).card = N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
      omega
    have hm := hface (univ.erase s) (fun e => by
      have := Finset.mem_univ s
      rw [← e] at this
      simp at this) g
    rw [hcard, mem_lamPowSet_iff] at hm
    have := (toResidue_eq_zero_iff (k := N) hm.mem).mpr hm
    rw [toResidue_mobius N _ (fun ε => hC ε g)] at this
    simpa only [C, toResidue_residueLift] using this
  · have hm := (mem_lamPowSet_iff N _).mp (hres g h)
    rw [hcube] at hm
    have h1 : Ĉ (fun _ => true) (g * h) - Ĉ (fun _ => true) g ∈ Lat D d.lattice :=
      sub_mem (hĈ _ _) (hĈ _ _)
    have h2 := lat_twist D d.lattice (χ fun _ => true).1 g _ (hĈ (fun _ => true) h)
    have := (toResidue_eq_zero_iff (k := N) (sub_mem h1 h2)).mpr hm
    rw [toResidue_sub h1 h2, toResidue_sub (hĈ _ _) (hĈ _ _), toResidue_twistP _ _ (hĈ _ h),
      hval, hval, hval, sub_eq_zero, sub_eq_iff_eq_add'] at this
    exact this

end B0199.Moment.Cube
