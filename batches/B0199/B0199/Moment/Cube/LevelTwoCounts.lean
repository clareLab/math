module

public import B0199.Moment.Cube.LevelTwoTransfer

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem inertiaLabel_congr {T : Set (SpaceP D.p D.n)} {k : ℕ}
    {θ θ' : Gal(D.L/D.F) → Residue D T k} {χ χ' : PChar D.p D.F D.L} {q q' : PrimeIdeal D.F}
    (h1 : θ (selTau D q) = θ' (selTau D q')) (h2 : χ.1 (selTau D q) = χ'.1 (selTau D q')) :
    inertiaLabel D T k θ χ q = inertiaLabel D T k θ' χ' q' := by
  unfold inertiaLabel
  rw [h1, h2]

theorem twistedAct_two_sub {T : Set (SpaceP D.p D.n)} (χ χ' : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) (y : Residue D T 2) :
    twistedAct D T 2 χ g y - twistedAct D T 2 χ' g y =
      liftLevel D T 1 ((Multiplicative.toAdd (χ.1 g) - Multiplicative.toAdd (χ'.1 g)).val •
        residueAct D T 1 g (residueMap D T (by norm_num : 1 ≤ 2) y)) := by
  rw [twistedAct_two χ, twistedAct_two χ', val_sub_nsmul (residue_one_nsmul_eq_zero D T _),
    map_sub]
  abel

namespace Shape

variable {fr : Shape D d m}

theorem transferTwo_separating {x x' : ActiveTuple m D.F} (htab : fr.table x = fr.table x')
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) {g : Gal(D.L/D.F)} (hg : g ∈ fr.separators) :
    fr.transferTwo x x' θ g = θ g := by
  have e := secSum_separating (act := extendedAction d) (R := sectionExtended d)
    (ent := fun t => t.extended) (fun _ _ => rfl) htab (fr.extValues x θ) hg
  simp only [transferTwo, oldPartTwo, flatten, extSum, e, sub_add_cancel]

theorem transferTwo_reduce {x x' : ActiveTuple m D.F} (θ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (g : Gal(D.L/D.F)) :
    residueMap D d.lattice (show 1 ≤ 2 by norm_num) (fr.transferTwo x x' θ g) =
      residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) := by
  simp only [transferTwo, oldPartTwo, map_add, map_sub, residueMap_liftLevel, sub_zero, add_zero]

theorem isFull_of_strictLabel (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (htab : fr.table x = fr.table x')
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hl : fr.strictLabel 2 x θ = fr.strictLabel 2 x' θ') :
    IsFull d 2 fr.H (fr.twistAt x) θ → IsFull d 2 fr.H (fr.twistAt x') θ' := by
  have hsec := (hsecs D d).2.2.2.2.1
  intro hfull
  unfold IsFull at hfull ⊢
  refine eq_top_iff.mpr (hfull.symm.le.trans (AddSubgroup.closure_mono ?_))
  rintro _ ⟨q, ⟨hqs, hqn⟩, g, rfl⟩
  rw [fr.supportSet_twistAt hsec hT hS hadm] at hqs
  rcases hqs with hw | ⟨s, rfl⟩
  · have hwS := fr.not_mem_enlargedSet_of_inactive hadm hw
    have hpw : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hwS ((hS D).2.1 q h)
    have hτd : selTau D q ∈ decomposition D.L (.inl q) :=
      inertia_le_decomposition q (hT D q hpw).1.1
    have hv : IsOld (enlargedSet D) (.inl q) ∨
        ∃ w ∈ fr.inactive, (.inl q : Place D.F) = .inl w := Or.inr ⟨q, hw, rfl⟩
    have e := congrFun (congrFun (congrArg (fun ℓ : fr.StrictLabel 2 => ℓ.2.1) hl) (.inl q))
      ⟨_, hτd⟩
    simp only [strictLabel, ite_eq_left_of_eq_true _ _ (eq_true hv)] at e
    refine ⟨q, ⟨?_, hqn⟩, g, ?_⟩
    · rw [fr.supportSet_twistAt hsec hT hS hadm']
      exact Or.inl hw
    · rw [inertiaLabel_congr e
        (fr.twistAt_inactive hsec hT hS hadm hadm' htab hw _ hτd)]
  · have e := congrFun (congrArg (fun ℓ : fr.StrictLabel 2 => ℓ.2.2) hl) s
    simp only [strictLabel] at e
    have hχ : (fr.twistAt x).1 (selTau D (x s)) = (fr.twistAt x').1 (selTau D (x' s)) := by
      apply Multiplicative.toAdd.injective
      rw [fr.twistAt_selTau hsec hT hS hadm s, fr.twistAt_selTau hsec hT hS hadm' s]
    refine ⟨x' s, ⟨?_, (hadm'.1 s).2.2.1⟩, g, ?_⟩
    · rw [fr.supportSet_twistAt hsec hT hS hadm']
      exact Or.inr ⟨s, rfl⟩
    · rw [inertiaLabel_congr e hχ]

section Transfer

variable (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
  (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
  (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres)

include hT hsecs hS hL hζ hcols hcf

theorem extValues_transferTwo (hrec : ∀ s, RecordSplits d (fr.record s))
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) :
    fr.extValues x' (fr.transferTwo x x' θ) = fr.extValues x θ := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  funext P
  obtain ⟨hq, -, hχ, -⟩ := fr.position_spec hS hT hζ hcf (hsecs D d).2.2.2.2.1 hadm P
  obtain ⟨hq', -, hχ', -⟩ := fr.position_spec hS hT hζ hcf (hsecs D d).2.2.2.2.1 hadm' P
  have hpq : (D.p : 𝓞 D.F) ∉ (fr.primeAt x P).asIdeal := fun h => hq ((hS D).2.1 _ h)
  have hpq' : (D.p : 𝓞 D.F) ∉ (fr.primeAt x' P).asIdeal := fun h => hq' ((hS D).2.1 _ h)
  simp only [extValues]
  rw [extCocycle_tau hS hζ hcols hstab _ _ hq' (hT D _ hpq').1.1,
    extCocycle_tau hS hζ hcols hstab _ _ hq (hT D _ hpq).1.1,
    transferTwo_tau hT hsecs hS hL hζ hcols hcf hrec hadm hadm' hθ hθr P, hχ, hχ']

theorem transferTwo_mem (hrec : ∀ s, RecordSplits d (fr.record s)) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x') (htab : fr.table x = fr.table x')
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) :
    fr.transferTwo x x' θ ∈ representatives D d.lattice 2 (fr.twistAt x') := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hA := extended_isGaloisAction d hstab
  have hx := positions hS hT hζ hcf hsecs hadm
  have hx' := positions hS hT hζ hcf hsecs hadm'
  set u := fr.extValues x θ with hudef
  have sc : IsLocallyConstant (fr.extSum x u) ∧ ∀ g g', fr.extSum x u (g * g') =
      fr.extSum x u g + extendedAction d g (fr.extSum x u g') :=
    secSum_cocycle hA (sectionExtended_family hsecs) hx u
  have sc' : IsLocallyConstant (fr.extSum x' u) ∧ ∀ g g', fr.extSum x' u (g * g') =
      fr.extSum x' u g + extendedAction d g (fr.extSum x' u g') :=
    secSum_cocycle hA (sectionExtended_family hsecs) hx' u
  have hfix := extValues_fixed hT hsecs hS hL hζ hcols hcf hrec hadm hadm hθ hθr
  have hfix' := extValues_fixed hT hsecs hS hL hζ hcols hcf hrec hadm hadm' hθ hθr
  have hu2 : ∀ P, (u P).2 = fr.coordinate P := fun P => by
    obtain ⟨hq, -, hχ, -⟩ := fr.position_spec hS hT hζ hcf (hsecs D d).2.2.2.2.1 hadm P
    have hpq : (D.p : 𝓞 D.F) ∉ (fr.primeAt x P).asIdeal := fun h => hq ((hS D).2.1 _ h)
    rw [hudef]
    simp only [extValues]
    rw [extCocycle_tau hS hζ hcols hstab _ _ hq (hT D _ hpq).1.1, hχ]
  have hsub := twistAt_sub_eq hsecs hadm hadm' u hu2 hfix hfix'
  have hθ' : ∀ g, fr.transferTwo x x' θ g = θ g -
      liftLevel D d.lattice 1 (flatten d (fr.extSum x u) g) +
      liftLevel D d.lattice 1 (flatten d (fr.extSum x' u) g) := fun g => rfl
  have hlcS : IsLocallyConstant (flatten d (fr.extSum x u)) := flatten_locallyConstant sc.1
  have hlcS' : IsLocallyConstant (flatten d (fr.extSum x' u)) := flatten_locallyConstant sc'.1
  have hlc : IsLocallyConstant (fr.transferTwo x x' θ) := by
    have e : fr.transferTwo x x' θ = fun g => θ g -
        liftLevel D d.lattice 1 (flatten d (fr.extSum x u) g) +
        liftLevel D d.lattice 1 (flatten d (fr.extSum x' u) g) := funext hθ'
    rw [e]
    exact IsLocallyConstant.comp₂ (IsLocallyConstant.comp₂ hθ.1 (hlcS.comp _) fun a b => a - b)
      (hlcS'.comp _) fun a b => a + b
  have hc : ∀ g h, fr.transferTwo x x' θ (g * h) = fr.transferTwo x x' θ g +
      twistedAct D d.lattice 2 (fr.twistAt x') g (fr.transferTwo x x' θ h) := by
    intro g h
    have e1 := twistedAct_two_sub (fr.twistAt x) (fr.twistAt x') g (θ h)
    rw [hθr, hsub, val_sub_nsmul (residue_one_nsmul_eq_zero D d.lattice _), map_sub] at e1
    have e2 : twistedAct D d.lattice 2 (fr.twistAt x') g
        (liftLevel D d.lattice 1 (flatten d (fr.extSum x u) h)) =
        liftLevel D d.lattice 1 (residueAct D d.lattice 1 g (flatten d (fr.extSum x u) h)) :=
      twistedAct_liftLevel D d.lattice 1 _ g _
    have e3 : twistedAct D d.lattice 2 (fr.twistAt x') g
        (liftLevel D d.lattice 1 (flatten d (fr.extSum x' u) h)) =
        liftLevel D d.lattice 1 (residueAct D d.lattice 1 g (flatten d (fr.extSum x' u) h)) :=
      twistedAct_liftLevel D d.lattice 1 _ g _
    have e4 := flatten_cocycle sc.2 g h
    have e5 := flatten_cocycle sc'.2 g h
    rw [hθ', hθ', hθ', hθ.2.1, e4, e5, eq_add_of_sub_eq e1]
    simp only [map_add, map_sub, e2, e3]
    abel
  refine ⟨hlc, hc, fun v => ?_⟩
  by_cases hold : IsOld (enlargedSet D) v ∨ ∃ w ∈ fr.inactive, v = .inl w
  · have heq : (fun g : decomposition D.L v => fr.transferTwo x x' θ g.1) = fun g => θ g.1 :=
      funext fun g => transferTwo_local htab θ hold g.2
    rw [heq, ← fr.localAllowed_eq_of_table (hsecs D d).2.2.2.2.1 hT hS hadm hadm' hrec htab 2 v
      hold]
    exact hθ.2.2 v
  rcases v with q | w
  swap
  · exact (hold (Or.inl trivial)).elim
  have hq : q ∉ enlargedSet D := fun h => hold (Or.inl h)
  have hqi : q ∉ fr.inactive := fun h => hold (Or.inr ⟨q, h, rfl⟩)
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq ((hS D).2.1 q h)
  by_cases hex : ∃ s, x' s = q
  · obtain ⟨s, rfl⟩ := hex
    have hqx := (hadm.1 s).1
    have hpqx : (D.p : 𝓞 D.F) ∉ (x s).asIdeal := fun h => hqx ((hS D).2.1 _ h)
    have hqxS : x s ∉ D.S := fun h => hqx ((hS D).1 h)
    have hτx : selTau D (x s) ∈ inertiaAt D (x s) := (hT D _ hpqx).1.1
    have hτx' : selTau D (x' s) ∈ inertiaAt D (x' s) := (hT D _ hpq).1.1
    have hγx := fr.twistAt_selTau (hsecs D d).2.2.2.2.1 hT hS hadm s
    have hγx' := fr.twistAt_selTau (hsecs D d).2.2.2.2.1 hT hS hadm' s
    obtain ⟨w, hw, hwv⟩ := exists_coboundary_of_mem_localAllowed hqxS hτx
      (by rw [hγx]; exact hadm.2.1 s) (hθ.2.2 (.inl (x s)))
    have hres := split_rho hL d (fr.split_of_admissible hadm s (hrec s)) (k := 3) (by omega)
    have hres' := split_rho hL d (fr.split_of_admissible hadm' s (hrec s)) (k := 3) (by omega)
    have hφ := fr.twistAt_phi hsecs hadm hadm' htab (.inr s)
    refine coboundary_mem_localAllowed hT hζ hstab (fr.twistAt x') hqS hpq hres' _ hlc
      (fun g _ h _ => hc g h) hw ?_ ?_
    · have e := transferTwo_tau hT hsecs hS hL hζ hcols hcf hrec hadm hadm' hθ hθr (.inr s)
      simp only [Shape.primeAt] at e
      rw [e, (hwv _ (inertia_le_decomposition _ hτx)).2]
      change toResidue D d.lattice 2
          (twistP D.p D.ρ D.Z (fr.twistAt x).1 (selTau D (x s)) w - w) =
        toResidue D d.lattice 2 (twistP D.p D.ρ D.Z (fr.twistAt x').1 (selTau D (x' s)) w - w)
      rw [twistP_inertia hqxS hτx, twistP_inertia hqS hτx', hγx, hγx']
    · rw [transferTwo_phi hT hsecs hS hL hζ hcols hcf hrec hadm hadm' htab hθ hθr s,
        (hwv _ (hT D _ hpqx).2.1).2]
      rw [(toResidue_twist_sub (fr.twistAt x) (hres _ (hT D _ hpqx).2.1) hw).2,
        (toResidue_twist_sub (fr.twistAt x') (hres' _ (hT D _ hpq).2.1) hw).2]
      change toResidue D d.lattice 2
          ((D.Z ^ (Multiplicative.toAdd ((fr.twistAt x).1 (selPhi D (fr.primeAt x (.inr s))))).val
            - 1) w) = toResidue D d.lattice 2
          ((D.Z ^ (Multiplicative.toAdd ((fr.twistAt x').1
            (selPhi D (fr.primeAt x' (.inr s))))).val - 1) w)
      rw [hφ]
  · simp only [not_exists] at hex
    have hex' : ∀ P, fr.primeAt x' P ≠ q := by
      rintro (w | s)
      · exact fun h => hqi (by rw [← h]; exact w.2)
      · exact hex s
    obtain ⟨-, hφd, hφF, -⟩ := hT D q hpq
    refine unramified_mem_localAllowed hstab 2 (fr.twistAt x') hqS hφd hφF
      (fun g hg => fr.twistAt_inertia x' (hsecs D d).2.2.2.2.1 hadm' hq hqi
        (fun s h => hex s h.symm) hg) _ (hlc.comp_continuous continuous_subtype_val)
      (fun g h => hc g.1 h.1) (fun g hg => ?_)
    show fr.transferTwo x x' θ g.1 = 0
    have hv : d.column g.1 = 0 :=
      column_vanish hcols d _ (inertia_le_residualField hS hζ hstab _ hq hg)
    simp only [transferTwo]
    rw [oldPartTwo_inertia hT hsecs hS hL hζ hcols hcf hrec hadm hθ hθr hq hg, zero_add]
    simp only [flatten, hv, smul_zero, add_zero]
    unfold extSum
    rw [secSum_inertia hA (sectionExtended_family hsecs) hx' _ hq hex' g.1 hg]
    exact map_zero _

theorem transferTwo_transferTwo (hrec : ∀ s, RecordSplits d (fr.record s))
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) :
    fr.transferTwo x' x (fr.transferTwo x x' θ) = θ := by
  have hv := extValues_transferTwo hT hsecs hS hL hζ hcols hcf hrec hadm hadm' hθ hθr
  funext g
  simp only [transferTwo, oldPartTwo, hv]
  abel

open scoped Classical in
theorem strictLabel_transferTwo (hrec : ∀ s, RecordSplits d (fr.record s))
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    (htab : fr.table x = fr.table x') {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) :
    fr.strictLabel 2 x' (fr.transferTwo x x' θ) = fr.strictLabel 2 x θ := by
  unfold strictLabel
  have h1 : (fun g : ↥fr.separators => fr.transferTwo x x' θ g.1) = fun g => θ g.1 :=
    funext fun g => transferTwo_separating htab θ g.2
  have h2 : (fun (v : Place D.F) (g : decomposition D.L v) =>
      if IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q then
        fr.transferTwo x x' θ g.1 else 0) = fun v g =>
      if IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q then θ g.1 else 0 := by
    funext v g
    split_ifs with hv
    · exact transferTwo_local htab θ hv g.2
    · rfl
  have h3 : (fun s => fr.transferTwo x x' θ (selTau D (x' s))) = fun s => θ (selTau D (x s)) :=
    funext fun s => transferTwo_tau hT hsecs hS hL hζ hcols hcf hrec hadm hadm' hθ hθr (.inr s)
  rw [h1, h2, h3]

theorem fullCount_eq (hrec : ∀ s, RecordSplits d (fr.record s)) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x') (htab : fr.table x = fr.table x') :
    fullCount d fr.H (fr.twistAt x) = fullCount d fr.H (fr.twistAt x') := by
  unfold fullCount
  refine Set.ncard_congr (fun θ _ => fr.transferTwo x x' θ) (fun θ hθ => ?_)
    (fun θ₁ θ₂ h₁ h₂ e => ?_) (fun θ' hθ' => ?_)
  · obtain ⟨hθ, hθr, hfull⟩ := hθ
    refine ⟨transferTwo_mem hT hsecs hS hL hζ hcols hcf hrec hadm hadm' htab hθ hθr,
      fun g => by rw [transferTwo_reduce, hθr], ?_⟩
    exact isFull_of_strictLabel hT hsecs hS hadm hadm' htab
      (strictLabel_transferTwo hT hsecs hS hL hζ hcols hcf hrec hadm hadm' htab hθ hθr).symm
      hfull
  · rw [← transferTwo_transferTwo hT hsecs hS hL hζ hcols hcf hrec hadm hadm' h₁.1 h₁.2.1, e,
      transferTwo_transferTwo hT hsecs hS hL hζ hcols hcf hrec hadm hadm' h₂.1 h₂.2.1]
  · obtain ⟨hθ, hθr, hfull⟩ := hθ'
    refine ⟨fr.transferTwo x' x θ', ⟨transferTwo_mem hT hsecs hS hL hζ hcols hcf hrec hadm'
      hadm htab.symm hθ hθr, fun g => by rw [transferTwo_reduce, hθr], ?_⟩,
      transferTwo_transferTwo hT hsecs hS hL hζ hcols hcf hrec hadm' hadm hθ hθr⟩
    exact isFull_of_strictLabel hT hsecs hS hadm' hadm htab.symm
      (strictLabel_transferTwo hT hsecs hS hL hζ hcols hcf hrec hadm' hadm htab.symm hθ
        hθr).symm hfull

theorem columnLabels_subset (hrec : ∀ s, RecordSplits d (fr.record s))
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    (htab : fr.table x = fr.table x') :
    {ℓ | ∃ θ ∈ representatives D d.lattice 2 (fr.twistAt x),
      (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
        fr.strictLabel 2 x θ = ℓ} ⊆
    {ℓ | ∃ θ ∈ representatives D d.lattice 2 (fr.twistAt x'),
      (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
        fr.strictLabel 2 x' θ = ℓ} := by
  rintro ℓ ⟨θ, hθ, hθr, rfl⟩
  exact ⟨fr.transferTwo x x' θ,
    transferTwo_mem hT hsecs hS hL hζ hcols hcf hrec hadm hadm' htab hθ hθr,
    fun g => by rw [transferTwo_reduce, hθr],
    strictLabel_transferTwo hT hsecs hS hL hζ hcols hcf hrec hadm hadm' htab hθ hθr⟩

end Transfer

end Shape

end B0199.Moment.Cube
