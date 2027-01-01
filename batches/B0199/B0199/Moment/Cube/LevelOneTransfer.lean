module

public import B0199.Moment.Cube.SectionSums

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem twistP_inertia {q : PrimeIdeal D.F} (hqS : q ∉ D.S) {g : Gal(D.L/D.F)}
    (hg : g ∈ inertiaAt D q) (χ : PChar D.p D.F D.L) (w : SpaceP D.p D.n) :
    twistP D.p D.ρ D.Z χ.1 g w = (D.Z ^ (Multiplicative.toAdd (χ.1 g)).val) w := by
  simp only [twistP, rho_inertia hqS hg, mul_one]

theorem representatives_one_cocycle {T : Set (SpaceP D.p D.n)} {χ : PChar D.p D.F D.L}
    {θ : Gal(D.L/D.F) → Residue D T 1} (hθ : θ ∈ representatives D T 1 χ) :
    ∀ g h, θ (g * h) = θ g + residueAct D T 1 g (θ h) := fun g h => by
  rw [hθ.2.1, twistedAct_one]

theorem sectionV_family (hsecs : Local.SectionFamiliesP) :
    IsSectionFamilyP d (fun g x => residueAct D d.lattice 1 g x) (sectionV d) :=
  (hsecs D d).1

namespace Shape

variable (fr : Shape D d m)

def tauValues {U : Type} (x : ActiveTuple m D.F) (θ : Gal(D.L/D.F) → U) :
    fr.TablePosition → U :=
  fun P => θ (selTau D (fr.primeAt x P))

def oldPart (x : ActiveTuple m D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice 1) :
    Gal(D.L/D.F) → Residue D d.lattice 1 :=
  fun g => θ g -
    fr.secSum (fun g x => residueAct D d.lattice 1 g x) (sectionV d) x (fr.tauValues x θ) g

def transferOne (x x' : ActiveTuple m D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice 1) :
    Gal(D.L/D.F) → Residue D d.lattice 1 :=
  fun g => fr.oldPart x θ g +
    fr.secSum (fun g x => residueAct D d.lattice 1 g x) (sectionV d) x' (fr.tauValues x θ) g

variable {fr}

theorem positions (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres) (hsecs : Local.SectionFamiliesP)
    {x : ActiveTuple m D.F} (hadm : fr.IsAdmissible x) (P : fr.TablePosition) :
    fr.primeAt x P ∉ enlargedSet D ∧ Ideal.absNorm (fr.primeAt x P).asIdeal ≡ 1 [MOD D.p] :=
  ⟨(fr.position_spec hS hT hζ hcf (hsecs D d).2.2.2.2.1 hadm P).1,
    (fr.position_spec hS hT hζ hcf (hsecs D d).2.2.2.2.1 hadm P).2.1⟩

theorem twistAt_phi (hsecs : Local.SectionFamiliesP) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x') (htab : fr.table x = fr.table x')
    (Q : fr.TablePosition) :
    (fr.twistAt x).1 (selPhi D (fr.primeAt x Q)) =
      (fr.twistAt x').1 (selPhi D (fr.primeAt x' Q)) := by
  have hsec := (hsecs D d).2.2.2.2.1
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  have hx' : ∀ s, x' s ∉ enlargedSet D ∧ Ideal.absNorm (x' s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm'.1 s).1, (hadm'.1 s).2.1⟩
  have hb := congrArg (fun t => t.base) (congrFun (congrFun htab (.inr (posA m))) Q)
  simp only [Shape.table, Shape.fixedPlaceTable] at hb
  have hs : ∀ t, sectionScalar d (x t) 1 (selPhi D (fr.primeAt x Q)) =
      sectionScalar d (x' t) 1 (selPhi D (fr.primeAt x' Q)) := fun t => by
    have e := congrArg (fun e => (e.scalar.evaluation 1 : ZMod D.p))
      (congrFun (congrFun htab (.inr t)) Q)
    simp only [Shape.table, Shape.fixedPlaceTable, sectionEntry, Shape.primeAt, ↓reduceIte] at e
    exact e
  apply Multiplicative.toAdd.injective
  rw [fr.twistAt_spec x hsec hx, fr.twistAt_spec x' hsec hx', hb,
    Finset.sum_congr rfl fun t _ => by rw [hs t]]

section Transfer

theorem oldPart_cocycle (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcf : Arith.CharacterFibres)
    {x : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) :
    IsLocallyConstant (fr.oldPart x θ) ∧
      ∀ g h, fr.oldPart x θ (g * h) = fr.oldPart x θ g +
        residueAct D d.lattice 1 g (fr.oldPart x θ h) := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have sc := secSum_cocycle (vector_isGaloisAction hstab) (sectionV_family hsecs)
    (positions hS hT hζ hcf hsecs hadm) (fr.tauValues x θ)
  refine ⟨IsLocallyConstant.comp₂ hθ.1 sc.1 fun a b => a - b, fun g h => ?_⟩
  simp only [oldPart]
  rw [representatives_one_cocycle hθ, sc.2, map_sub]
  abel

theorem oldPart_inertia (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcf : Arith.CharacterFibres)
    {x : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hrec : ∀ s, RecordSplits d (fr.record s)) {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) :
    ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → ∀ g ∈ inertiaAt D q, fr.oldPart x θ g = 0 := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hV := vector_isGaloisAction hstab
  have hx := positions hS hT hζ hcf hsecs hadm
  obtain ⟨hlc, hc⟩ := oldPart_cocycle hT hsecs hS hL hζ hcf hadm hθ
  intro q hq
  by_cases hex : ∃ P, fr.primeAt x P = q
  · obtain ⟨P, rfl⟩ := hex
    refine tame_vanish_inertia hT hS hL D d _ hq _ hlc hc ?_
    simp only [oldPart]
    rw [secSum_tau hV (sectionV_family hsecs) hT hS hadm.2.2.1 hx _ P
      (fr.tau_fixed hS hT hζ hcf hL (hsecs D d).2.2.2.2.1 hrec hadm θ hθ.1
        (representatives_one_cocycle hθ) P)]
    exact sub_self _
  · simp only [not_exists] at hex
    intro g hg
    simp only [oldPart]
    rw [fr.representatives_vanish_inertia x (hS D).1 (hsecs D d).2.2.2.2.1 hadm 1 θ
        hθ q hq (fun h => hex (.inl ⟨q, h⟩) rfl) (fun s h => hex (.inr s) h.symm) g hg,
      secSum_inertia hV (sectionV_family hsecs) hx _ hq hex g hg, sub_zero]

theorem oldPart_split (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres)
    {x : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hrec : ∀ s, RecordSplits d (fr.record s)) {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) {q : PrimeIdeal D.F}
    (hq : IsSplitIn (Kprime d m) q) : ∀ g ∈ decomposition D.L (.inl q), fr.oldPart x θ g = 0 :=
  residue_vanish_split hL hcols d _ (oldPart_cocycle hT hsecs hS hL hζ hcf hadm hθ).1
    (oldPart_cocycle hT hsecs hS hL hζ hcf hadm hθ).2
    (oldPart_inertia hT hsecs hS hL hζ hcf hadm hrec hθ) hq

theorem tau_fixed' (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) (P : fr.TablePosition) :
    residueAct D d.lattice 1 (selPhi D (fr.primeAt x' P)) (θ (selTau D (fr.primeAt x P))) =
      θ (selTau D (fr.primeAt x P)) := by
  rcases P with w | s
  · exact fr.tau_fixed hS hT hζ hcf hL (hsecs D d).2.2.2.2.1 hrec hadm θ hθ.1
      (representatives_one_cocycle hθ) (.inl w)
  · have hq := (hadm'.1 s).1
    have hpq : (D.p : 𝓞 D.F) ∉ (x' s).asIdeal := fun h => hq ((hS D).2.1 _ h)
    exact residue_fixed_split hL d (fr.split_of_admissible hadm' s (hrec s)) (hT D _ hpq).2.1 _

theorem transferOne_tau (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) (P : fr.TablePosition) :
    fr.transferOne x x' θ (selTau D (fr.primeAt x' P)) = θ (selTau D (fr.primeAt x P)) := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hx' := positions hS hT hζ hcf hsecs hadm'
  have hq := (hx' P).1
  have hpq : (D.p : 𝓞 D.F) ∉ (fr.primeAt x' P).asIdeal := fun h => hq ((hS D).2.1 _ h)
  simp only [transferOne]
  rw [oldPart_inertia hT hsecs hS hL hζ hcf hadm hrec hθ _ hq _ (hT D _ hpq).1.1, zero_add,
    secSum_tau (vector_isGaloisAction hstab) (sectionV_family hsecs) hT hS hadm'.2.2.1 hx' _ P
      (tau_fixed' hT hsecs hS hL hζ hcf hadm hadm' hrec hθ P)]
  rfl

theorem transferOne_phi (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    (htab : fr.table x = fr.table x') {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) (s : Position m) :
    fr.transferOne x x' θ (selPhi D (x' s)) = θ (selPhi D (x s)) := by
  have hq := (hadm.1 s).1
  have hpq : (D.p : 𝓞 D.F) ∉ (x s).asIdeal := fun h => hq ((hS D).2.1 _ h)
  have hq' := (hadm'.1 s).1
  have hpq' : (D.p : 𝓞 D.F) ∉ (x' s).asIdeal := fun h => hq' ((hS D).2.1 _ h)
  have h0 := oldPart_split hT hsecs hS hL hζ hcols hcf hadm hrec hθ
    (fr.split_of_admissible hadm' s (hrec s)) _ (hT D _ hpq').2.1
  have h1 := oldPart_split hT hsecs hS hL hζ hcols hcf hadm hrec hθ
    (fr.split_of_admissible hadm s (hrec s)) _ (hT D _ hpq).2.1
  have hφ := secSum_phi (act := fun g x => residueAct D d.lattice 1 g x) (R := sectionV d)
    (ent := fun t => t.vector) (fun _ _ => rfl) htab (fr.tauValues x θ) (.inr s)
  simp only [Shape.primeAt] at hφ
  simp only [oldPart] at h1
  simp only [transferOne, h0, zero_add]
  rw [← hφ]
  exact (sub_eq_zero.mp h1).symm

theorem transferOne_local {x x' : ActiveTuple m D.F} (htab : fr.table x = fr.table x')
    (θ : Gal(D.L/D.F) → Residue D d.lattice 1) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v ∨ ∃ w ∈ fr.inactive, v = .inl w) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L v) : fr.transferOne x x' θ g = θ g := by
  have e := secSum_local (act := fun g x => residueAct D d.lattice 1 g x) (R := sectionV d)
    (ent := fun t => t.vector) (fun _ _ => rfl) htab (fr.tauValues x θ) hv hg
  simp only [transferOne, oldPart, e, sub_add_cancel]

theorem transferOne_separating {x x' : ActiveTuple m D.F} (htab : fr.table x = fr.table x')
    (θ : Gal(D.L/D.F) → Residue D d.lattice 1) {g : Gal(D.L/D.F)} (hg : g ∈ fr.separators) :
    fr.transferOne x x' θ g = θ g := by
  have e := secSum_separating (act := fun g x => residueAct D d.lattice 1 g x) (R := sectionV d)
    (ent := fun t => t.vector) (fun _ _ => rfl) htab (fr.tauValues x θ) hg
  simp only [transferOne, oldPart, e, sub_add_cancel]

theorem transferOne_mem (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    (htab : fr.table x = fr.table x') {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) :
    fr.transferOne x x' θ ∈ representatives D d.lattice 1 (fr.twistAt x') := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hV := vector_isGaloisAction hstab
  have hx' := positions hS hT hζ hcf hsecs hadm'
  obtain ⟨hlc0, hc0⟩ := oldPart_cocycle hT hsecs hS hL hζ hcf hadm hθ
  have sc := secSum_cocycle hV (sectionV_family hsecs) hx' (fr.tauValues x θ)
  have hlc : IsLocallyConstant (fr.transferOne x x' θ) :=
    IsLocallyConstant.comp₂ hlc0 sc.1 fun a b => a + b
  have hc : ∀ g h, fr.transferOne x x' θ (g * h) =
      fr.transferOne x x' θ g + residueAct D d.lattice 1 g (fr.transferOne x x' θ h) := by
    intro g h
    simp only [transferOne]
    rw [hc0, sc.2, map_add]
    abel
  have hc' : ∀ g h, fr.transferOne x x' θ (g * h) =
      fr.transferOne x x' θ g + twistedAct D d.lattice 1 (fr.twistAt x') g
        (fr.transferOne x x' θ h) := fun g h => by rw [twistedAct_one, hc]
  refine ⟨hlc, hc', fun v => ?_⟩
  by_cases hold : IsOld (enlargedSet D) v ∨ ∃ w ∈ fr.inactive, v = .inl w
  · have heq : (fun g : decomposition D.L v => fr.transferOne x x' θ g.1) = fun g => θ g.1 :=
      funext fun g => transferOne_local htab θ hold g.2
    rw [heq, ← fr.localAllowed_eq_of_table (hsecs D d).2.2.2.2.1 hT hS hadm hadm' hrec htab 1 v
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
    have hres := split_rho hL d (fr.split_of_admissible hadm s (hrec s)) (k := 2) (by omega)
    have hres' := split_rho hL d (fr.split_of_admissible hadm' s (hrec s)) (k := 2) (by omega)
    have hφ := fr.twistAt_phi hsecs hadm hadm' htab (.inr s)
    refine coboundary_mem_localAllowed hT hζ hstab (fr.twistAt x') hqS hpq hres' _ hlc
      (fun g _ h _ => hc' g h) hw ?_ ?_
    · have e := transferOne_tau hT hsecs hS hL hζ hcf hadm hadm' hrec hθ (.inr s)
      simp only [Shape.primeAt] at e
      rw [e, (hwv _ (inertia_le_decomposition _ hτx)).2]
      change toResidue D d.lattice 1 (twistP D.p D.ρ D.Z (fr.twistAt x).1 (selTau D (x s)) w - w) =
        toResidue D d.lattice 1 (twistP D.p D.ρ D.Z (fr.twistAt x').1 (selTau D (x' s)) w - w)
      rw [twistP_inertia hqxS hτx, twistP_inertia hqS hτx', hγx, hγx']
    · rw [transferOne_phi hT hsecs hS hL hζ hcols hcf hadm hadm' hrec htab hθ s,
        (hwv _ (hT D _ hpqx).2.1).2]
      rw [(toResidue_twist_sub (fr.twistAt x) (hres _ (hT D _ hpqx).2.1) hw).2,
        (toResidue_twist_sub (fr.twistAt x') (hres' _ (hT D _ hpq).2.1) hw).2]
      change toResidue D d.lattice 1
          ((D.Z ^ (Multiplicative.toAdd ((fr.twistAt x).1 (selPhi D (fr.primeAt x (.inr s))))).val
            - 1) w) = toResidue D d.lattice 1
          ((D.Z ^ (Multiplicative.toAdd ((fr.twistAt x').1
            (selPhi D (fr.primeAt x' (.inr s))))).val - 1) w)
      rw [hφ]
  · simp only [not_exists] at hex
    have hex' : ∀ P, fr.primeAt x' P ≠ q := by
      rintro (w | s)
      · exact fun h => hqi (by rw [← h]; exact w.2)
      · exact hex s
    obtain ⟨-, hφd, hφF, -⟩ := hT D q hpq
    refine unramified_mem_localAllowed hstab 1 (fr.twistAt x') hqS hφd hφF
      (fun g hg => fr.twistAt_inertia x' (hsecs D d).2.2.2.2.1 hadm' hq hqi
        (fun s h => hex s h.symm) hg) _ (hlc.comp_continuous continuous_subtype_val)
      (fun g h => hc' g.1 h.1) (fun g hg => ?_)
    show fr.transferOne x x' θ g.1 = 0
    simp only [transferOne]
    rw [oldPart_inertia hT hsecs hS hL hζ hcf hadm hrec hθ q hq g.1 hg, zero_add]
    exact secSum_inertia hV (sectionV_family hsecs) hx' _ hq hex' g.1 hg

theorem transferOne_transferOne (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) :
    fr.transferOne x' x (fr.transferOne x x' θ) = θ := by
  have hv : fr.tauValues x' (fr.transferOne x x' θ) = fr.tauValues x θ :=
    funext fun P => transferOne_tau hT hsecs hS hL hζ hcf hadm hadm' hrec hθ P
  funext g
  simp only [transferOne, oldPart, hv]
  abel

open scoped Classical in
theorem strictLabel_transferOne (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    (htab : fr.table x = fr.table x') {θ : Gal(D.L/D.F) → Residue D d.lattice 1}
    (hθ : θ ∈ representatives D d.lattice 1 (fr.twistAt x)) :
    fr.strictLabel 1 x' (fr.transferOne x x' θ) = fr.strictLabel 1 x θ := by
  unfold strictLabel
  have h1 : (fun g : ↥fr.separators => fr.transferOne x x' θ g.1) = fun g => θ g.1 :=
    funext fun g => transferOne_separating htab θ g.2
  have h2 : (fun (v : Place D.F) (g : decomposition D.L v) =>
      if IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q then
        fr.transferOne x x' θ g.1 else 0) = fun v g =>
      if IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q then θ g.1 else 0 := by
    funext v g
    split_ifs with hv
    · exact transferOne_local htab θ hv g.2
    · rfl
  have h3 : (fun s => fr.transferOne x x' θ (selTau D (x' s))) = fun s => θ (selTau D (x s)) :=
    funext fun s => transferOne_tau hT hsecs hS hL hζ hcf hadm hadm' hrec hθ (.inr s)
  rw [h1, h2, h3]

theorem allowedCount_eq (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    (htab : fr.table x = fr.table x') :
    allowedCount D d.lattice (fr.twistAt x) = allowedCount D d.lattice (fr.twistAt x') := by
  unfold allowedCount
  refine Set.ncard_congr (fun θ _ => fr.transferOne x x' θ)
    (fun θ hθ => transferOne_mem hT hsecs hS hL hζ hcols hcf hadm hadm' hrec htab hθ)
    (fun θ₁ θ₂ h₁ h₂ e => ?_) (fun θ' hθ' => ⟨fr.transferOne x' x θ',
      transferOne_mem hT hsecs hS hL hζ hcols hcf hadm' hadm hrec htab.symm hθ',
      transferOne_transferOne hT hsecs hS hL hζ hcf hadm' hadm hrec hθ'⟩)
  rw [← transferOne_transferOne hT hsecs hS hL hζ hcf hadm hadm' hrec h₁, e,
    transferOne_transferOne hT hsecs hS hL hζ hcf hadm hadm' hrec h₂]

theorem labelSet_one_subset (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres)
    {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') (hrec : ∀ s, RecordSplits d (fr.record s))
    (htab : fr.table x = fr.table x') :
    {ℓ | ∃ θ ∈ representatives D d.lattice 1 (fr.twistAt x), fr.strictLabel 1 x θ = ℓ} ⊆
      {ℓ | ∃ θ ∈ representatives D d.lattice 1 (fr.twistAt x'), fr.strictLabel 1 x' θ = ℓ} := by
  rintro ℓ ⟨θ, hθ, rfl⟩
  exact ⟨fr.transferOne x x' θ,
    transferOne_mem hT hsecs hS hL hζ hcols hcf hadm hadm' hrec htab hθ,
    strictLabel_transferOne hT hsecs hS hL hζ hcf hadm hadm' hrec htab hθ⟩

end Transfer

end Shape

end B0199.Moment.Cube
