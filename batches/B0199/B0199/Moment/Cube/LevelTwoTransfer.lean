module

public import B0199.Moment.Cube.ExtendedCocycle

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

variable (d) in
def flatten (W : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 :=
  (W g).1 + (W g).2.val • d.column g

theorem flatten_cocycle {W : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    (hW : ∀ g h, W (g * h) = W g + extendedAction d g (W h)) (g h : Gal(D.L/D.F)) :
    flatten d W (g * h) = flatten d W g + residueAct D d.lattice 1 g (flatten d W h) +
      (W g).2.val • residueAct D d.lattice 1 g (d.column h) := by
  have hpv := residue_one_nsmul_eq_zero D d.lattice
  simp only [flatten]
  rw [hW, Prod.fst_add, Prod.snd_add]
  simp only [extendedAction]
  rw [column_cocycle, val_add_nsmul (hpv _), map_add, map_nsmul]
  simp only [nsmul_add]
  abel

theorem flatten_sub (W W' : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) (g : Gal(D.L/D.F)) :
    flatten d (fun g => W g - W' g) g = flatten d W g - flatten d W' g := by
  have hpv := residue_one_nsmul_eq_zero D d.lattice
  simp only [flatten, Prod.fst_sub, Prod.snd_sub]
  rw [val_sub_nsmul (hpv _)]
  abel

theorem flatten_locallyConstant {W : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    (hW : IsLocallyConstant W) : IsLocallyConstant (flatten d W) :=
  IsLocallyConstant.comp₂ hW (column_locallyConstant d) fun a c => a.1 + a.2.val • c

theorem sectionExtended_family (hsecs : Local.SectionFamiliesP) :
    IsSectionFamilyP d (extendedAction d) (sectionExtended d) :=
  (hsecs D d).2.2.1

theorem sectionExtended_snd (hsecs : Local.SectionFamiliesP) (q : PrimeIdeal D.F)
    (u : Residue D d.lattice 1 × ZMod D.p) (g : Gal(D.L/D.F)) :
    (sectionExtended d q u g).2 = sectionScalar d q u.2 g :=
  (hsecs D d).2.2.2.2.2.2.1 q u g

theorem sectionScalar_apply (q : PrimeIdeal D.F) (c : ZMod D.p) (g : Gal(D.L/D.F)) :
    sectionScalar d q c g = c * sectionScalar d q 1 g := by
  have e : c = c.val • (1 : ZMod D.p) := by rw [nsmul_one, ZMod.natCast_zmod_val]
  calc sectionScalar d q c g = sectionScalar d q (c.val • 1) g := by rw [← e]
    _ = c.val • sectionScalar d q 1 g := by rw [map_nsmul]; rfl
    _ = c * sectionScalar d q 1 g := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

namespace Shape

variable (fr : Shape D d m)

def extValues (x : ActiveTuple m D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice 2) :
    fr.TablePosition → Residue D d.lattice 1 × ZMod D.p :=
  fun P => extCocycle d (fr.twistAt x) θ (selTau D (fr.primeAt x P))

def extSum (x : ActiveTuple m D.F) (u : fr.TablePosition → Residue D d.lattice 1 × ZMod D.p) :
    Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p :=
  fr.secSum (extendedAction d) (sectionExtended d) x u

def oldPartTwo (x : ActiveTuple m D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice 2) :
    Gal(D.L/D.F) → Residue D d.lattice 2 :=
  fun g => θ g - liftLevel D d.lattice 1 (flatten d (fr.extSum x (fr.extValues x θ)) g)

def transferTwo (x x' : ActiveTuple m D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice 2) :
    Gal(D.L/D.F) → Residue D d.lattice 2 :=
  fun g => fr.oldPartTwo x θ g +
    liftLevel D d.lattice 1 (flatten d (fr.extSum x' (fr.extValues x θ)) g)

variable {fr}

theorem extSum_snd (hsecs : Local.SectionFamiliesP) {x : ActiveTuple m D.F}
    (u : fr.TablePosition → Residue D d.lattice 1 × ZMod D.p)
    (hfix : ∀ P, extendedAction d (selPhi D (fr.primeAt x P)) (u P) = u P) (g : Gal(D.L/D.F)) :
    (fr.extSum x u g).2 = ∑ P, (u P).2 * sectionScalar d (fr.primeAt x P) 1 g := by
  unfold extSum secSum
  rw [Prod.snd_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have e : sectionValue (extendedAction d) (sectionExtended d) (fr.primeAt x P) (u P) =
      sectionExtended d (fr.primeAt x P) (u P) := by simp [sectionValue, hfix P]
  rw [e, sectionExtended_snd hsecs, sectionScalar_apply]

theorem twistAt_sub_eq (hsecs : Local.SectionFamiliesP) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    (u : fr.TablePosition → Residue D d.lattice 1 × ZMod D.p)
    (hu : ∀ P, (u P).2 = fr.coordinate P)
    (hfix : ∀ P, extendedAction d (selPhi D (fr.primeAt x P)) (u P) = u P)
    (hfix' : ∀ P, extendedAction d (selPhi D (fr.primeAt x' P)) (u P) = u P) (g : Gal(D.L/D.F)) :
    Multiplicative.toAdd ((fr.twistAt x).1 g) - Multiplicative.toAdd ((fr.twistAt x').1 g) =
      (fr.extSum x u g).2 - (fr.extSum x' u g).2 := by
  have hsec := (hsecs D d).2.2.2.2.1
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  have hx' : ∀ s, x' s ∉ enlargedSet D ∧ Ideal.absNorm (x' s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm'.1 s).1, (hadm'.1 s).2.1⟩
  rw [extSum_snd hsecs u hfix, extSum_snd hsecs u hfix', fr.twistAt_spec x hsec hx,
    fr.twistAt_spec x' hsec hx']
  simp only [hu, Fintype.sum_sum_type, Shape.primeAt, Shape.coordinate]
  ring

theorem transferTwo_local {x x' : ActiveTuple m D.F} (htab : fr.table x = fr.table x')
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v ∨ ∃ w ∈ fr.inactive, v = .inl w) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L v) : fr.transferTwo x x' θ g = θ g := by
  have e := secSum_local (act := extendedAction d) (R := sectionExtended d)
    (ent := fun t => t.extended) (fun _ _ => rfl) htab (fr.extValues x θ) hv hg
  simp only [transferTwo, oldPartTwo, flatten, extSum, e, sub_add_cancel]

theorem oldPartTwo_eq {x : ActiveTuple m D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (g : Gal(D.L/D.F)) :
    fr.oldPartTwo x θ g = refCocycle d g + liftLevel D d.lattice 1 (flatten d
      (fun g => extCocycle d (fr.twistAt x) θ g - fr.extSum x (fr.extValues x θ) g) g) := by
  rw [flatten_sub, map_sub]
  simp only [oldPartTwo]
  rw [extCocycle_flat (χ := fr.twistAt x) hθr g]
  simp only [flatten]
  abel

section Transfer

variable (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
  (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
  (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres)

include hT hsecs hS hL hζ hcols hcf

theorem extValues_fixed (hrec : ∀ s, RecordSplits d (fr.record s)) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (P : fr.TablePosition) :
    extendedAction d (selPhi D (fr.primeAt x' P)) (fr.extValues x θ P) = fr.extValues x θ P := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have := residue_one_finite hstab
  rcases P with w | s
  · obtain ⟨hq, hN, hχ, hγ⟩ := fr.position_spec hS hT hζ hcf (hsecs D d).2.2.2.2.1 hadm (.inl w)
    have hpq : (D.p : 𝓞 D.F) ∉ (fr.primeAt x (.inl w)).asIdeal := fun h => hq ((hS D).2.1 _ h)
    exact (extended_isGaloisAction d hstab).tau_fixed (fun u => Prod.ext
        (by rw [Prod.smul_fst, Prod.fst_zero]; exact residue_one_nsmul_eq_zero D d.lattice _)
        (by rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]))
      hT hζ hpq hN (extendedAction_inertia hS hζ hcols hstab hq) (fr.twistAt x)
      (by rw [hχ]; exact hγ) _ (extCocycle_locallyConstant hθ.1)
      (extCocycle_cocycle hθ.2.1 hθr)
  · have hq := (hadm'.1 s).1
    have hpq : (D.p : 𝓞 D.F) ∉ (x' s).asIdeal := fun h => hq ((hS D).2.1 _ h)
    have hsp := fr.split_of_admissible hadm' s (hrec s)
    have hφ := (hT D _ hpq).2.1
    change extendedAction d (selPhi D (x' s)) _ = _
    simp only [extendedAction, residue_fixed_split hL d hsp hφ, column_split hL hcols d hsp hφ,
      smul_zero, sub_zero]

theorem oldTwo_spec (hrec : ∀ s, RecordSplits d (fr.record s)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) :
    IsLocallyConstant (fun g => extCocycle d (fr.twistAt x) θ g -
        fr.extSum x (fr.extValues x θ) g) ∧
      (∀ g h, extCocycle d (fr.twistAt x) θ (g * h) - fr.extSum x (fr.extValues x θ) (g * h) =
        (extCocycle d (fr.twistAt x) θ g - fr.extSum x (fr.extValues x θ) g) +
          extendedAction d g (extCocycle d (fr.twistAt x) θ h -
            fr.extSum x (fr.extValues x θ) h)) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → ∀ g ∈ inertiaAt D q,
        extCocycle d (fr.twistAt x) θ g - fr.extSum x (fr.extValues x θ) g = 0 := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hA := extended_isGaloisAction (d := d) hstab
  have hx := positions hS hT hζ hcf hsecs hadm
  have sc := secSum_cocycle hA (sectionExtended_family hsecs) hx (fr.extValues x θ)
  have hZc := extCocycle_cocycle hθ.2.1 hθr
  have hsub : ∀ g a b, extendedAction d g (a - b) = extendedAction d g a - extendedAction d g b :=
    fun g a b => by rw [eq_sub_iff_add_eq, ← hA.add, sub_add_cancel]
  have hlc : IsLocallyConstant (fun g => extCocycle d (fr.twistAt x) θ g -
      fr.extSum x (fr.extValues x θ) g) :=
    IsLocallyConstant.comp₂ (extCocycle_locallyConstant hθ.1) sc.1 fun a b => a - b
  have hc : ∀ g h,
      extCocycle d (fr.twistAt x) θ (g * h) - fr.extSum x (fr.extValues x θ) (g * h) =
        (extCocycle d (fr.twistAt x) θ g - fr.extSum x (fr.extValues x θ) g) +
          extendedAction d g
            (extCocycle d (fr.twistAt x) θ h - fr.extSum x (fr.extValues x θ) h) := by
    intro g h
    rw [hZc, show fr.extSum x (fr.extValues x θ) (g * h) = _ from sc.2 g h, hsub]
    abel
  refine ⟨hlc, hc, fun q hq => ?_⟩
  by_cases hex : ∃ P, fr.primeAt x P = q
  · obtain ⟨P, rfl⟩ := hex
    refine extended_tame_vanish hT hS hζ hcols hstab hq _ hlc hc ?_
    have e := secSum_tau hA (sectionExtended_family hsecs) hT hS hadm.2.2.1 hx
      (fr.extValues x θ) P
      (extValues_fixed hT hsecs hS hL hζ hcols hcf hrec hadm hadm hθ hθr P)
    change extCocycle d (fr.twistAt x) θ (selTau D (fr.primeAt x P)) -
      fr.extSum x (fr.extValues x θ) (selTau D (fr.primeAt x P)) = 0
    unfold extSum
    rw [e]
    exact sub_self _
  · simp only [not_exists] at hex
    intro g hg
    have hθ0 := fr.representatives_vanish_inertia x (hS D).1 (hsecs D d).2.2.2.2.1 hadm 2 θ hθ q hq
      (fun h => hex (.inl ⟨q, h⟩) rfl) (fun s h => hex (.inr s) h.symm) g hg
    have hχ := fr.twistAt_inertia x (hsecs D d).2.2.2.2.1 hadm hq
      (fun h => hex (.inl ⟨q, h⟩) rfl) (fun s h => hex (.inr s) h.symm) hg
    rw [extCocycle_inertia hS hζ hcols hstab hq hg hθ0 hχ]
    unfold extSum
    rw [secSum_inertia hA (sectionExtended_family hsecs) hx _ hq hex g hg, sub_zero]

theorem oldPartTwo_inertia (hrec : ∀ s, RecordSplits d (fr.record s)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)} (hg : g ∈ inertiaAt D q) :
    fr.oldPartTwo x θ g = 0 := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  have hτ0 : refCocycle d g = 0 :=
    localAllowed_inertia hqS (fun s hs => by
      by_contra hne
      exact hq ((hS D).2.2.1 d q ⟨s, hs, hne⟩)) ((refCocycle_spec d).1.2.2 (.inl q))
      ⟨g, inertia_le_decomposition q hg⟩ hg
  rw [oldPartTwo_eq hθr, hτ0, zero_add]
  simp only [flatten]
  rw [(oldTwo_spec hT hsecs hS hL hζ hcols hcf hrec hadm hθ hθr).2.2 q hq g hg]
  simp

theorem oldPartTwo_split (hrec : ∀ s, RecordSplits d (fr.record s)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : IsSplitIn (Kprime d m) q) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl q)) : fr.oldPartTwo x θ g = refCocycle d g := by
  obtain ⟨hlc, hc, hin⟩ := oldTwo_spec hT hsecs hS hL hζ hcols hcf hrec hadm hθ hθr
  have h0 := extended_vanish_Kprime hL hcols d m _ hlc hc hin g (hq g hg)
  rw [oldPartTwo_eq hθr]
  simp only [flatten]
  rw [h0, column_split hL hcols d hq hg]
  simp

theorem transferTwo_tau (hrec : ∀ s, RecordSplits d (fr.record s)) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (P : fr.TablePosition) :
    fr.transferTwo x x' θ (selTau D (fr.primeAt x' P)) = θ (selTau D (fr.primeAt x P)) := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hx' := positions hS hT hζ hcf hsecs hadm'
  have hx := positions hS hT hζ hcf hsecs hadm
  have hq := (hx' P).1
  have hpq : (D.p : 𝓞 D.F) ∉ (fr.primeAt x' P).asIdeal := fun h => hq ((hS D).2.1 _ h)
  have hτ := (hT D _ hpq).1.1
  have hq0 := (hx P).1
  have hpq0 : (D.p : 𝓞 D.F) ∉ (fr.primeAt x P).asIdeal := fun h => hq0 ((hS D).2.1 _ h)
  have hτ0 := (hT D _ hpq0).1.1
  have e := secSum_tau (extended_isGaloisAction d hstab) (sectionExtended_family hsecs) hT hS
    hadm'.2.2.1 hx' (fr.extValues x θ) P
    (extValues_fixed hT hsecs hS hL hζ hcols hcf hrec hadm hadm' hθ hθr P)
  have hv : d.column (selTau D (fr.primeAt x' P)) = 0 :=
    column_vanish hcols d _ (inertia_le_residualField hS hζ hstab _ hq hτ)
  have hv0 : d.column (selTau D (fr.primeAt x P)) = 0 :=
    column_vanish hcols d _ (inertia_le_residualField hS hζ hstab _ hq0 hτ0)
  simp only [transferTwo]
  rw [oldPartTwo_inertia hT hsecs hS hL hζ hcols hcf hrec hadm hθ hθr hq hτ, zero_add]
  simp only [flatten]
  unfold extSum
  rw [e, hv, smul_zero, add_zero]
  change liftLevel D d.lattice 1 (extCocycle d (fr.twistAt x) θ (selTau D (fr.primeAt x P))).1 = _
  rw [extCocycle_tau hS hζ hcols hstab _ θ hq0 hτ0]
  exact liftLevel_lamInvTwo (by rw [hθr, hv0])

theorem transferTwo_phi (hrec : ∀ s, RecordSplits d (fr.record s)) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x') (htab : fr.table x = fr.table x')
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives D d.lattice 2 (fr.twistAt x))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (s : Position m) : fr.transferTwo x x' θ (selPhi D (x' s)) = θ (selPhi D (x s)) := by
  have hq := (hadm.1 s).1
  have hpq : (D.p : 𝓞 D.F) ∉ (x s).asIdeal := fun h => hq ((hS D).2.1 _ h)
  have hq' := (hadm'.1 s).1
  have hpq' : (D.p : 𝓞 D.F) ∉ (x' s).asIdeal := fun h => hq' ((hS D).2.1 _ h)
  have hsp := fr.split_of_admissible hadm s (hrec s)
  have hsp' := fr.split_of_admissible hadm' s (hrec s)
  have hφd := (hT D _ hpq).2.1
  have hφd' := (hT D _ hpq').2.1
  have h0 := oldPartTwo_split hT hsecs hS hL hζ hcols hcf hrec hadm hθ hθr hsp' hφd'
  have h1 := oldPartTwo_split hT hsecs hS hL hζ hcols hcf hrec hadm hθ hθr hsp hφd
  have hφ := secSum_phi (act := extendedAction d) (R := sectionExtended d)
    (ent := fun t => t.extended) (fun _ _ => rfl) htab (fr.extValues x θ) (.inr s)
  simp only [Shape.primeAt] at hφ
  have href := congrArg (fun t => t.referenceCocycle) (congrFun (congrFun htab (.inr s)) (.inr s))
  simp only [Shape.table, Shape.fixedPlaceTable, Shape.primeAt] at href
  have e1 : θ (selPhi D (x s)) = fr.oldPartTwo x θ (selPhi D (x s)) +
      liftLevel D d.lattice 1 (flatten d (fr.extSum x (fr.extValues x θ)) (selPhi D (x s))) := by
    simp only [oldPartTwo, sub_add_cancel]
  rw [e1, h1]
  simp only [transferTwo]
  rw [h0, href]
  congr 2
  simp only [flatten, column_split hL hcols d hsp hφd, column_split hL hcols d hsp' hφd',
    smul_zero, add_zero]
  unfold extSum
  rw [hφ]

end Transfer

end Shape

end B0199.Moment.Cube
