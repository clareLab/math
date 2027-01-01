module

public import B0199.Moment.Cube.TableCount
public import B0199.Moment.Cube.SplitTransfer
public import B0199.Moment.Cube.KprimeVanishing
public import B0199.Moment.Cube.SupportProfile

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem residueAct_mul' {T : Set (SpaceP D.p D.n)} (k : ℕ) (g h : Gal(D.L/D.F))
    (x : Residue D T k) :
    residueAct D T k (g * h) x = residueAct D T k g (residueAct D T k h x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (latEnd D T (D.ρ (g * h)) (lat_rho D T (g * h)) y) =
    Submodule.Quotient.mk (latEnd D T (D.ρ g) (lat_rho D T g)
      (latEnd D T (D.ρ h) (lat_rho D T h) y))
  congr 1
  apply Subtype.ext
  change D.ρ (g * h) (y : SpaceP D.p D.n) = D.ρ g (D.ρ h y)
  rw [map_mul, mul_apply_eq_comp]

theorem residueAct_one' {T : Set (SpaceP D.p D.n)} (k : ℕ) (x : Residue D T k) :
    residueAct D T k 1 x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (latEnd D T (D.ρ 1) (lat_rho D T 1) y) = _
  congr 1
  apply Subtype.ext
  change D.ρ 1 (y : SpaceP D.p D.n) = y
  rw [map_one, one_apply_eq_self]

theorem split_rho (hL : Main.LowLatticesSpec) (d : LowDatum D) {q : PrimeIdeal D.F}
    (hq : IsSplitIn (Kprime d m) q) {k : ℕ} (hk : k ≤ m + 3) :
    ∀ g ∈ decomposition D.L (.inl q), ∀ y ∈ Lat D d.lattice,
      InLamPow D d.lattice k (D.ρ g y - y) := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have : Finite (Residue D d.lattice (m + 3)) := residue_finite hstab (m + 3)
  let K : Subgroup Gal(D.L/D.F) :=
    { carrier := {g | ∀ x : Residue D d.lattice (m + 3), residueAct D d.lattice (m + 3) g x = x}
      mul_mem' := fun {a b} ha hb x => by
        rw [residueAct_mul', hb, ha]
      one_mem' := fun x => residueAct_one' (m + 3) x
      inv_mem' := fun {a} ha x => by
        have e := ha (residueAct D d.lattice (m + 3) a⁻¹ x)
        rw [← residueAct_mul', mul_inv_cancel, residueAct_one'] at e
        exact e.symm }
  have hK : IsOpen (K : Set Gal(D.L/D.F)) := by
    have e : (K : Set Gal(D.L/D.F)) = ⋂ x : Residue D d.lattice (m + 3),
        {g | twistedAct D d.lattice (m + 3) (trivialChar D) g x = x} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← residueAct_eq_twistedAct]
      rfl
    rw [e]
    exact isOpen_iInter_of_finite fun x => isOpen_setOf_twistedAct_eq hstab (m + 3) _ x x
  have hKc : IsClosed (K : Set Gal(D.L/D.F)) := Subgroup.isClosed_of_isOpen K hK
  intro g hg y hy
  have hgK : g ∈ K := by
    have hq' := hq g hg
    unfold Kprime at hq'
    refine fixingSubgroup_fixedField_le hKc ?_ hq'
    intro g' hg'
    exact hg'.2.1
  have e : (Submodule.Quotient.mk (latEnd D d.lattice (D.ρ g) (lat_rho D d.lattice g) ⟨y, hy⟩) :
      Residue D d.lattice (m + 3)) = Submodule.Quotient.mk ⟨y, hy⟩ :=
    hgK (Submodule.Quotient.mk ⟨y, hy⟩)
  rw [Submodule.Quotient.eq, mem_lamLat_iff] at e
  obtain ⟨w, hw⟩ := e
  refine InLamPow.mono hk ⟨w, w.2, ?_⟩
  rw [← hw]
  rfl

theorem residue_fixed_split (hL : Main.LowLatticesSpec) (d : LowDatum D) {q : PrimeIdeal D.F}
    (hq : IsSplitIn (Kprime d m) q) {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl q))
    (z : Residue D d.lattice 1) : residueAct D d.lattice 1 g z = z := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have h1 := (split_residual hL d hq g hg).1
  rw [fixingSubgroup_residualField hstab] at h1
  exact h1.1 z

theorem column_split (hL : Main.LowLatticesSpec) (hcols : Main.LowColumnsSpec) (d : LowDatum D)
    {q : PrimeIdeal D.F} (hq : IsSplitIn (Kprime d m) q) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl q)) : d.column g = 0 :=
  column_vanish hcols d g (split_residual hL d hq g hg).1

theorem sectionEntry_evaluation {U : Type} [AddCommGroup U] {act : Gal(D.L/D.F) → U → U}
    {R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)} (Z : Finset (PrimeIdeal D.F))
    (E : Finset Gal(D.L/D.F)) (q r : PrimeIdeal D.F) (u : U) :
    (sectionEntry act (fun q u => R q u) Z E q r).evaluation u =
      sectionValue act R q u (selPhi D r) := by
  by_cases h1 : act (selPhi D q) u = u <;> simp [sectionEntry, sectionValue, h1]

theorem sectionEntry_separating {U : Type} [AddCommGroup U] {act : Gal(D.L/D.F) → U → U}
    {R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)} (Z : Finset (PrimeIdeal D.F))
    (E : Finset Gal(D.L/D.F)) (q r : PrimeIdeal D.F) (u : U) (g : ↥E) :
    (sectionEntry act (fun q u => R q u) Z E q r).separating u g = sectionValue act R q u g.1 := by
  by_cases h1 : act (selPhi D q) u = u <;> simp [sectionEntry, sectionValue, h1]

theorem IsGaloisAction.map_sum {U : Type} [AddCommGroup U] {act : Gal(D.L/D.F) → U → U}
    (h : IsGaloisAction act) (g : Gal(D.L/D.F)) {ι : Type} (s : Finset ι) (f : ι → U) :
    act g (∑ i ∈ s, f i) = ∑ i ∈ s, act g (f i) :=
  _root_.map_sum (AddMonoidHom.mk' (act g) (h.add g)) f s

namespace Shape

variable (fr : Shape D d m)

section Sums

variable {U : Type} [AddCommGroup U] {act : Gal(D.L/D.F) → U → U}
  {R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)}

def secSum (act : Gal(D.L/D.F) → U → U) (R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U))
    (x : ActiveTuple m D.F) (u : fr.TablePosition → U) (g : Gal(D.L/D.F)) : U :=
  ∑ P, sectionValue act R (fr.primeAt x P) (u P) g

variable {fr}

theorem secSum_cocycle (h : IsGaloisAction act) (hR : IsSectionFamilyP d act R)
    {x : ActiveTuple m D.F} (hx : ∀ P, fr.primeAt x P ∉ enlargedSet D ∧
      Ideal.absNorm (fr.primeAt x P).asIdeal ≡ 1 [MOD D.p]) (u : fr.TablePosition → U) :
    IsLocallyConstant (fr.secSum act R x u) ∧ ∀ g g', fr.secSum act R x u (g * g') =
      fr.secSum act R x u g + act g (fr.secSum act R x u g') := by
  have hc := fun P => sectionValue_cocycle h hR (hx P).1 (hx P).2 (u P)
  refine ⟨isLocallyConstant_finsetSum _ _ fun P => (hc P).1, fun g g' => ?_⟩
  change ∑ P, sectionValue act R (fr.primeAt x P) (u P) (g * g') =
    ∑ P, sectionValue act R (fr.primeAt x P) (u P) g +
      act g (∑ P, sectionValue act R (fr.primeAt x P) (u P) g')
  rw [Finset.sum_congr rfl fun P _ => (hc P).2.1 g g', Finset.sum_add_distrib, h.map_sum]

theorem secSum_tau (h : IsGaloisAction act) (hR : IsSectionFamilyP d act R)
    (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec) {x : ActiveTuple m D.F}
    (hinj : Function.Injective (fr.primeAt x))
    (hx : ∀ P, fr.primeAt x P ∉ enlargedSet D ∧
      Ideal.absNorm (fr.primeAt x P).asIdeal ≡ 1 [MOD D.p]) (u : fr.TablePosition → U)
    (P : fr.TablePosition) (hfix : act (selPhi D (fr.primeAt x P)) (u P) = u P) :
    fr.secSum act R x u (selTau D (fr.primeAt x P)) = u P := by
  have hq := (hx P).1
  have hpq : (D.p : 𝓞 D.F) ∉ (fr.primeAt x P).asIdeal := fun h' => hq ((hS D).2.1 _ h')
  have hτ : selTau D (fr.primeAt x P) ∈ inertiaAt D (fr.primeAt x P) := (hT D _ hpq).1.1
  unfold secSum
  rw [Finset.sum_eq_single P]
  · have e : sectionValue act R (fr.primeAt x P) (u P) = R (fr.primeAt x P) (u P) := by
      simp [sectionValue, hfix]
    rw [e]
    exact (hR _ hq (hx P).2 (u P) hfix).2.2.1
  · intro P' _ hP'
    exact (sectionValue_cocycle h hR (hx P').1 (hx P').2 (u P')).2.2 _ hq
      (fun e => hP' (hinj e).symm) _ hτ
  · intro hP
    exact absurd (Finset.mem_univ P) hP

theorem secSum_inertia (h : IsGaloisAction act) (hR : IsSectionFamilyP d act R)
    {x : ActiveTuple m D.F} (hx : ∀ P, fr.primeAt x P ∉ enlargedSet D ∧
      Ideal.absNorm (fr.primeAt x P).asIdeal ≡ 1 [MOD D.p]) (u : fr.TablePosition → U)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hne : ∀ P, fr.primeAt x P ≠ q) :
    ∀ g ∈ inertiaAt D q, fr.secSum act R x u g = 0 := fun g hg =>
  Finset.sum_eq_zero fun P _ =>
    (sectionValue_cocycle h hR (hx P).1 (hx P).2 (u P)).2.2 q hq (hne P).symm g hg

variable {ent : fr.TableEntry → SectionEntry D U fr.separators}

theorem secSum_phi (hent : ∀ q r, ent (fr.fixedPlaceTable q r) =
      sectionEntry act (fun q u => R q u) fr.inactive fr.separators q r)
    {x x' : ActiveTuple m D.F} (htab : fr.table x = fr.table x') (u : fr.TablePosition → U)
    (Q : fr.TablePosition) :
    fr.secSum act R x u (selPhi D (fr.primeAt x Q)) =
      fr.secSum act R x' u (selPhi D (fr.primeAt x' Q)) := by
  refine Finset.sum_congr rfl fun P _ => ?_
  have e := congrArg (fun t => (ent t).evaluation (u P)) (congrFun (congrFun htab P) Q)
  simp only [Shape.table, hent, sectionEntry_evaluation] at e
  exact e

theorem secSum_local (hent : ∀ q r, ent (fr.fixedPlaceTable q r) =
      sectionEntry act (fun q u => R q u) fr.inactive fr.separators q r)
    {x x' : ActiveTuple m D.F} (htab : fr.table x = fr.table x') (u : fr.TablePosition → U)
    {v : Place D.F} (hv : IsOld (enlargedSet D) v ∨ ∃ w ∈ fr.inactive, v = .inl w)
    {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L v) :
    fr.secSum act R x u g = fr.secSum act R x' u g := by
  refine Finset.sum_congr rfl fun P _ => ?_
  have e := congrArg (fun t => (ent t).localValue v (u P) ⟨g, hg⟩)
    (congrFun (congrFun htab P) P)
  simp only [Shape.table, hent, sectionEntry_localValue,
    ite_eq_left_of_eq_true _ _ (eq_true hv)] at e
  exact e

theorem secSum_separating (hent : ∀ q r, ent (fr.fixedPlaceTable q r) =
      sectionEntry act (fun q u => R q u) fr.inactive fr.separators q r)
    {x x' : ActiveTuple m D.F} (htab : fr.table x = fr.table x') (u : fr.TablePosition → U)
    {g : Gal(D.L/D.F)} (hg : g ∈ fr.separators) :
    fr.secSum act R x u g = fr.secSum act R x' u g := by
  refine Finset.sum_congr rfl fun P _ => ?_
  have e := congrArg (fun t => (ent t).separating (u P) ⟨g, hg⟩)
    (congrFun (congrFun htab P) P)
  simp only [Shape.table, hent, sectionEntry_separating] at e
  exact e

end Sums

theorem position_spec (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (P : fr.TablePosition) :
    fr.primeAt x P ∉ enlargedSet D ∧ Ideal.absNorm (fr.primeAt x P).asIdeal ≡ 1 [MOD D.p] ∧
      Multiplicative.toAdd ((fr.twistAt x).1 (selTau D (fr.primeAt x P))) = fr.coordinate P ∧
      fr.coordinate P ≠ 0 := by
  obtain ⟨E, C, -, -, hsupp, hrest, -, -⟩ :=
    hcf D.p D.F D.L (enlargedSet D) (fun q hq => (hS D).2.1 q hq)
  rcases P with ⟨w, hw⟩ | s
  · have hwS := fr.not_mem_enlargedSet_of_inactive hadm hw
    have hwb : w ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
      rw [hadm.2.2.2]
      exact hw
    have hpw : (D.p : 𝓞 D.F) ∉ w.asIdeal := fun h => hwS ((hS D).2.1 w h)
    have hτ : selTau D w ∈ inertiaAt D w := (hT D w hpw).1.1
    have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
      fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
    have hχ : Multiplicative.toAdd ((fr.twistAt x).1 (selTau D w)) =
        Multiplicative.toAdd (fr.base.1 (selTau D w)) := by
      rw [fr.twistAt_spec x hsec hx, Finset.sum_eq_zero fun s _ => by
        rw [(hsec (x s) (hx s).1 (hx s).2 1 rfl).2.2.2.1 w hwS
          (fun e => fr.ne_inactive hadm s (e ▸ hw)) _ hτ, mul_zero], add_zero]
    have hne : fr.base.1 (selTau D w) ≠ 1 :=
      (hrest (zetaL D) (selTau D) (hζ D)
        (fun q hq _ => (hT D q (fun h => hq ((hS D).2.1 q h))).1)).1 fr.base w hwb
    exact ⟨hwS, ((hsupp fr.base).2 w hwb).2, hχ, fun h0 => hne (toAdd_eq_zero.mp h0)⟩
  · exact ⟨(hadm.1 s).1, (hadm.1 s).2.1, fr.twistAt_selTau hsec hT hS hadm s, hadm.2.1 s⟩

theorem tau_fixed (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres) (hL : Main.LowLatticesSpec)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hrec : ∀ s, RecordSplits d (fr.record s)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (θ : Gal(D.L/D.F) → Residue D d.lattice 1)
    (hθ : IsLocallyConstant θ) (hc : ∀ g h, θ (g * h) = θ g + residueAct D d.lattice 1 g (θ h))
    (P : fr.TablePosition) :
    residueAct D d.lattice 1 (selPhi D (fr.primeAt x P)) (θ (selTau D (fr.primeAt x P))) =
      θ (selTau D (fr.primeAt x P)) := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  obtain ⟨hq, hN, hχ, hγ⟩ := fr.position_spec hS hT hζ hcf hsec hadm P
  have hpq : (D.p : 𝓞 D.F) ∉ (fr.primeAt x P).asIdeal := fun h => hq ((hS D).2.1 _ h)
  rcases P with w | s
  · exact crossed_tau_fixed hT hζ hstab (fun h => hq ((hS D).1 h)) hpq hN (fr.twistAt x)
      (by rw [hχ]; exact hγ) θ hθ hc
  · exact residue_fixed_split hL d (fr.split_of_admissible hadm s (hrec s)) (hT D _ hpq).2.1 _

end Shape

end B0199.Moment.Cube
