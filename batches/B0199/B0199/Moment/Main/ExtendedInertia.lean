module

public import B0199.Moment.Main.ExtendedCocycles

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem toResidue_sub (T : Set (SpaceP D.p D.n)) (k : ℕ) (y z : Lat D T) :
    toResidue T k (y - z) = toResidue T k y - toResidue T k z :=
  Submodule.Quotient.mk_sub _

theorem notMem_S_of_enlarged (hbig : Arith.EnlargedSetSpec) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) : q ∉ D.S := fun h => hq ((hbig D).1 h)

theorem refChar_inertia (hbig : Arith.EnlargedSetSpec) (d : LowDatum D) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : (refChar d).1 g = 1 := by
  by_contra h
  exact hq ((hbig D).2.2.1 d q ⟨g, hg, h⟩)

theorem cocycle_inertia_of_unramified {k : ℕ} (d : LowDatum D) {χ : PChar D.p D.F D.L}
    {θ : Gal(D.L/D.F) → Residue D d.lattice k} (hθ : θ ∈ representatives D d.lattice k χ)
    {q : PrimeIdeal D.F} (hq : q ∉ D.S) (hun : ¬ ramifiedAt D.p D.L χ q) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : θ g = 0 :=
  ((allowed_unramified d.lattice (lattice_stable d) k χ q hq hun _).1 (hθ.2.2 (.inl q))).2.2
    ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg

theorem refCocycle_inertia (hbig : Arith.EnlargedSetSpec) (d : LowDatum D) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : refCocycle d g = 0 :=
  cocycle_inertia_of_unramified d (refCocycle_mem d) (notMem_S_of_enlarged hbig hq)
    (fun ⟨_, hh, hne⟩ => hne (refChar_inertia hbig d hq hh)) hg

theorem column_inertia (d : LowDatum D) {q : PrimeIdeal D.F} (hq : q ∉ D.S) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : d.column g = 0 :=
  column_fixed d (inertia_le_residualField (lattice_stable d) hq hg)

theorem lam_factor (c : ZMod D.p) (hc : c ≠ 0) :
    ∃ V : Module.End ℚ_[D.p] (SpaceP D.p D.n),
      (∀ T : Set (SpaceP D.p D.n), ∀ y ∈ Lat D T, V y ∈ Lat D T) ∧ Commute V (lam D) ∧
        ∀ x, lam D x = V ((D.Z ^ c.val - 1) x) := by
  have hval : (c.val * c⁻¹.val) % D.p = 1 := by
    rw [← ZMod.val_mul, mul_inv_cancel₀ hc, ZMod.val_one]
  have hZ : (D.Z ^ c.val) ^ c⁻¹.val = D.Z := by
    rw [← pow_mul, ← Z_pow_mod, hval, pow_one]
  have hgeom := geom_sum_mul (D.Z ^ c.val) c⁻¹.val
  rw [hZ] at hgeom
  refine ⟨∑ i ∈ Finset.range c⁻¹.val, (D.Z ^ c.val) ^ i, fun T y hy => ?_,
    Commute.sum_left _ _ _ fun i _ => ((lam_commute_Z D).symm.pow_left c.val).pow_left i,
    fun x => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← pow_mul]
      exact lat_Z_pow D T _ _ hy
  · rw [← mul_apply_eq_comp, hgeom]
    rfl

theorem local_vector_mem {T : Set (SpaceP D.p D.n)} (c : ZMod D.p) (hc : c ≠ 0)
    {w : SpaceP D.p D.n} (h : (D.Z ^ c.val) w - w ∈ latPow D T 1) : w ∈ Lat D T := by
  obtain ⟨V, hVL, hVc, hV⟩ := lam_factor (D := D) c hc
  obtain ⟨y, hy, hyw⟩ := h
  have hyw' : lam D y = (D.Z ^ c.val) w - w := by simpa using hyw
  have hc' : V (lam D y) = lam D (V y) := by
    have h2 := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f y) hVc.eq
    simpa only [mul_apply_eq_comp] using h2
  have e : lam D w = lam D (V y) := by
    rw [hV, LinearMap.sub_apply, one_apply_eq_self, ← hyw', hc']
  have hw : w = V y := lam_bijective.1 e
  rw [hw]
  exact hVL T y hy

theorem selTau_ne_one (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F}
    (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) : χ.1 (selTau D q) ≠ 1 := by
  obtain ⟨E, C, -, -, -, htame, -, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  exact (htame (zetaL D) (selTau D) (zetaL_spec D)
    (fun q hq _ => selTau_spec D q (notMem_S_of_enlarged hbig hq))).1 χ q hq

theorem toAdd_selTau_ne_zero (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F}
    (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    Multiplicative.toAdd (χ.1 (selTau D q)) ≠ 0 := fun h =>
  selTau_ne_one hfib hbig hq (by rw [← ofAdd_toAdd (χ.1 (selTau D q)), h, ofAdd_zero])

theorem twist_selTau {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F} (hq : q ∉ D.S)
    (y : SpaceP D.p D.n) :
    twistP D.p D.ρ D.Z χ.1 (selTau D q) y =
      (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val) y := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  rw [twistP, mul_apply_eq_comp, D.unram q hq _ over.1 over.2 _ (selTau_spec D q hq).1,
    one_apply_eq_self]

section Support

variable {d : LowDatum D} {χ : PChar D.p D.F D.L} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}

theorem support_coboundary (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    ∃ w : SpaceP D.p D.n, ∃ hw : w ∈ Lat D d.lattice, ∀ g ∈ decomposition D.L (.inl q),
      θ g = twistedAct D d.lattice 2 χ g (toResidue d.lattice 2 ⟨w, hw⟩) -
        toResidue d.lattice 2 ⟨w, hw⟩ := by
  have hqS := notMem_S_of_enlarged hbig hq.1
  obtain ⟨w, -, hw', hx⟩ := (allowed_ramified d.lattice 2 χ q hqS hq.2 _).1 (hθ.2.2 (.inl q))
  have hτ := (selTau_spec D q hqS).1
  have hθτ := hx ⟨selTau D q, Ideal.inertia_le_stabilizer _ hτ⟩
  change θ (selTau D q) = _ at hθτ
  have h0 := hcol (selTau D q)
  rw [column_inertia d hqS hτ, hθτ] at h0
  change toResidue d.lattice 1 _ = 0 at h0
  have h1 : (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val) w - w ∈
      latPow D d.lattice 1 := by
    rw [← twist_selTau hqS]
    exact (toResidue_eq_zero_iff d.lattice 1 _).1 h0
  have hwL := local_vector_mem _ (toAdd_selTau_ne_zero hfib hbig hq) h1
  refine ⟨w, hwL, fun g hg => ?_⟩
  rw [show θ g = _ from hx ⟨g, hg⟩, twistedAct_toResidue, ← toResidue_sub]
  rfl

theorem extendedCocycle_selTau (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    extendedCocycle d χ θ (selTau D q) =
      ((Multiplicative.toAdd (χ.1 (selTau D q))).val • inertiaLabel D d.lattice 2 θ χ q,
        Multiplicative.toAdd (χ.1 (selTau D q))) := by
  have hqS := notMem_S_of_enlarged hbig hq.1
  obtain ⟨w, hw, hcob⟩ := support_coboundary hfib hbig hθ hcol hq
  have hτ := (selTau_spec D q hqS).1
  have hθτ : θ (selTau D q) = toResidue d.lattice 2
      ⟨(D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val) w - w,
        sub_mem (lat_Z_pow D d.lattice _ w hw) hw⟩ := by
    rw [hcob _ (Ideal.inertia_le_stabilizer _ hτ), twistedAct_toResidue, ← toResidue_sub]
    exact congrArg (toResidue d.lattice 2) (Subtype.ext (by
      show twistP D.p D.ρ D.Z χ.1 (selTau D q) w - w = _
      rw [twist_selTau hqS]))
  have hlab := inertiaLabel_of_coboundary θ χ q hw (selTau_ne_one hfib hbig hq) hθτ
  have hc : charDiff d χ (selTau D q) = Multiplicative.toAdd (χ.1 (selTau D q)) := by
    unfold charDiff
    rw [refChar_inertia hbig d hq.1 hτ, toAdd_one, sub_zero]
  have hq' : refQuotient d θ (selTau D q) =
      (Multiplicative.toAdd (χ.1 (selTau D q))).val • toResidue d.lattice 1 ⟨w, hw⟩ := by
    apply scaleResidue_injective d.lattice
    rw [scale_refQuotient hcol]
    unfold refDiff
    rw [refCocycle_inertia hbig d hq.1 hτ, sub_zero, hθτ]
    have e := toResidue_Z_pow_two d.lattice (Multiplicative.toAdd (χ.1 (selTau D q))).val ⟨w, hw⟩
    rw [← sub_eq_iff_eq_add'] at e
    rw [← e]
    rfl
  unfold extendedCocycle
  rw [hc, hq', column_inertia d hqS hτ, smul_zero, sub_zero, hlab]

theorem extendedCocycle_inertia_unramified (hbig : Arith.EnlargedSetSpec)
    (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hun : ¬ ramifiedAt D.p D.L χ q)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    extendedCocycle d χ θ g = 0 := by
  have hqS := notMem_S_of_enlarged hbig hq
  have hχ : χ.1 g = 1 := by
    by_contra h
    exact hun ⟨g, hg, h⟩
  have hc : charDiff d χ g = 0 := by
    unfold charDiff
    rw [hχ, refChar_inertia hbig d hq hg, toAdd_one, sub_zero]
  have hq' : refQuotient d θ g = 0 := by
    apply scaleResidue_injective d.lattice
    rw [scale_refQuotient hcol, map_zero]
    unfold refDiff
    rw [cocycle_inertia_of_unramified d hθ hqS hun hg, refCocycle_inertia hbig d hq hg, sub_zero]
  unfold extendedCocycle
  rw [hc, hq', column_inertia d hqS hg, smul_zero, sub_zero]
  rfl

theorem column_selPhi (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    d.column (selPhi D q) = residueAct D d.lattice 1 (selPhi D q)
      (inertiaLabel D d.lattice 2 θ χ q) - inertiaLabel D d.lattice 2 θ χ q := by
  have hqS := notMem_S_of_enlarged hbig hq.1
  obtain ⟨w, hw, hcob⟩ := support_coboundary hfib hbig hθ hcol hq
  have hτ := (selTau_spec D q hqS).1
  have hθτ : θ (selTau D q) = toResidue d.lattice 2
      ⟨(D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val) w - w,
        sub_mem (lat_Z_pow D d.lattice _ w hw) hw⟩ := by
    rw [hcob _ (Ideal.inertia_le_stabilizer _ hτ), twistedAct_toResidue, ← toResidue_sub]
    exact congrArg (toResidue d.lattice 2) (Subtype.ext (by
      show twistP D.p D.ρ D.Z χ.1 (selTau D q) w - w = _
      rw [twist_selTau hqS]))
  rw [inertiaLabel_of_coboundary θ χ q hw (selTau_ne_one hfib hbig hq) hθτ, ← hcol,
    hcob _ (selPhi_spec D q).2, map_sub, residueMap_twistedAct, twistedAct_one_eq]
  rfl

theorem extendedCocycle_selTau_fixed (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    extendedAction d (selPhi D q) (extendedCocycle d χ θ (selTau D q)) =
      extendedCocycle d χ θ (selTau D q) := by
  rw [extendedCocycle_selTau hfib hbig hθ hcol hq]
  simp only [extendedAction]
  rw [column_selPhi hfib hbig hθ hcol hq, map_nsmul, smul_sub, sub_sub_cancel]

end Support

end B0199.Moment
