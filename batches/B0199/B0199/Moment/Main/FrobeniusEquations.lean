module

public import B0199.Moment.Main.ExtendedInertia

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

def liftTwo (T : Set (SpaceP D.p D.n)) (s : Residue D T 1) : Residue D T 2 :=
  toResidue T 2 (Classical.choose (exists_toResidue T 1 s))

theorem residueMap_liftTwo (T : Set (SpaceP D.p D.n)) (s : Residue D T 1) :
    residueMap D T (show 1 ≤ 2 by norm_num) (liftTwo T s) = s :=
  Classical.choose_spec (exists_toResidue T 1 s)

def frobeniusOffset (d : LowDatum D) (q : PrimeIdeal D.F) (s : Residue D d.lattice 1) :
    Residue D d.lattice 1 :=
  Function.invFun (scaleResidue D d.lattice 1 1)
    (twistedAct D d.lattice 2 (refChar d) (selPhi D q) (liftTwo d.lattice s) -
      liftTwo d.lattice s - refCocycle d (selPhi D q))

def FrobeniusCondition (d : LowDatum D) (q : PrimeIdeal D.F) (s : Residue D d.lattice 1)
    (x : Residue D d.lattice 1 × ZMod D.p) : Prop :=
  ∃ t, x.1 - x.2.val • s - frobeniusOffset d q s = residueAct D d.lattice 1 (selPhi D q) t - t

theorem scale_frobeniusOffset (d : LowDatum D) (q : PrimeIdeal D.F) (s : Residue D d.lattice 1)
    (hF : d.column (selPhi D q) = residueAct D d.lattice 1 (selPhi D q) s - s) :
    scaleResidue D d.lattice 1 1 (frobeniusOffset d q s) =
      twistedAct D d.lattice 2 (refChar d) (selPhi D q) (liftTwo d.lattice s) -
        liftTwo d.lattice s - refCocycle d (selPhi D q) := by
  apply Function.invFun_eq (f := scaleResidue D d.lattice 1 1)
  apply mem_range_scaleResidue d.lattice
  rw [map_sub, map_sub, residueMap_twistedAct, twistedAct_one_eq, residueMap_liftTwo,
    refCocycle_column, hF, sub_self]

section Support

variable {d : LowDatum D} {χ : PChar D.p D.F D.L} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}

theorem support_label (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    ∃ w : SpaceP D.p D.n, ∃ hw : w ∈ Lat D d.lattice, (∀ g ∈ decomposition D.L (.inl q),
      θ g = twistedAct D d.lattice 2 χ g (toResidue d.lattice 2 ⟨w, hw⟩) -
        toResidue d.lattice 2 ⟨w, hw⟩) ∧
      inertiaLabel D d.lattice 2 θ χ q = toResidue d.lattice 1 ⟨w, hw⟩ := by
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
  exact ⟨w, hw, hcob, inertiaLabel_of_coboundary θ χ q hw (selTau_ne_one hfib hbig hq) hθτ⟩

theorem frobeniusCondition_selPhi (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    FrobeniusCondition d q (inertiaLabel D d.lattice 2 θ χ q)
      (extendedCocycle d χ θ (selPhi D q)) := by
  obtain ⟨w, hw, hcob, hlab⟩ := support_label hfib hbig hθ hcol hq
  have hF := column_selPhi hfib hbig hθ hcol hq
  have hW : residueMap D d.lattice (show 1 ≤ 2 by norm_num) (toResidue d.lattice 2 ⟨w, hw⟩) =
      inertiaLabel D d.lattice 2 θ χ q := by
    rw [hlab]
    rfl
  obtain ⟨t, ht⟩ := mem_range_scaleResidue d.lattice
    (x := toResidue d.lattice 2 ⟨w, hw⟩ - liftTwo d.lattice (inertiaLabel D d.lattice 2 θ χ q))
    (by rw [map_sub, hW, residueMap_liftTwo, sub_self])
  refine ⟨t, scaleResidue_injective d.lattice ?_⟩
  have hoff := scale_frobeniusOffset d q _ hF
  have hcx : (charDiff d χ (selPhi D q)).val •
      residueAct D d.lattice 1 (selPhi D q) (inertiaLabel D d.lattice 2 θ χ q) =
      (Multiplicative.toAdd (χ.1 (selPhi D q))).val •
        residueAct D d.lattice 1 (selPhi D q) (inertiaLabel D d.lattice 2 θ χ q) -
      (Multiplicative.toAdd ((refChar d).1 (selPhi D q))).val •
        residueAct D d.lattice 1 (selPhi D q) (inertiaLabel D d.lattice 2 θ χ q) := by
    unfold charDiff
    rw [val_nsmul_sub]
  have hθφ := hcob (selPhi D q) (selPhi_spec D q).2
  have htw := twistedAct_two_eq d.lattice χ (selPhi D q) (toResidue d.lattice 2 ⟨w, hw⟩)
  have htw0 := twistedAct_two_eq d.lattice (refChar d) (selPhi D q)
    (liftTwo d.lattice (inertiaLabel D d.lattice 2 θ χ q))
  rw [hW] at htw
  rw [residueMap_liftTwo] at htw0
  have hrq := scale_refQuotient hcol (selPhi D q)
  unfold refDiff at hrq
  show scaleResidue D d.lattice 1 1 ((refQuotient d θ (selPhi D q) -
      (charDiff d χ (selPhi D q)).val • d.column (selPhi D q)) -
      (charDiff d χ (selPhi D q)).val • inertiaLabel D d.lattice 2 θ χ q -
      frobeniusOffset d q (inertiaLabel D d.lattice 2 θ χ q)) =
    scaleResidue D d.lattice 1 1 (residueAct D d.lattice 1 (selPhi D q) t - t)
  rw [map_sub, map_sub, map_sub, map_sub, hrq, hoff, scaleResidue_residueAct, ht, hθφ, htw, htw0,
    hF, smul_sub, hcx]
  simp only [map_sub]
  abel

end Support

end B0199.Moment
