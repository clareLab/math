module

public import B0198.Moment.Means.Conditions
public import B0198.Moment.Means.Reversal
public import B0198.Moment.Means.RowCharacter
public import B0198.Moment.Means.Stabilizers
public import B0198.Moment.Means.PrimeChoices

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem sectionData_spec (hsec : B0198.Moment.Local.SectionFamilies) (d : LowDatum D) :
    IsSectionData d (sectionData d) :=
  Classical.epsilon_spec (hsec D d)

theorem odd_of_not_mem_enlargedSet (hbig : B0198.Moment.Arith.IsEnlargedAll) (r : PrimeIdeal D.F)
    (hr : r ∉ enlargedSet D) : (2 : 𝓞 D.F) ∉ r.asIdeal :=
  fun h2 => hr ((hbig D).1 (D.dyadic r h2))

theorem not_mem_S_of_not_mem_enlargedSet (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (r : PrimeIdeal D.F) (hr : r ∉ enlargedSet D) : r ∉ D.S :=
  fun h => hr ((hbig D).1 h)

theorem dual_section_crossed (d : LowDatum D)
    (w : Gal(D.L/D.F) → (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2))
    (hw : ∀ g h, w (g * h) = w g + extendedDualAction d g (w h)) (g h : Gal(D.L/D.F))
    (x : Residue D d.lattice 1 × ZMod 2) :
    w (g * h) x = w g x + w h (extendedAction d g⁻¹ x) := by
  rw [hw g h, AddMonoidHom.add_apply, extendedDualAction_apply]

theorem row_reversal (hrec : B0198.Moment.Local.BinaryCupReciprocity)
    (htame : B0198.Moment.Local.TameCupError) (hsec : B0198.Moment.Local.SectionFamilies)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (d : LowDatum D) (p q p' q' : PrimeIdeal D.F)
    (l l' : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) (m m' : Residue D d.lattice 1 × ZMod 2)
    (hp : (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D)
    (hq : (2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D)
    (hp' : (2 : 𝓞 D.F) ∉ p'.asIdeal ∧ p' ∉ enlargedSet D)
    (hq' : (2 : 𝓞 D.F) ∉ q'.asIdeal ∧ q' ∉ enlargedSet D)
    (hpq : p ≠ q) (hpq' : p ≠ q') (hp'q : p' ≠ q) (hp'q' : p' ≠ q')
    (hl : extendedDualAction d (selPhi D.L p) l = l)
    (hl' : extendedDualAction d (selPhi D.L p') l' = l')
    (hm : extendedAction d (selPhi D.L q) m = m) (hm' : extendedAction d (selPhi D.L q') m' = m')
    (holdD : ∀ v : Place D.F, IsOld (enlargedSet D) v →
      ∃ x : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2, ∀ g ∈ decomposition D.L v,
        sectionExtendedDual d p l g - sectionExtendedDual d p' l' g =
          extendedDualAction d g x - x)
    (holdM : ∀ v : Place D.F, IsOld (enlargedSet D) v → ∃ x : Residue D d.lattice 1 × ZMod 2,
      ∀ g ∈ decomposition D.L v,
        sectionExtended d q m g - sectionExtended d q' m' g = extendedAction d g x - x) :
    l (sectionExtended d q m (selPhi D.L p)) + sectionExtendedDual d p l (selPhi D.L q) m =
      l' (sectionExtended d q' m' (selPhi D.L p')) +
        sectionExtendedDual d p' l' (selPhi D.L q') m' := by
  have hsd := sectionData_spec hsec d
  have hsM : IsSectionFamily D (extendedAction d) (sectionExtended d) := hsd.2.2.1
  have hsD : IsSectionFamily D (extendedDualAction d) (sectionExtendedDual d) := hsd.2.2.2.1
  let _ := extendedDistribMulAction d (column_crossed d)
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  obtain ⟨u_lc, u_cr, u_τ, u_0⟩ := hsM q hq.1 hq.2 m hm
  obtain ⟨u'_lc, u'_cr, u'_τ, u'_0⟩ := hsM q' hq'.1 hq'.2 m' hm'
  obtain ⟨w_lc, w_cr, w_τ, w_0⟩ := hsD p hp.1 hp.2 l hl
  obtain ⟨w'_lc, w'_cr, w'_τ, w'_0⟩ := hsD p' hp'.1 hp'.2 l' hl'
  have holdD' : ∀ v : Place D.F, IsOld (enlargedSet D) v →
      ∃ β : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2, ∀ g ∈ decomposition D.L v, ∀ x,
        sectionExtendedDual d p l g x - sectionExtendedDual d p' l' g x =
          β (g⁻¹ • x) - β x := by
    intro v hv
    obtain ⟨β, hβ⟩ := holdD v hv
    refine ⟨β, fun g hg x => ?_⟩
    have h := congrArg (fun f => f x) (hβ g hg)
    simp only [AddMonoidHom.sub_apply] at h
    rw [h, extendedDualAction_apply]
    rfl
  have key := four_term_reversal hrec htame (M := Residue D d.lattice 1 × ZMod 2)
    (isOpen_stabilizer_extended d) (enlargedSet D) (fun r h2 => (hbig D).1 (D.dyadic r h2))
    (fun r hr g hg x => extendedAction_inertia d r (not_mem_S_of_not_mem_enlargedSet hbig r hr)
      g hg x)
    (selTau D.L) (selPhi D.L)
    (fun r hr => selTau_spec r (odd_of_not_mem_enlargedSet hbig r hr))
    (fun r _ => (selPhi_spec r).1) p q p' q' hp.2 hq.2 hp'.2 hq'.2 hpq hpq' hp'q hp'q'
    (sectionExtended d q m) (sectionExtended d q' m') (sectionExtendedDual d p l)
    (sectionExtendedDual d p' l') u_lc u'_lc w_lc w'_lc u_cr u'_cr
    (dual_section_crossed d _ w_cr) (dual_section_crossed d _ w'_cr) u_0 u'_0 w_0 w'_0
    holdM holdD'
  rw [w_τ, u_τ, w'_τ, u'_τ] at key
  exact key

theorem extendedAction_of_fixing (d : LowDatum D) (g : Gal(D.L/D.F))
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedAction d g m = m := by
  rw [fixingSubgroup_residualField (lowLattice_isStable d)] at hg
  exact extendedAction_of_mem d g hg m

theorem row_character (hsec : B0198.Moment.Local.SectionFamilies)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (d : LowDatum D) (p q : PrimeIdeal D.F)
    (lp lq : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) (mp mq : Residue D d.lattice 1 × ZMod 2)
    (hp : (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D)
    (hlp : extendedDualAction d (selPhi D.L p) lp = lp)
    (hlq : extendedDualAction d (selPhi D.L q) lq = lq)
    (hmp : extendedAction d (selPhi D.L p) mp = mp)
    (hmq : extendedAction d (selPhi D.L q) mq = mq) :
    let H := Subgroup.closure (insert (selPhi D.L q)
      ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)))
    let ψ : Gal(D.L/D.F) → ZMod 2 := fun h =>
      lq (sectionExtended d p mp h) + sectionExtendedDual d p lp h mq
    IsLocallyConstant ψ ∧ (∀ g ∈ H, ∀ h ∈ H, ψ (g * h) = ψ g + ψ h) ∧
      (∀ k, ψ (k * selTau D.L p * k⁻¹) =
        lq (extendedAction d k mp) + lp (extendedAction d k⁻¹ mq)) ∧
      ∀ r : PrimeIdeal D.F, ((2 : 𝓞 D.F) ∉ r.asIdeal ∧ r ∉ enlargedSet D) → r ≠ p →
        ∀ P : Ideal (𝓞 D.L), P.IsPrime → P.LiesOver r.asIdeal →
          ∀ g ∈ P.inertia Gal(D.L/D.F), ψ g = 0 := by
  intro H ψ
  have hsd := sectionData_spec hsec d
  have hsM : IsSectionFamily D (extendedAction d) (sectionExtended d) := hsd.2.2.1
  have hsD : IsSectionFamily D (extendedDualAction d) (sectionExtendedDual d) := hsd.2.2.2.1
  let _ := extendedDistribMulAction d (column_crossed d)
  obtain ⟨u_lc, u_cr, u_τ, u_0⟩ := hsM p hp.1 hp.2 mp hmp
  obtain ⟨w_lc, w_cr, w_τ, w_0⟩ := hsD p hp.1 hp.2 lp hlp
  have hw := dual_section_crossed d _ w_cr
  have hHm : H ≤ MulAction.stabilizer Gal(D.L/D.F) mq := by
    refine (Subgroup.closure_le _).mpr fun g hg => ?_
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact hmq
    · exact extendedAction_of_fixing d g hg mq
  let _ := contragredient Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod 2)
  have hHl : H ≤ MulAction.stabilizer Gal(D.L/D.F) lq := by
    refine (Subgroup.closure_le _).mpr fun g hg => ?_
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    refine AddMonoidHom.ext fun x => ?_
    change lq (extendedAction d g⁻¹ x) = lq x
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · rw [← extendedDualAction_apply, hlq]
    · rw [extendedAction_of_fixing d g⁻¹ (inv_mem hg) x]
  have hl : ∀ g ∈ H, ∀ x, lq (g • x) = lq x := by
    intro g hg x
    have h := congrArg (fun f : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2 => f x)
      (MulAction.mem_stabilizer_iff.mp (hHl (inv_mem hg)))
    change lq ((g⁻¹)⁻¹ • x) = lq x at h
    rwa [inv_inv] at h
  have hτ : ∀ x : Residue D d.lattice 1 × ZMod 2, selTau D.L p • x = x := fun x =>
    extendedAction_inertia d p (not_mem_S_of_not_mem_enlargedSet hbig p hp.2) _
      (selTau_spec p hp.1).1 x
  refine ⟨u_lc.comp₂ (w_lc.comp fun f => f mq) (fun a b => lq a + b), ?_, ?_, ?_⟩
  · intro g hg h _
    exact row_additive (sectionExtended d p mp) (sectionExtendedDual d p lp) u_cr hw H lq mq
      (fun k hk => MulAction.mem_stabilizer_iff.mp (hHm hk)) hl g h hg
  · intro k
    have h := row_conj (sectionExtended d p mp) (sectionExtendedDual d p lp) u_cr hw
      (selTau D.L p) hτ lq mq k
    rw [u_τ, w_τ] at h
    exact h
  · intro r hr hrp P hP hlies g hg
    obtain ⟨k, g', hg', rfl⟩ := inertia_conj_primeAbove r P hP hlies g hg
    exact row_conj_zero (sectionExtended d p mp) (sectionExtendedDual d p lp) u_cr hw
      ((primeAbove D.L r).inertia Gal(D.L/D.F))
      (fun g hg x => extendedAction_inertia d r (not_mem_S_of_not_mem_enlargedSet hbig r hr.2)
        g hg x)
      (fun g hg => u_0 r hr.2 hrp g hg) (fun g hg => w_0 r hr.2 hrp g hg) lq mq k g' hg'

end B0198.Moment.Means
