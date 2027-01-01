module

public import B0199.Moment.Local.SectionData

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

variable {D : Datum}

abbrev distribOf {U : Type} [AddCommGroup U] (act : Gal(D.L/D.F) → U →+ U)
    (one : ∀ x, act 1 x = x) (mul : ∀ g h x, act (g * h) x = act g (act h x)) :
    DistribMulAction Gal(D.L/D.F) U where
  smul g x := act g x
  one_smul := one
  mul_smul := mul
  smul_zero g := map_zero (act g)
  smul_add g := map_add (act g)

theorem cyclotomicModP_mul (g h : Gal(D.L/D.F)) :
    cyclotomicModP D (g * h) = cyclotomicModP D g * cyclotomicModP D h := by
  have hζ := zeta_primitive D
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  have e : (zetaL D : D.L) ^ (cyclotomicModP D (g * h)).val =
      (zetaL D : D.L) ^ (cyclotomicModP D g * cyclotomicModP D h).val := by
    rw [← zeta_apply, AlgEquiv.mul_apply, zeta_apply D h, map_pow, zeta_apply D g, ← pow_mul,
      ZMod.val_mul]
    conv_lhs => rw [← Nat.mod_add_div ((cyclotomicModP D g).val * (cyclotomicModP D h).val) D.p,
      pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)

theorem cyclotomicModP_one : cyclotomicModP D 1 = 1 :=
  cyclotomicModP_eq_one D 1 rfl

section Residues

variable (T : Set (SpaceP D.p D.n))

def residueHom (g : Gal(D.L/D.F)) : Residue D T 1 →+ Residue D T 1 :=
  (residueAct D T 1 g).toAddMonoidHom

theorem dualAction_apply (g : Gal(D.L/D.F)) (l : Residue D T 1 →+ ZMod D.p) (s : Residue D T 1) :
    dualAction D T g l s = cyclotomicModP D g * l (residueAct D T 1 g⁻¹ s) := rfl

def dualHom (g : Gal(D.L/D.F)) : (Residue D T 1 →+ ZMod D.p) →+ (Residue D T 1 →+ ZMod D.p) :=
  AddMonoidHom.mk' (dualAction D T g) fun l l' => AddMonoidHom.ext fun s => by
    rw [AddMonoidHom.add_apply, dualAction_apply, dualAction_apply, dualAction_apply,
      AddMonoidHom.add_apply, mul_add]

theorem dualHom_one (l : Residue D T 1 →+ ZMod D.p) : dualHom T 1 l = l :=
  AddMonoidHom.ext fun s => by
    change dualAction D T 1 l s = l s
    rw [dualAction_apply, cyclotomicModP_one, inv_one, residueAct_one_apply, one_mul]

theorem dualHom_mul (g h : Gal(D.L/D.F)) (l : Residue D T 1 →+ ZMod D.p) :
    dualHom T (g * h) l = dualHom T g (dualHom T h l) :=
  AddMonoidHom.ext fun s => by
    change dualAction D T (g * h) l s = dualAction D T g (dualAction D T h l) s
    rw [dualAction_apply, dualAction_apply, dualAction_apply, cyclotomicModP_mul, mul_inv_rev,
      residueAct_mul_apply, mul_assoc]

end Residues

section Extended

variable (d : LowDatum D)

theorem column_one : d.column 1 = 0 := by
  have h := (column_isLowColumn d).2.1 1 1
  rw [mul_one, residueAct_one_apply] at h
  exact left_eq_add.mp h

theorem column_of_mem {g : Gal(D.L/D.F)} (hg : g ∈ (residualField D d.lattice).fixingSubgroup) :
    d.column g = 0 := by
  have h := (column_isLowColumn d).2.2 1 g hg
  rwa [one_mul, column_one] at h

theorem extendedAction_add (g : Gal(D.L/D.F)) (m m' : Residue D d.lattice 1 × ZMod D.p) :
    extendedAction d g (m + m') = extendedAction d g m + extendedAction d g m' := by
  unfold extendedAction
  refine Prod.ext ?_ rfl
  change residueAct D d.lattice 1 g (m.1 + m'.1) - (m.2 + m'.2).val • d.column g =
    (residueAct D d.lattice 1 g m.1 - m.2.val • d.column g) +
      (residueAct D d.lattice 1 g m'.1 - m'.2.val • d.column g)
  rw [map_add, val_nsmul_add (residue_nsmul_eq_zero _)]
  abel

theorem extendedAction_one (m : Residue D d.lattice 1 × ZMod D.p) : extendedAction d 1 m = m := by
  unfold extendedAction
  rw [residueAct_one_apply, column_one, nsmul_zero, sub_zero]

theorem extendedAction_mul (g h : Gal(D.L/D.F)) (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedAction d (g * h) m = extendedAction d g (extendedAction d h m) := by
  unfold extendedAction
  refine Prod.ext ?_ rfl
  change residueAct D d.lattice 1 (g * h) m.1 - m.2.val • d.column (g * h) =
    residueAct D d.lattice 1 g (residueAct D d.lattice 1 h m.1 - m.2.val • d.column h) -
      m.2.val • d.column g
  rw [(column_isLowColumn d).2.1 g h, residueAct_mul_apply, map_sub, map_nsmul, nsmul_add]
  abel

def extendedHom (g : Gal(D.L/D.F)) :
    (Residue D d.lattice 1 × ZMod D.p) →+ (Residue D d.lattice 1 × ZMod D.p) :=
  AddMonoidHom.mk' (extendedAction d g) (extendedAction_add d g)

theorem extendedDualAction_apply (g : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedDualAction d g l m = cyclotomicModP D g * l (extendedAction d g⁻¹ m) := by
  let l' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p :=
    AddMonoidHom.mk' (fun m => cyclotomicModP D g * l (extendedAction d g⁻¹ m)) fun m m' => by
      rw [extendedAction_add, map_add, mul_add]
  unfold extendedDualAction
  exact Classical.epsilon_spec (p := fun l' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p =>
    ∀ m, l' m = cyclotomicModP D g * l (extendedAction d g⁻¹ m)) ⟨l', fun m => rfl⟩ m

def extendedDualHom (g : Gal(D.L/D.F)) :
    (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) →+
      (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :=
  AddMonoidHom.mk' (extendedDualAction d g) fun l l' => AddMonoidHom.ext fun m => by
    rw [AddMonoidHom.add_apply, extendedDualAction_apply, extendedDualAction_apply,
      extendedDualAction_apply, AddMonoidHom.add_apply, mul_add]

theorem extendedDualHom_one (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    extendedDualHom d 1 l = l :=
  AddMonoidHom.ext fun m => by
    change extendedDualAction d 1 l m = l m
    rw [extendedDualAction_apply, cyclotomicModP_one, inv_one, extendedAction_one, one_mul]

theorem extendedDualHom_mul (g h : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    extendedDualHom d (g * h) l = extendedDualHom d g (extendedDualHom d h l) :=
  AddMonoidHom.ext fun m => by
    change extendedDualAction d (g * h) l m = extendedDualAction d g (extendedDualAction d h l) m
    rw [extendedDualAction_apply, extendedDualAction_apply, extendedDualAction_apply,
      cyclotomicModP_mul, mul_inv_rev, extendedAction_mul, mul_assoc]

end Extended

section Instances

variable (d : LowDatum D)

abbrev residueDistrib : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1) :=
  distribOf (residueHom d.lattice) (residueAct_one_apply d.lattice 1)
    (residueAct_mul_apply d.lattice 1)

abbrev dualDistrib : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 →+ ZMod D.p) :=
  distribOf (dualHom d.lattice) (dualHom_one d.lattice) (dualHom_mul d.lattice)

abbrev extendedDistrib : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod D.p) :=
  distribOf (extendedHom d) (extendedAction_one d) (extendedAction_mul d)

abbrev extendedDualDistrib :
    DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :=
  distribOf (extendedDualHom d) (extendedDualHom_one d) (extendedDualHom_mul d)

def sectionTuple : SectionData d :=
  (fun q => @sectionFamily D d _ _ (residueDistrib d) q,
    fun q => @sectionFamily D d _ _ (dualDistrib d) q,
    fun q => @sectionFamily D d _ _ (extendedDistrib d) q,
    fun q => @sectionFamily D d _ _ (extendedDualDistrib d) q,
    fun q => @sectionFamily D d (ZMod D.p) _ (trivialAction _ _) q)

end Instances

section Triviality

variable (d : LowDatum D) {g : Gal(D.L/D.F)}
  (hg : g ∈ (residualField D d.lattice).fixingSubgroup)

include hg

theorem residue_triv (x : Residue D d.lattice 1) : residueAct D d.lattice 1 g x = x :=
  (mem_residualGroup (lattice_stable d) hg).1 x

theorem cyclotomic_triv : cyclotomicModP D g = 1 :=
  cyclotomicModP_eq_one D g (mem_residualGroup (lattice_stable d) hg).2

theorem dual_triv (l : Residue D d.lattice 1 →+ ZMod D.p) : dualAction D d.lattice g l = l :=
  AddMonoidHom.ext fun s => by
    rw [dualAction_apply, cyclotomic_triv d hg,
      residue_triv d ((residualField D d.lattice).fixingSubgroup.inv_mem hg), one_mul]

theorem extended_triv (m : Residue D d.lattice 1 × ZMod D.p) : extendedAction d g m = m := by
  unfold extendedAction
  rw [residue_triv d hg, column_of_mem d hg, nsmul_zero, sub_zero]

theorem extendedDual_triv (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    extendedDualAction d g l = l :=
  AddMonoidHom.ext fun m => by
    rw [extendedDualAction_apply, cyclotomic_triv d hg,
      extended_triv d ((residualField D d.lattice).fixingSubgroup.inv_mem hg), one_mul]

end Triviality

theorem hom_nsmul_eq_zero {V : Type} [AddCommGroup V] (l : V →+ ZMod D.p) : D.p • l = 0 :=
  AddMonoidHom.ext fun s => by
    rw [AddMonoidHom.nsmul_apply, zmod_nsmul_eq_zero, AddMonoidHom.zero_apply]

theorem extended_nsmul_eq_zero (d : LowDatum D) (m : Residue D d.lattice 1 × ZMod D.p) :
    D.p • m = 0 :=
  Prod.ext (residue_nsmul_eq_zero _ _) (zmod_nsmul_eq_zero _)

theorem sectionTuple_spec (hS : IsEnlargedSet D (enlargedSet D)) (hsplit : SplitGeneratorP D)
    (d : LowDatum D) : IsSectionData d (sectionTuple d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact @isSectionFamily_of D hS hsplit d _ _ (residueDistrib d) (residue_nsmul_eq_zero _)
      fun g hg x => residue_triv d hg x
  · exact @isSectionFamily_of D hS hsplit d _ _ (dualDistrib d) hom_nsmul_eq_zero
      fun g hg l => dual_triv d hg l
  · exact @isSectionFamily_of D hS hsplit d _ _ (extendedDistrib d) (extended_nsmul_eq_zero d)
      fun g hg m => extended_triv d hg m
  · exact @isSectionFamily_of D hS hsplit d _ _ (extendedDualDistrib d) hom_nsmul_eq_zero
      fun g hg l => extendedDual_triv d hg l
  · exact @isSectionFamily_of D hS hsplit d (ZMod D.p) _ (trivialAction _ _) zmod_nsmul_eq_zero
      fun g hg x => rfl
  · intro q s g
    have e := @kummerSection_map D.F D.L _ _ _ D.p _ (decompositionField d q) _ (zetaL D : D.L)
      (sectionRoot d q) (sectionScale d q) _ _ _ (residueDistrib d) _ (extendedDistrib d)
      (AddMonoidHom.inl _ _) (fun g x => by
        change (residueAct D d.lattice 1 g x, (0 : ZMod D.p)) = extendedAction d g (x, 0)
        unfold extendedAction
        rw [ZMod.val_zero, zero_nsmul, sub_zero]) s g
    exact e.symm
  · intro q m g
    have e := @kummerSection_map D.F D.L _ _ _ D.p _ (decompositionField d q) _ (zetaL D : D.L)
      (sectionRoot d q) (sectionScale d q) _ _ _ (extendedDistrib d) _ (trivialAction _ _)
      (AddMonoidHom.snd _ _) (fun g x => rfl) m g
    exact e
  · intro q l g s
    let res : (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) →+
        (Residue D d.lattice 1 →+ ZMod D.p) :=
      AddMonoidHom.mk' (fun l => l.comp (AddMonoidHom.inl _ _)) fun l l' =>
        AddMonoidHom.add_comp _ _ _
    have e := @kummerSection_map D.F D.L _ _ _ D.p _ (decompositionField d q) _ (zetaL D : D.L)
      (sectionRoot d q) (sectionScale d q) _ _ _ (extendedDualDistrib d) _ (dualDistrib d)
      res (fun g l => AddMonoidHom.ext fun x => by
        change extendedDualAction d g l (x, 0) = dualAction D d.lattice g (l.comp _) x
        rw [extendedDualAction_apply, dualAction_apply]
        unfold extendedAction
        rw [ZMod.val_zero, zero_nsmul, sub_zero]
        rfl) l g
    exact DFunLike.congr_fun e s

theorem sectionFamilies_of_split (hS : Arith.EnlargedSetSpec) (hsplit : ∀ D, SplitGeneratorP D) :
    SectionFamiliesP := fun D d =>
  Classical.epsilon_spec (p := IsSectionData d)
    ⟨sectionTuple d, sectionTuple_spec (hS D) (hsplit D) d⟩

end B0199.Moment.Local
