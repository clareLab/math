module

public import B0199.Moment.Cube.TableAgreement
public import B0199.Moment.Cube.SectionActions
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment

variable {D : Datum}

theorem fixingSubgroup_fixedField_le {X : Set Gal(D.L/D.F)} {K : Subgroup Gal(D.L/D.F)}
    (hK : IsClosed (K : Set Gal(D.L/D.F))) (hX : X ⊆ K) :
    (IntermediateField.fixedField (Subgroup.closure X)).fixingSubgroup ≤ K := by
  have : IsGalois D.F D.L := {}
  have h1 : IntermediateField.fixedField K ≤ IntermediateField.fixedField (Subgroup.closure X) :=
    IntermediateField.fixedField_le ((Subgroup.closure_le K).mpr hX)
  exact (IntermediateField.fixingSubgroup_le h1).trans
    (InfiniteGalois.fixingSubgroup_fixedField ⟨K, hK⟩).le

theorem extended_vanish_Kprime (hL : Main.LowLatticesSpec) (hcols : Main.LowColumnsSpec)
    (d : LowDatum D) (m : ℕ) (z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (hz : IsLocallyConstant z) (hc : ∀ g h, z (g * h) = z g + extendedAction d g (z h))
    (hu : ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
      ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0) :
    ∀ g ∈ (Kprime d m).fixingSubgroup, z g = 0 := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hA := extended_isGaloisAction (d := d) hstab
  have h1 : z 1 = 0 := by
    have e := hc 1 1
    rw [mul_one, hA.one] at e
    exact left_eq_add.mp e
  let K : Subgroup Gal(D.L/D.F) :=
    { carrier := {g | z g = 0 ∧ ∀ v, extendedAction d g v = v}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, fun v => ?_⟩
        · rw [hc, ha.1, hb.1, hA.zero, add_zero]
        · rw [hA.mul, hb.2, ha.2]
      one_mem' := ⟨h1, hA.one⟩
      inv_mem' := fun {a} ha => by
        have hv : ∀ v, extendedAction d a⁻¹ v = v := fun v => by
          have e := hA.mul a a⁻¹ v
          rw [mul_inv_cancel, hA.one, ha.2] at e
          exact e.symm
        refine ⟨?_, hv⟩
        have e := hc a a⁻¹
        rw [mul_inv_cancel, h1, ha.1, zero_add, ha.2] at e
        exact e.symm }
  have hK : IsClosed (K : Set Gal(D.L/D.F)) := by
    have e : (K : Set Gal(D.L/D.F)) =
        {g | z g = 0} ∩ ⋂ v, {g | extendedAction d g v = v} := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [e]
    exact (hz.isClosed_fiber 0).inter (isClosed_iInter fun v => (hA.cont v).isClosed_fiber v)
  have hX := fixingSubgroup_fixedField_le (D := D) hK (X := {g | g ∈ (K1 d).fixingSubgroup ∧
      (∀ x : Residue D d.lattice (m + 3), residueAct D d.lattice (m + 3) g x = x) ∧
      ∀ z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p, IsLocallyConstant z →
        (∀ g h, z (g * h) = z g + extendedAction d g (z h)) →
        (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
          ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0) → z g = 0}) (by
    rintro g ⟨hg1, -, hg3⟩
    refine ⟨hg3 z hz hc hu, fun v => ?_⟩
    have hres := fixingSubgroup_le_of_le (residualField_le_K1 d) hg1
    have hcol := column_vanish hcols d g hres
    rw [fixingSubgroup_residualField hstab] at hres
    obtain ⟨v1, v2⟩ := v
    simp only [extendedAction, hres.1 v1, hcol, smul_zero, sub_zero])
  intro g hg
  exact (hX hg).1

theorem residue_vanish_Kprime (hL : Main.LowLatticesSpec) (hcols : Main.LowColumnsSpec)
    (d : LowDatum D) (m : ℕ) (θ : Gal(D.L/D.F) → Residue D d.lattice 1)
    (hθ : IsLocallyConstant θ) (hc : ∀ g h, θ (g * h) = θ g + residueAct D d.lattice 1 g (θ h))
    (hu : ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
      ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), θ h = 0) :
    ∀ g ∈ (Kprime d m).fixingSubgroup, θ g = 0 := by
  intro g hg
  have h := extended_vanish_Kprime hL hcols d m (fun g => (θ g, 0))
    (hθ.comp fun a => (a, (0 : ZMod D.p)))
    (fun g h => by
      simp only [extendedAction, ZMod.val_zero, zero_smul, sub_zero, Prod.mk_add_mk, add_zero]
      rw [hc])
    (fun q hq h hh => by rw [hu q hq h hh]; rfl) g hg
  exact congrArg Prod.fst h

theorem residue_vanish_split (hL : Main.LowLatticesSpec) (hcols : Main.LowColumnsSpec)
    (d : LowDatum D) {m : ℕ} (θ : Gal(D.L/D.F) → Residue D d.lattice 1)
    (hθ : IsLocallyConstant θ) (hc : ∀ g h, θ (g * h) = θ g + residueAct D d.lattice 1 g (θ h))
    (hu : ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
      ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), θ h = 0)
    {q : PrimeIdeal D.F} (hq : IsSplitIn (Kprime d m) q) :
    ∀ g ∈ decomposition D.L (.inl q), θ g = 0 := fun g hg =>
  residue_vanish_Kprime hL hcols d m θ hθ hc hu g (hq g hg)

end B0199.Moment.Cube
