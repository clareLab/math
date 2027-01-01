module

public import B0199.Moment.Cube.ResidueTorsion
public import B0199.Moment.Cube.StableLattice
public import B0199.Moment.Cube.RepresentativeInertia
public import B0199.Moment.Conditions
public import B0199.Moment.Arith.EnlargedConditions
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology

variable (D : Datum) (T : Set (SpaceP D.p D.n))

theorem unitBall_eq : {x : SpaceP D.p D.n | ∀ i, ‖x i‖ ≤ 1} =
    Set.univ.pi fun _ => Metric.closedBall (0 : ℚ_[D.p]) 1 := by
  ext x
  simp [Set.mem_pi]

theorem isOpen_unitBall : IsOpen {x : SpaceP D.p D.n | ∀ i, ‖x i‖ ≤ 1} := by
  rw [unitBall_eq]
  exact isOpen_set_pi Set.finite_univ fun _ _ =>
    IsUltrametricDist.isOpen_closedBall (0 : ℚ_[D.p]) one_ne_zero

theorem isCompact_unitBall : IsCompact {x : SpaceP D.p D.n | ∀ i, ‖x i‖ ≤ 1} := by
  rw [unitBall_eq]
  exact isCompact_univ_pi fun _ => isCompact_closedBall 0 1

def lamSub (k : ℕ) : Submodule ℤ_[D.p] (SpaceP D.p D.n) :=
  (lamLat D T k).map (Lat D T).subtype

theorem pow_nsmul_mem_lamLat (k : ℕ) (y : Lat D T) : D.p ^ k • y ∈ lamLat D T k := by
  induction k generalizing y with
  | zero => exact ⟨y, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := nsmul_mem_lamLat D T y
    obtain ⟨u, hu⟩ := ih w
    refine ⟨u, ?_⟩
    have hw' : latLam D T w = D.p • y := by simpa using hw
    rw [pow_succ' (latLam D T), mul_apply_eq_comp, hu, map_nsmul, hw', ← mul_smul, ← pow_succ]

variable {D T}

theorem mem_lamSub_iff {k : ℕ} (z : Lat D T) :
    (z : SpaceP D.p D.n) ∈ lamSub D T k ↔ z ∈ lamLat D T k := by
  constructor
  · rintro ⟨w, hw, e⟩
    rwa [Subtype.ext e] at hw
  · intro h
    exact ⟨z, h, rfl⟩

theorem isOpen_lat (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen (Lat D T : Set (SpaceP D.p D.n)) := by
  rw [lat_eq_of_stable D T hT]
  obtain ⟨⟨M, rfl⟩, -, -⟩ := hT
  simpa using M.toContinuousLinearEquiv.isOpenMap _ (isOpen_unitBall D)

theorem isCompact_lat (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsCompact (Lat D T : Set (SpaceP D.p D.n)) := by
  rw [lat_eq_of_stable D T hT]
  obtain ⟨⟨M, rfl⟩, -, -⟩ := hT
  exact (isCompact_unitBall D).image M.toLinearMap.continuous_of_finiteDimensional

theorem isOpen_lamSub (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    IsOpen (lamSub D T k : Set (SpaceP D.p D.n)) := by
  have hp : ((D.p ^ k : ℕ) : ℚ_[D.p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : D.p.Prime).ne_zero)
  have ho : IsOpen ((fun x : SpaceP D.p D.n => ((D.p ^ k : ℕ) : ℚ_[D.p]) • x) ''
      (Lat D T : Set _)) :=
    (Homeomorph.smulOfNeZero _ hp).isOpenMap _ (isOpen_lat hT)
  refine AddSubgroup.isOpen_of_mem_nhds (lamSub D T k).toAddSubgroup (g := 0) ?_
  refine Filter.mem_of_superset (ho.mem_nhds ⟨0, zero_mem _, smul_zero _⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨D.p ^ k • ⟨y, hy⟩, pow_nsmul_mem_lamLat D T k ⟨y, hy⟩, ?_⟩
  rw [Submodule.subtype_apply, Submodule.coe_smul_of_tower]
  exact (Nat.cast_smul_eq_nsmul ℚ_[D.p] (D.p ^ k) y).symm

theorem residue_finite (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    Finite (Residue D T k) := by
  have : CompactSpace (Lat D T) := isCompact_iff_compactSpace.mp (isCompact_lat hT)
  have ho : IsOpen ((lamLat D T k).toAddSubgroup : Set (Lat D T)) := by
    have e : ((lamLat D T k).toAddSubgroup : Set (Lat D T)) =
        Subtype.val ⁻¹' (lamSub D T k : Set (SpaceP D.p D.n)) := by
      ext z
      exact (mem_lamSub_iff z).symm
    rw [e]
    exact (isOpen_lamSub hT k).preimage continuous_subtype_val
  have : Finite (Lat D T ⧸ (lamLat D T k).toAddSubgroup) :=
    AddSubgroup.quotient_finite_of_isOpen _ ho
  refine Finite.of_surjective (QuotientAddGroup.lift (lamLat D T k).toAddSubgroup
    (lamLat D T k).mkQ.toAddMonoidHom fun y hy => ?_) ?_
  · exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨QuotientAddGroup.mk y, rfl⟩

theorem residue_one_finite (hT : IsStableLatticeP D.p D.ρ D.Z T) : Finite (Residue D T 1) :=
  residue_finite hT 1

theorem residue_pow_nsmul_eq_zero (k : ℕ) (x : Residue D T k) : D.p ^ k • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact pow_nsmul_mem_lamLat D T k y

variable (T)

theorem residueAct_mk (g : Gal(D.L/D.F)) (y : Lat D T) :
    residueAct D T 1 g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (latEnd D T (D.ρ g) (lat_rho D T g) y) :=
  rfl

theorem residueAct_one (x : Residue D T 1) : residueAct D T 1 1 x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueAct_mk]
  congr 1
  apply Subtype.ext
  change D.ρ 1 (y : SpaceP D.p D.n) = y
  rw [map_one]
  rfl

theorem residueAct_mul (g h : Gal(D.L/D.F)) (x : Residue D T 1) :
    residueAct D T 1 (g * h) x = residueAct D T 1 g (residueAct D T 1 h x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueAct_mk, residueAct_mk, residueAct_mk]
  congr 1
  apply Subtype.ext
  change D.ρ (g * h) (y : SpaceP D.p D.n) = D.ρ g (D.ρ h y)
  rw [map_mul]
  rfl

theorem residueAct_eq_self {g : Gal(D.L/D.F)} (hg : D.ρ g = 1) (x : Residue D T 1) :
    residueAct D T 1 g x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueAct_mk]
  congr 1
  apply Subtype.ext
  change D.ρ g (y : SpaceP D.p D.n) = y
  rw [hg]
  rfl

abbrev residueAction : DistribMulAction Gal(D.L/D.F) (Residue D T 1) where
  smul g x := residueAct D T 1 g x
  one_smul x := residueAct_one T x
  mul_smul g h x := residueAct_mul T g h x
  smul_zero g := map_zero (residueAct D T 1 g)
  smul_add g := map_add (residueAct D T 1 g)

variable {T}

theorem isOpen_setOf_residueAct_eq (hT : IsStableLatticeP D.p D.ρ D.Z T) (x : Residue D T 1) :
    IsOpen {g : Gal(D.L/D.F) | residueAct D T 1 g x = x} := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : {g : Gal(D.L/D.F) | residueAct D T 1 g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk y} =
      (fun g => D.ρ g (y : SpaceP D.p D.n) - y) ⁻¹' (lamSub D T 1 : Set (SpaceP D.p D.n)) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    rw [residueAct_mk, Submodule.Quotient.eq, ← mem_lamSub_iff]
    rfl
  rw [e]
  exact (isOpen_lamSub hT 1).preimage
    ((D.cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const)

theorem tame_vanish_inertia (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (D : Datum) (d : LowDatum D) (q : PrimeIdeal D.F)
    (hq : q ∉ enlargedSet D) (w : Gal(D.L/D.F) → Residue D d.lattice 1)
    (hw : IsLocallyConstant w)
    (hc : ∀ g h, w (g * h) = w g + residueAct D d.lattice 1 g (w h))
    (h0 : w (selTau D q) = 0) : ∀ g ∈ inertiaAt D q, w g = 0 := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq ((hS D).2.1 q h)
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  let _ := residueAction d.lattice
  have := residue_one_finite hstab
  exact ((hT D q hpq).2.2.2 (Residue D d.lattice 1)
    (fun x => ⟨1, by rw [pow_one]; exact residue_one_nsmul_eq_zero D d.lattice x⟩)
    (fun x => isOpen_setOf_residueAct_eq hstab x)
    (fun g hg => ⟨0, fun x => by
      rw [pow_zero, pow_one]
      exact residueAct_eq_self d.lattice (rho_inertia hqS hg) x⟩) w hw hc h0).1

end B0199.Moment.Cube
