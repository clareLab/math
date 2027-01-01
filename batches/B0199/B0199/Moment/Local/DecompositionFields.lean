module

public import B0199.Moment.Local.SectionCochains
public import B0199.Moment.Local.InertiaCocycles
public import B0199.Moment.Main.LowColumns
public import B0199.Moment.Main.FormScale
public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius
import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter
open Polynomial
open scoped Pointwise

variable {D : Datum}

theorem zeta_primitive (D : Datum) : IsPrimitiveRoot (zetaL D : D.L) D.p :=
  IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)

theorem residueAct_mul_apply (T : Set (SpaceP D.p D.n)) (k : ℕ) (g h : Gal(D.L/D.F))
    (x : Residue D T k) :
    residueAct D T k (g * h) x = residueAct D T k g (residueAct D T k h x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [residueAct_toResidue, residueAct_toResidue, residueAct_toResidue]
  congr 1
  exact Subtype.ext (show D.ρ (g * h) (y : SpaceP D.p D.n) = D.ρ g (D.ρ h y) by rw [map_mul]; rfl)

theorem residueAct_one_apply (T : Set (SpaceP D.p D.n)) (k : ℕ) (x : Residue D T k) :
    residueAct D T k 1 x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [residueAct_toResidue]
  congr 1
  exact Subtype.ext (show D.ρ 1 (y : SpaceP D.p D.n) = y by rw [map_one]; rfl)

theorem residueAct_inv_apply (T : Set (SpaceP D.p D.n)) (k : ℕ) (g : Gal(D.L/D.F))
    (x : Residue D T k) : residueAct D T k g (residueAct D T k g⁻¹ x) = x := by
  rw [← residueAct_mul_apply, mul_inv_cancel, residueAct_one_apply]

theorem inv_apply_of_apply {g : Gal(D.L/D.F)} {x : D.L} (h : g x = x) : g⁻¹ x = x := by
  calc g⁻¹ x = g⁻¹ (g x) := by rw [h]
    _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

def residualGroup (T : Set (SpaceP D.p D.n)) : Subgroup Gal(D.L/D.F) where
  carrier := {g | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
    g (zetaL D : D.L) = zetaL D}
  mul_mem' := fun {g h} hg hh =>
    ⟨fun x => by rw [residueAct_mul_apply, hh.1, hg.1], by rw [AlgEquiv.mul_apply, hh.2, hg.2]⟩
  one_mem' := ⟨fun x => residueAct_one_apply T 1 x, rfl⟩
  inv_mem' := fun {g} hg => ⟨fun x => by
      have e := hg.1 (residueAct D T 1 g⁻¹ x)
      rw [residueAct_inv_apply] at e
      exact e.symm, inv_apply_of_apply hg.2⟩

theorem residualField_eq (T : Set (SpaceP D.p D.n)) :
    residualField D T = IntermediateField.fixedField (residualGroup T) := by
  change IntermediateField.fixedField (Subgroup.closure (residualGroup T : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem residualGroup_isOpen {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen (residualGroup T : Set Gal(D.L/D.F)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [eventually_residueAct_eq hT 1, eventually_fixes_zeta (D := D)] with g hg hgz
  exact ⟨hg, hgz⟩

theorem fixingSubgroup_fixedField_of_isOpen {H : Subgroup Gal(D.L/D.F)}
    (hH : IsOpen (H : Set Gal(D.L/D.F))) : (IntermediateField.fixedField H).fixingSubgroup = H := by
  have : IsGalois D.F D.L := {}
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen _ hH⟩

theorem finiteDimensional_of_isOpen {H : Subgroup Gal(D.L/D.F)}
    (hH : IsOpen (H : Set Gal(D.L/D.F))) :
    FiniteDimensional D.F (IntermediateField.fixedField H) := by
  have : IsGalois D.F D.L := {}
  exact (InfiniteGalois.isOpen_iff_finite _).mp
    (by rw [fixingSubgroup_fixedField_of_isOpen hH]; exact hH)

theorem mem_residualGroup {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    {g : Gal(D.L/D.F)} (hg : g ∈ (residualField D T).fixingSubgroup) : g ∈ residualGroup T := by
  rw [residualField_eq, fixingSubgroup_fixedField_of_isOpen (residualGroup_isOpen hT)] at hg
  exact hg

theorem residualGroup_le (T : Set (SpaceP D.p D.n)) :
    residualGroup T ≤ (residualField D T).fixingSubgroup := by
  rw [residualField_eq]
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl

theorem inertia_le_residual {q : PrimeIdeal D.F} (hq : q ∉ D.S) (hp : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (T : Set (SpaceP D.p D.n)) (Q : Ideal (𝓞 D.L)) (pr : Q.IsPrime) (lies : Q.LiesOver q.asIdeal) :
    Q.inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  intro g hg
  have hρ : D.ρ g = 1 := D.unram q hq Q pr lies g hg
  refine residualGroup_le T ⟨fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := exists_toResidue T 1 x
    rw [residueAct_toResidue]
    congr 1
    exact Subtype.ext (show D.ρ g (y : SpaceP D.p D.n) = y by rw [hρ]; rfl)
  · exact inertia_fixes_roots_of_unity q Q pr lies hp _ (zeta_primitive D).pow_eq_one g hg

def residualDecomposition (d : LowDatum D) (q : PrimeIdeal D.F) : Subgroup Gal(D.L/D.F) :=
  Subgroup.closure (insert (selPhi D q)
    ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)))

def decompositionField (d : LowDatum D) (q : PrimeIdeal D.F) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (residualDecomposition d q)

theorem residual_le_decomposition (d : LowDatum D) (q : PrimeIdeal D.F) :
    (residualField D d.lattice).fixingSubgroup ≤ residualDecomposition d q :=
  fun _ hg => Subgroup.subset_closure (Set.mem_insert_of_mem _ hg)

theorem residualDecomposition_isOpen (d : LowDatum D) (q : PrimeIdeal D.F) :
    IsOpen (residualDecomposition d q : Set Gal(D.L/D.F)) :=
  Subgroup.isOpen_mono (residual_le_decomposition d q)
    (isOpen_fixingSubgroup_residualField (lattice_stable d))

theorem fixingSubgroup_decompositionField (d : LowDatum D) (q : PrimeIdeal D.F) :
    (decompositionField d q).fixingSubgroup = residualDecomposition d q :=
  fixingSubgroup_fixedField_of_isOpen (residualDecomposition_isOpen d q)

instance (d : LowDatum D) (q : PrimeIdeal D.F) : FiniteDimensional D.F (decompositionField d q) :=
  finiteDimensional_of_isOpen (residualDecomposition_isOpen d q)

instance (d : LowDatum D) (q : PrimeIdeal D.F) : NumberField (decompositionField d q) :=
  NumberField.of_module_finite D.F _

instance (d : LowDatum D) (q : PrimeIdeal D.F) :
    Finite (Gal(D.L/D.F) ⧸ (decompositionField d q).fixingSubgroup) :=
  Subgroup.quotient_finite_of_isOpen _ (decompositionField d q).fixingSubgroup_isOpen

theorem decompositionField_le (d : LowDatum D) (q : PrimeIdeal D.F) :
    decompositionField d q ≤ residualField D d.lattice := by
  have : IsGalois D.F D.L := {}
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup (residualField D d.lattice)]
  exact (IntermediateField.mem_fixedField_iff _ x).mpr fun g hg =>
    (IntermediateField.mem_fixedField_iff _ x).mp hx g (residual_le_decomposition d q hg)

theorem decompositionField_mem_classFields (d : LowDatum D) (q : PrimeIdeal D.F) :
    decompositionField d q ∈ classFields D :=
  ⟨d.lattice, d.1.1.2, decompositionField_le d q⟩

theorem stabilizer_le_decomposition (d : LowDatum D) {q : PrimeIdeal D.F} (hq : q ∉ D.S)
    (hp : (D.p : 𝓞 D.F) ∉ q.asIdeal) :
    MulAction.stabilizer Gal(D.L/D.F) (primeAbove D.L q) ≤
      (decompositionField d q).fixingSubgroup := by
  rw [fixingSubgroup_decompositionField]
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  intro g hg
  obtain ⟨s, hs, t, ht, rfl⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q
    _ over.1 over.2 (selPhi D q) (selPhi_spec D q).1 g).mp hg
  refine mul_mem (residual_le_decomposition d q
    (inertia_le_residual hq hp d.lattice _ over.1 over.2 hs)) ?_
  refine Subgroup.topologicalClosure_minimal _ ?_
    (Subgroup.isClosed_of_isOpen _ (residualDecomposition_isOpen d q)) ht
  exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _))

theorem pow_absNorm_eq {q : PrimeIdeal D.F} (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) :
    (zetaL D : D.L) ^ Nat.card (𝓞 D.F ⧸ q.asIdeal) = zetaL D := by
  have hζ := (zeta_primitive D).pow_eq_one
  rw [card_eq_absNorm, ← Nat.mod_add_div (Ideal.absNorm q.asIdeal) D.p, pow_add, pow_mul,
    hζ, one_pow, mul_one, hN, Nat.one_mod_eq_one.mpr D.prime.out.ne_one, pow_one]

theorem zeta_fixed (d : LowDatum D) {q : PrimeIdeal D.F} (hp : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) :
    ∀ g ∈ (decompositionField d q).fixingSubgroup, g (zetaL D : D.L) = zetaL D := by
  intro g hg
  rw [fixingSubgroup_decompositionField] at hg
  induction hg using Subgroup.closure_induction with
  | mem h hh =>
    rcases hh with rfl | hh
    · have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
      rw [frobenius_root_of_unity q _ over.2 hp _ (selPhi_spec D q).1 _
        (zeta_primitive D).pow_eq_one]
      exact pow_absNorm_eq hN
    · exact (mem_residualGroup (lattice_stable d) hh).2
  | one => rfl
  | mul a b _ _ ha hb => rw [AlgEquiv.mul_apply, hb, ha]
  | inv a _ ha => exact inv_apply_of_apply ha

theorem residue_nsmul_eq_zero (T : Set (SpaceP D.p D.n)) (x : Residue D T 1) : D.p • x = 0 := by
  obtain ⟨h, hh⟩ := cyclotomic_shift_eq D
  have h0 : h.eval 0 = 1 := by
    have e := congrArg (Polynomial.eval 0) hh
    rw [eval_comp, eval_add, eval_X, eval_one, zero_add, eval_one_cyclotomic_prime, eval_add,
      eval_pow, eval_X, zero_pow (Nat.sub_ne_zero_of_lt D.prime.out.one_lt), zero_add, eval_mul,
      eval_C] at e
    have hp0 : (D.p : ℤ) ≠ 0 := by exact_mod_cast D.prime.out.ne_zero
    exact (mul_eq_left₀ hp0).mp e.symm
  have hdiv : h = C 1 + X * h.divX := by
    conv_lhs => rw [← X_mul_divX_add h]
    rw [coeff_zero_eq_eval_zero, h0, add_comm]
  have hZ : aeval (lam D) (X + 1 : ℤ[X]) = D.Z := by simp [lam]
  have e := congrArg (aeval (lam D)) hh
  rw [aeval_comp, hZ, aeval_cyclotomic_Z, map_add, map_pow, aeval_X, map_mul, aeval_C,
    map_natCast, hdiv, map_add, map_mul, aeval_X, aeval_C, map_one] at e
  obtain ⟨y, rfl⟩ := exists_toResidue T 1 x
  change D.p • (Submodule.mkQ (lamLat D T 1) y) = 0
  rw [← map_nsmul, Submodule.mkQ_apply]
  change toResidue T 1 (D.p • y) = 0
  rw [toResidue_eq_zero_iff]
  set N := aeval (lam D) h.divX
  set a := (lam D ^ (D.p - 2)) (y : SpaceP D.p D.n)
  set b := N (y : SpaceP D.p D.n)
  have hzL : -a - D.p • b ∈ Lat D T := sub_mem (neg_mem (lat_lam_pow D T _ _ y.2))
    (nsmul_mem (lat_aeval_lam D h.divX T _ y.2) _)
  have hp1 : D.p - 1 = (D.p - 2) + 1 := by have := D.prime.out.two_le; omega
  have e' := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (y : SpaceP D.p D.n)) e
  simp only [LinearMap.zero_apply, LinearMap.add_apply, mul_apply_eq_comp,
    natCast_apply_eq_smul, one_apply_eq_self] at e'
  rw [hp1, pow_succ', mul_apply_eq_comp, smul_add] at e'
  refine ⟨-a - D.p • b, hzL, ?_⟩
  change (lam D ^ 1) (-a - D.p • b) = D.p • (y : SpaceP D.p D.n)
  rw [pow_one, map_sub, map_neg, map_nsmul]
  have e4 := e'.symm
  rw [add_left_comm] at e4
  rw [eq_neg_of_add_eq_zero_left e4, neg_add, sub_eq_add_neg]

end B0199.Moment.Local
