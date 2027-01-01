module

public import B0199.Moment.Main.LowColumns
public import B0199.Moment.Main.NormalisedTame
public import B0199.Moment.Main.TameGenerator
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem isGalois_closure (D : Datum) : IsGalois D.F D.L := {}

theorem fixedField_open_normal (N : Subgroup Gal(D.L/D.F)) (ho : IsOpen (N : Set Gal(D.L/D.F)))
    (hn : N.Normal) :
    (IntermediateField.fixedField N).fixingSubgroup = N ∧
      FiniteDimensional D.F (IntermediateField.fixedField N) ∧
      IsGalois D.F (IntermediateField.fixedField N) := by
  have := isGalois_closure D
  have he : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen ho⟩
  refine ⟨he, (InfiniteGalois.isOpen_iff_finite _).mp (by rw [he]; exact ho), ?_⟩
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  rw [he]
  exact hn

theorem zeta_pow_p : ((zetaL D : D.L)) ^ D.p = 1 := by
  rw [← Units.val_pow_eq_pow_val, (zetaL_spec D).pow_eq_one, Units.val_one]

theorem isPrimitiveRoot_zeta : IsPrimitiveRoot (zetaL D : D.L) D.p :=
  IsPrimitiveRoot.coe_units_iff.2 (zetaL_spec D)

theorem fixes_root_of_fixes_zeta {g : Gal(D.L/D.F)} (hg : g (zetaL D : D.L) = zetaL D)
    {x : D.L} (hx : x ^ D.p = 1) : g x = x := by
  obtain ⟨i, -, rfl⟩ := isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one hx
  rw [map_pow, hg]

theorem residueAct_one (T : Set (SpaceP D.p D.n)) (k : ℕ) (x : Residue D T k) :
    residueAct D T k 1 x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [residueAct_toResidue]
  exact congrArg (toResidue T k) (Subtype.ext (by simp))

theorem residueAct_mul (T : Set (SpaceP D.p D.n)) (k : ℕ) (g h : Gal(D.L/D.F))
    (x : Residue D T k) :
    residueAct D T k (g * h) x = residueAct D T k g (residueAct D T k h x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [residueAct_toResidue, residueAct_toResidue, residueAct_toResidue]
  exact congrArg (toResidue T k) (Subtype.ext (by simp [map_mul]))

def residualKernel (T : Set (SpaceP D.p D.n)) : Subgroup Gal(D.L/D.F) where
  carrier := {g | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
    g (zetaL D : D.L) = zetaL D}
  one_mem' := ⟨fun x => residueAct_one T 1 x, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun x => by rw [residueAct_mul, hb, ha], ?_⟩
    show a (b (zetaL D : D.L)) = _
    rw [hb', ha']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun x => ?_, ?_⟩
    · rw [← ha (residueAct D T 1 a⁻¹ x), ← residueAct_mul, mul_inv_cancel, residueAct_one]
    · calc a⁻¹ (zetaL D : D.L) = a⁻¹ (a (zetaL D : D.L)) := by rw [ha']
        _ = (zetaL D : D.L) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem mem_residualKernel {T : Set (SpaceP D.p D.n)} {g : Gal(D.L/D.F)} :
    g ∈ residualKernel T ↔ (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
      g (zetaL D : D.L) = zetaL D := Iff.rfl

theorem residualKernel_normal (T : Set (SpaceP D.p D.n)) : (residualKernel T).Normal := by
  constructor
  rintro n ⟨hn, hn'⟩ g
  refine ⟨fun x => ?_, ?_⟩
  · rw [residueAct_mul, residueAct_mul, hn, ← residueAct_mul, mul_inv_cancel, residueAct_one]
  · have h1 : (g⁻¹ (zetaL D : D.L)) ^ D.p = 1 := by rw [← map_pow, zeta_pow_p, map_one]
    show g (n (g⁻¹ (zetaL D : D.L))) = _
    rw [fixes_root_of_fixes_zeta hn' h1, ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]

theorem isOpen_residualKernel {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen (residualKernel T : Set Gal(D.L/D.F)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [eventually_residueAct_eq hT 1, eventually_fixes_zeta] with g hg hgz
  exact ⟨hg, hgz⟩

theorem residualField_eq (T : Set (SpaceP D.p D.n)) :
    residualField D T = IntermediateField.fixedField (residualKernel T) := by
  show IntermediateField.fixedField (Subgroup.closure (residualKernel T : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem residualField_spec {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    (residualField D T).fixingSubgroup = residualKernel T ∧
      FiniteDimensional D.F (residualField D T) ∧ IsGalois D.F (residualField D T) := by
  rw [residualField_eq]
  exact fixedField_open_normal _ (isOpen_residualKernel hT) (residualKernel_normal T)

theorem roots_mem_residualField (T : Set (SpaceP D.p D.n)) {x : D.L} (hx : x ^ D.p = 1) :
    x ∈ residualField D T := by
  rw [residualField_eq]
  exact (IntermediateField.mem_fixedField_iff _ x).2 fun g hg =>
    fixes_root_of_fixes_zeta hg.2 hx

theorem notMem_of_notMem_S {q : PrimeIdeal D.F} (hq : q ∉ D.S) :
    (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq (D.above q h)

theorem inertia_mem_residualKernel (T : Set (SpaceP D.p D.n)) {q : PrimeIdeal D.F}
    (hq : q ∉ D.S) {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    g ∈ residualKernel T := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hρ : D.ρ g = 1 := D.unram q hq _ over.1 over.2 g hg
  refine ⟨fun x => ?_, inertia_fixes_root D.p q (notMem_of_notMem_S hq) g hg _ zeta_pow_p⟩
  obtain ⟨y, rfl⟩ := exists_toResidue T 1 x
  rw [residueAct_toResidue]
  exact congrArg (toResidue T 1) (Subtype.ext (by simp [hρ]))

theorem inertia_le_residualField {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    {q : PrimeIdeal D.F} (hq : q ∉ D.S) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  rw [(residualField_spec hT).1]
  exact fun g hg => inertia_mem_residualKernel T hq hg

end B0199.Moment
