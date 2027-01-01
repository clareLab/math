module

public import B0199.Moment.Arith.Lattices
public import B0199.Moment.Arith.TameRoots
public import B0199.Moment.Arith.EnlargedSet
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField IntermediateField
open Polynomial

theorem isLocallyConstant_pi {X ι : Type*} [TopologicalSpace X] [Finite ι] {W : ι → Type*}
    (f : ∀ i, X → W i) (hf : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x i => f i x := by
  intro s
  have e : (fun x i => f i x) ⁻¹' s = ⋃ w ∈ s, ⋂ i, f i ⁻¹' {w i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨_, hx, fun i => rfl⟩
    · rintro ⟨w, hw, hx⟩
      have e : (fun i => f i x) = w := funext hx
      rw [e]
      exact hw
  rw [e]
  exact isOpen_biUnion fun w _ => isOpen_iInter_of_finite fun i => (hf i).isOpen_fiber _

theorem eq_zero_of_eq_add_self {A : Type*} [AddCommGroup A] {x y : A} (h : x = x + y) :
    y = 0 := by
  calc y = (x + y) - x := by abel
    _ = x - x := by rw [← h]
    _ = 0 := sub_self x

section Kernel

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem kernel_field_pGroup (p : ℕ) [Fact p.Prime] (K : IntermediateField F L)
    [FiniteDimensional F K] (hK : K.fixingSubgroup.Normal) {W : Type} [AddCommGroup W]
    [Finite W] (hW : ∀ w : W, p • w = 0) (c : Gal(L/F) → W) (hc : IsLocallyConstant c)
    (add : ∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, c (g * h) = c g + c h)
    (conj : ∀ g ∈ K.fixingSubgroup, c g = 0 → ∀ a, c (a * g * a⁻¹) = 0) :
    ∃ E : IntermediateField F L, K ≤ E ∧ FiniteDimensional F E ∧ IsGalois F E ∧
      (∀ g, g ∈ E.fixingSubgroup ↔ g ∈ K.fixingSubgroup ∧ c g = 0) ∧
      ∃ r : ℕ, p ^ r ≤ Nat.card W ∧ Module.finrank F E = p ^ r * Module.finrank F K := by
  classical
  set H := K.fixingSubgroup with hH
  have one : c 1 = 0 := by
    have e := add 1 H.one_mem 1 H.one_mem
    rwa [one_mul, left_eq_add] at e
  let J : Subgroup Gal(L/F) :=
    { carrier := {g | g ∈ H ∧ c g = 0}
      one_mem' := ⟨H.one_mem, one⟩
      mul_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        exact ⟨H.mul_mem ha hb, by rw [add a ha b hb, ea, eb, add_zero]⟩
      inv_mem' := by
        rintro a ⟨ha, ea⟩
        have h := add a ha a⁻¹ (H.inv_mem ha)
        rw [mul_inv_cancel, one, ea, zero_add] at h
        exact ⟨H.inv_mem ha, h.symm⟩ }
  have normal : J.Normal := ⟨fun g hg a => ⟨hK.conj_mem g hg.1 a, conj g hg.1 hg.2 a⟩⟩
  have op : IsOpen (J : Set Gal(L/F)) := K.fixingSubgroup_isOpen.inter (hc.isOpen_fiber 0)
  have eq : (fixedField J).fixingSubgroup = J := fixingSubgroup_fixedField_of_isOpen J op
  have sub : J ≤ H := fun _ h => h.1
  have : FiniteDimensional F (fixedField J) := finiteDimensional_fixedField_of_isOpen J op
  refine ⟨fixedField J, (le_fixedField_iff_le_fixingSubgroup J K).mpr sub, this,
    isGalois_fixedField_of_isOpen J op, fun g => by rw [eq]; rfl, ?_⟩
  let π : H →* Multiplicative W :=
    { toFun := fun g => Multiplicative.ofAdd (c g.val)
      map_one' := congrArg Multiplicative.ofAdd one
      map_mul' := fun g h =>
        congrArg Multiplicative.ofAdd (add g.val g.property h.val h.property) }
  have ker : J.subgroupOf H = π.ker := by
    ext g
    change (g.val ∈ H ∧ c g.val = 0) ↔ c g.val = 0
    exact and_iff_right g.property
  have hp : IsPGroup p (Multiplicative W) := by
    intro w
    refine ⟨1, ?_⟩
    rw [pow_one, ← ofAdd_toAdd w, ← ofAdd_nsmul, hW, ofAdd_zero]
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hp.to_subgroup π.range)
  refine ⟨r, ?_, ?_⟩
  · have h := Nat.card_le_card_of_injective (fun a : π.range => a.val) Subtype.val_injective
    rw [hr, Nat.card_congr (Multiplicative.toAdd : Multiplicative W ≃ W)] at h
    exact h
  rw [(fixedField J).finrank_eq_fixingSubgroup_index, K.finrank_eq_fixingSubgroup_index, eq,
    ← Subgroup.relIndex_mul_index sub]
  have rel : J.relIndex H = p ^ r := by
    change (J.subgroupOf H).index = _
    rw [ker, Subgroup.index_ker, hr]
  rw [rel]

end Kernel

variable (D : Datum)

theorem exists_primitiveRoot_units : ∃ ζ : D.Lˣ, IsPrimitiveRoot ζ D.p := by
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hpos := (Fact.out : D.p.Prime).pos
  have : NeZero (D.p : D.L) := ⟨by exact_mod_cast hpos.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic D.p D.L)
    (degree_cyclotomic_pos D.p D.L hpos).ne'
  have hzp : IsPrimitiveRoot z D.p := isRoot_cyclotomic_iff.mp hz
  refine ⟨(hzp.isUnit hpos.ne').unit, IsPrimitiveRoot.coe_units_iff.mp ?_⟩
  rw [IsUnit.unit_spec]
  exact hzp

theorem isPrimitiveRoot_zetaL : IsPrimitiveRoot (zetaL D : D.L) D.p :=
  IsPrimitiveRoot.coe_units_iff.mpr (Classical.epsilon_spec (exists_primitiveRoot_units D))

variable (T : Set (SpaceP D.p D.n))

theorem residueAct_mk (k : ℕ) (g : Gal(D.L/D.F)) (y : Lat D T) :
    residueAct D T k g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨D.ρ g y, lat_rho D T g y y.2⟩ := rfl

theorem residueAct_mul (k : ℕ) (g h : Gal(D.L/D.F)) (x : Residue D T k) :
    residueAct D T k (g * h) x = residueAct D T k g (residueAct D T k h x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [residueAct_mk, map_mul]
  rfl

theorem residueAct_one (k : ℕ) (x : Residue D T k) : residueAct D T k 1 x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [residueAct_mk, map_one]
  rfl

theorem residueAct_of_rho_eq_one (k : ℕ) {g : Gal(D.L/D.F)} (hg : D.ρ g = 1)
    (x : Residue D T k) : residueAct D T k g x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueAct_mk]
  congr 1
  apply Subtype.ext
  change D.ρ g (y : SpaceP D.p D.n) = y
  rw [hg]
  rfl

def residualSubgroup : Subgroup Gal(D.L/D.F) where
  carrier := {g | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
    g (zetaL D : D.L) = zetaL D}
  one_mem' := ⟨fun x => residueAct_one D T 1 x, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun x => by rw [residueAct_mul, hb, ha], ?_⟩
    rw [AlgEquiv.mul_apply, hb', ha']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun x => ?_, ?_⟩
    · have e := ha (residueAct D T 1 a⁻¹ x)
      rw [← residueAct_mul, mul_inv_cancel, residueAct_one] at e
      exact e.symm
    · conv_lhs => rw [← ha']
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem residualField_eq : residualField D T = fixedField (residualSubgroup D T) := by
  show fixedField (Subgroup.closure (residualSubgroup D T : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

variable {D T}

theorem isOpen_residualSubgroup (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen (residualSubgroup D T : Set Gal(D.L/D.F)) := by
  have h := isOpen_closure_residual D T hT
  rwa [show Subgroup.closure {g : Gal(D.L/D.F) | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
    g (zetaL D : D.L) = zetaL D} = residualSubgroup D T from
      Subgroup.closure_eq (residualSubgroup D T)] at h

theorem fixingSubgroup_residualField (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    (residualField D T).fixingSubgroup = residualSubgroup D T := by
  rw [residualField_eq]
  exact fixingSubgroup_fixedField_of_isOpen _ (isOpen_residualSubgroup hT)

theorem residualSubgroup_normal : (residualSubgroup D T).Normal := by
  refine ⟨fun g ⟨hg, hg'⟩ a => ⟨fun x => ?_, ?_⟩⟩
  · rw [residueAct_mul, residueAct_mul, hg, ← residueAct_mul, mul_inv_cancel, residueAct_one]
  · have hζ := isPrimitiveRoot_zetaL D
    have hp1 : (a⁻¹ (zetaL D : D.L)) ^ D.p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hp1
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hk, map_pow, hg', hk,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem isGalois_residualField (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsGalois D.F (residualField D T) := by
  have : (residualSubgroup D T).Normal := residualSubgroup_normal
  rw [residualField_eq]
  exact isGalois_fixedField_of_isOpen _ (isOpen_residualSubgroup hT)

theorem inertia_le_residualField (hT : IsStableLatticeP D.p D.ρ D.Z T) {q : PrimeIdeal D.F}
    (hqS : q ∉ D.S) (hqp : (D.p : 𝓞 D.F) ∉ q.asIdeal) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  intro g hg
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  rw [fixingSubgroup_residualField hT]
  have hρ : D.ρ g = 1 := D.unram q hqS _ hP hl g hg
  refine ⟨fun x => residueAct_of_rho_eq_one D T 1 hρ x, ?_⟩
  exact inertia_fixes_root_of_unity D.p (primeAbove D.L q)
    (p_notMem_of_liesOver D.p q hqp _) g hg _ (isPrimitiveRoot_zetaL D).pow_eq_one

variable (D T)

theorem p_smul_mem_latPow (y : SpaceP D.p D.n) (hy : y ∈ Lat D T) :
    (D.p : ℚ_[D.p]) • y ∈ latPow D T 1 := by
  set u : Module.End ℚ_[D.p] (SpaceP D.p D.n) :=
    ∑ i ∈ Finset.range D.p, ∑ j ∈ Finset.range i, D.Z ^ j with hu
  have hsum : ∑ i ∈ Finset.range D.p, D.Z ^ i = 0 := by
    have h := D.cyclotomic
    rw [cyclotomic_prime, map_sum] at h
    simpa using h
  have hlu : lam D * u = -((D.p : ℚ_[D.p]) • 1) := by
    rw [hu, Finset.mul_sum]
    simp_rw [lam, mul_geom_sum]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, zero_sub,
      ← Nat.cast_smul_eq_nsmul ℚ_[D.p]]
  have huy : u y ∈ Lat D T := by
    rw [hu, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => lat_Z_pow D T j y hy
  refine ⟨-(u y), neg_mem huy, ?_⟩
  change (lam D ^ 1) (-(u y)) = _
  rw [pow_one, map_neg, show lam D (u y) = (lam D * u) y from rfl, hlu]
  simp

theorem p_smul_residue (x : Residue D T 1) : D.p • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff]
  change D.p • (y : SpaceP D.p D.n) ∈ latPow D T 1
  rw [← Nat.cast_smul_eq_nsmul ℚ_[D.p]]
  exact p_smul_mem_latPow D T y y.2

variable {D T}

theorem residue_card_le (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    Finite (Residue D T 1) ∧ Nat.card (Residue D T 1) ≤ D.p ^ D.n := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  obtain ⟨⟨M, hM⟩, -, -⟩ := id hT
  have hint : ∀ v : Fin D.n → ZMod D.p,
      M (fun i => ((((v i).val : ℕ) : ℤ_[D.p]) : ℚ_[D.p])) ∈ Lat D T := fun v =>
    mem_lat_of_mem D T (by rw [hM]; exact ⟨_, fun i => PadicInt.norm_le_one _, rfl⟩)
  let s : (Fin D.n → ZMod D.p) → Residue D T 1 := fun v =>
    Submodule.Quotient.mk ⟨_, hint v⟩
  have hs : Function.Surjective s := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hyT : (y : SpaceP D.p D.n) ∈ T := mem_of_mem_lat D T hT y.2
    obtain ⟨z, hz, hzy⟩ : (y : SpaceP D.p D.n) ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := by
      rw [← hM]
      exact hyT
    have hw : ∀ i, ∃ w : ℤ_[D.p], z i -
        ((((PadicInt.toZMod (⟨z i, hz i⟩ : ℤ_[D.p])).val : ℕ) : ℚ_[D.p])) =
          D.p * (w : ℚ_[D.p]) := by
      intro i
      have h := PadicInt.toZMod_spec (⟨z i, hz i⟩ : ℤ_[D.p])
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
      obtain ⟨w, hw⟩ := h
      refine ⟨w, ?_⟩
      have e := congrArg (fun a : ℤ_[D.p] => (a : ℚ_[D.p])) hw
      simp only [ZMod.cast_eq_val] at e
      push_cast at e
      have e' : (w : ℚ_[D.p]) * D.p =
          z i - ((((PadicInt.toZMod (⟨z i, hz i⟩ : ℤ_[D.p])).val : ℕ) : ℚ_[D.p])) := e
      linear_combination -e'
    choose w hw using hw
    refine ⟨fun i => PadicInt.toZMod (⟨z i, hz i⟩ : ℤ_[D.p]), ?_⟩
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    rw [mk_eq_mk_iff]
    have hwT : M (fun i => (w i : ℚ_[D.p])) ∈ Lat D T :=
      mem_lat_of_mem D T (by rw [hM]; exact ⟨_, fun i => PadicInt.norm_le_one (w i), rfl⟩)
    have key : ∀ x' : SpaceP D.p D.n, x' - z = -((D.p : ℚ_[D.p]) • fun i => (w i : ℚ_[D.p])) →
        M x' - (y : SpaceP D.p D.n) ∈ latPow D T 1 := by
      intro x' hx'
      rw [← hzy, ← map_sub, hx', map_neg, map_smul]
      exact neg_mem (p_smul_mem_latPow D T _ hwT)
    apply key
    funext i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_natCast]
    linear_combination -(hw i)
  have : Finite (Residue D T 1) := Finite.of_surjective s hs
  refine ⟨this, ?_⟩
  have h := Nat.card_le_card_of_surjective s hs
  rw [Nat.card_fun, Nat.card_zmod] at h
  simpa using h

end B0199.Moment.Arith
