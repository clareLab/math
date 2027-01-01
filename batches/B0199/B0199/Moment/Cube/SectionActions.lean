module

public import B0199.Moment.Cube.LabelCount
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter
open scoped Pointwise

variable {D : Datum}

structure IsGaloisAction {U : Type} [AddCommGroup U] (act : Gal(D.L/D.F) → U → U) : Prop where
  one : ∀ u, act 1 u = u
  mul : ∀ g h u, act (g * h) u = act g (act h u)
  add : ∀ g u u', act g (u + u') = act g u + act g u'
  cont : ∀ u, IsLocallyConstant fun g => act g u

namespace IsGaloisAction

variable {U : Type} [AddCommGroup U] {act : Gal(D.L/D.F) → U → U}

theorem zero (h : IsGaloisAction act) (g : Gal(D.L/D.F)) : act g 0 = 0 := by
  have h0 := h.add g 0 0
  rw [add_zero] at h0
  exact left_eq_add.mp h0

theorem localCocycles_finite (h : IsGaloisAction act) (hloc : Arith.LocalCocycleFiniteness)
    [Finite U] (hcard : ∃ e : ℕ, Nat.card U = D.p ^ e) (v : Place D.F) :
    {z : decomposition D.L v → U | IsLocallyConstant z ∧
      ∀ g g', z (g * g') = z g + act g (z g')}.Finite := by
  let ρ : decomposition D.L v →* AddMonoid.End U :=
    { toFun := fun g => { toFun := act g.1, map_zero' := h.zero g.1, map_add' := h.add g.1 }
      map_one' := AddMonoidHom.ext fun u => h.one u
      map_mul' := fun g g' => AddMonoidHom.ext fun u => h.mul g.1 g'.1 u }
  obtain ⟨N, hN⟩ := hloc D v U ρ 1 hcard
    (fun u => (h.cont u).comp_continuous continuous_subtype_val)
    (fun g => by rw [one_mul, mul_one]) (one_pow _)
  refine Set.finite_of_encard_le_coe ((Set.encard_le_encard ?_).trans
    (hN 1 (by exact IsLocallyConstant.const 1)))
  intro z hz
  refine ⟨hz.1, fun g g' => ?_⟩
  rw [hz.2, one_pow, one_mul]
  rfl

theorem eq_on_decomposition (h : IsGaloisAction act) (hT : Local.TameGeneratorP)
    {q : PrimeIdeal D.F} (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (z z' : Gal(D.L/D.F) → U)
    (hz : IsLocallyConstant z) (hz' : IsLocallyConstant z')
    (hc : ∀ g g', z (g * g') = z g + act g (z g'))
    (hc' : ∀ g g', z' (g * g') = z' g + act g (z' g'))
    (hi : ∀ g ∈ inertiaAt D q, z g = z' g) (hφ : z (selPhi D q) = z' (selPhi D q)) :
    ∀ g ∈ decomposition D.L (.inl q), z g = z' g := by
  let δ : Gal(D.L/D.F) → U := fun g => z g - z' g
  have hδc : ∀ g g', δ (g * g') = δ g + act g (δ g') := by
    intro g g'
    have e : act g (z g' - z' g') = act g (z g') - act g (z' g') := by
      rw [eq_sub_iff_add_eq, ← h.add, sub_add_cancel]
    change z (g * g') - z' (g * g') = z g - z' g + act g (z g' - z' g')
    rw [hc, hc', e]
    abel
  have hδl : IsLocallyConstant δ := IsLocallyConstant.comp₂ hz hz' fun a b => a - b
  have h1 : δ 1 = 0 := by
    have e := hδc 1 1
    rw [mul_one, h.one] at e
    exact left_eq_add.mp e
  let K : Subgroup Gal(D.L/D.F) :=
    { carrier := {g | δ g = 0}
      mul_mem' := fun {a b} ha hb => by
        change δ (a * b) = 0
        rw [hδc, show δ a = 0 from ha, show δ b = 0 from hb, h.zero, add_zero]
      one_mem' := h1
      inv_mem' := fun {a} ha => by
        change δ a⁻¹ = 0
        have e := hδc a a⁻¹
        rw [mul_inv_cancel, h1, show δ a = 0 from ha, zero_add] at e
        have e' := congrArg (act a⁻¹) e
        rwa [← h.mul, inv_mul_cancel, h.one, h.zero, eq_comm] at e' }
  have hK : IsClosed (K : Set Gal(D.L/D.F)) := hδl.isClosed_fiber 0
  obtain ⟨-, -, hfrob, -⟩ := hT D q hpq
  have hcl : B0198.RamifiedCharacters.procyclicSubgroup (selPhi D q) ≤ K :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr (sub_eq_zero.mpr hφ)) hK
  intro g hg
  obtain ⟨hprime, hlies⟩ := primeAbove_spec (L := D.L) q
  obtain ⟨s, hs, t, ht, rfl⟩ :=
    (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q (primeAbove D.L q) hprime
      hlies (selPhi D q) hfrob g).mp (MulAction.mem_stabilizer_iff.mp hg)
  have h0 : δ (s * t) = 0 := by
    rw [hδc, show δ s = 0 from sub_eq_zero.mpr (hi s hs), show δ t = 0 from hcl ht, h.zero,
      add_zero]
  exact sub_eq_zero.mp h0

end IsGaloisAction

theorem isLocallyConstant_of_fibers {X Y : Type} [TopologicalSpace X] {f : X → Y}
    (h : ∀ y, IsOpen {x | f x = y}) : IsLocallyConstant f :=
  IsLocallyConstant.iff_isOpen_fiber.mpr h

theorem card_eq_pow_of_nsmul {U : Type} [AddCommGroup U] [Finite U] (h : ∀ u : U, D.p • u = 0) :
    ∃ e : ℕ, Nat.card U = D.p ^ e := by
  have hP : IsAddPGroup D.p U := fun u => ⟨1, by rw [pow_one]; exact h u⟩
  obtain ⟨n, hn⟩ := isAddPGroup_iff_card_dvd_pow.mp hP
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : D.p.Prime)).mp hn
  exact ⟨e, he⟩

theorem nsmul_mod_eq {M : Type} [AddCommGroup M] {p : ℕ} {v : M} (hv : p • v = 0) (n : ℕ) :
    (n % p) • v = n • v := by
  conv_rhs => rw [← Nat.div_add_mod n p, add_nsmul, mul_nsmul, hv, nsmul_zero, zero_add]

theorem val_add_nsmul {M : Type} [AddCommGroup M] {p : ℕ} [NeZero p] {v : M} (hv : p • v = 0)
    (a b : ZMod p) : (a + b).val • v = a.val • v + b.val • v := by
  rw [ZMod.val_add, nsmul_mod_eq hv, add_nsmul]

section Cyclotomic

variable (D)

theorem cyclotomicModP_one : cyclotomicModP D 1 = 1 := by
  unfold cyclotomicModP cyclotomicP
  have e : (1 : Gal(D.L/D.F)).toRingEquiv = 1 := rfl
  rw [e, map_one, Units.val_one, map_one]

theorem cyclotomicModP_mul (g h : Gal(D.L/D.F)) :
    cyclotomicModP D (g * h) = cyclotomicModP D g * cyclotomicModP D h := by
  unfold cyclotomicModP cyclotomicP
  have e : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  rw [e, map_mul, Units.val_mul, map_mul]

theorem cyclotomicModP_eq_one (hζ : IsPrimitiveRoot (zetaL D) D.p) (g : Gal(D.L/D.F))
    (hg : g (zetaL D : D.L) = zetaL D) : cyclotomicModP D g = 1 := by
  have hp : D.p.Prime := Fact.out
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hζ' : IsPrimitiveRoot (zetaL D : D.L) D.p := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hs := cyclotomicCharacter.spec (L := D.L) D.p (n := 1) g.toRingEquiv (zetaL D : D.L)
    (by rw [pow_one]; exact hζ'.pow_eq_one)
  set c := (cyclotomicCharacter D.L D.p g.toRingEquiv).val.toZModPow 1 with hc
  change g (zetaL D : D.L) = _ at hs
  rw [hg] at hs
  have hlt : c.val < D.p := by
    have := ZMod.val_lt c
    simpa using this
  have hval : c.val = 1 := by
    have e : (zetaL D : D.L) ^ 1 = (zetaL D : D.L) ^ c.val := by rw [pow_one]; exact hs
    exact (hζ'.pow_inj hp.one_lt hlt e).symm
  have hc1 : c = 1 := by
    have : Fact (1 < D.p ^ 1) := ⟨by rw [pow_one]; exact hp.one_lt⟩
    apply ZMod.val_injective
    rw [hval, ZMod.val_one]
  set x : ℤ_[D.p] := (cyclotomicCharacter D.L D.p g.toRingEquiv : ℤ_[D.p]) with hx
  have h1 : x - 1 ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[D.p] →+* ZMod (D.p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    change c - 1 = 0
    rw [hc1, sub_self]
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
  exact h1

theorem cyclotomicModP_locallyConstant (hζ : Main.ZetaSpec) :
    IsLocallyConstant (cyclotomicModP D) := by
  refine isLocallyConstant_of_fibers fun a => isOpen_iff_forall_mem_open.mpr fun g₀ hg₀ => ?_
  set ζ : D.L := (zetaL D : D.L)
  have hint : IsIntegral D.F ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have : FiniteDimensional D.F (IntermediateField.adjoin D.F {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  let U := (IntermediateField.adjoin D.F {ζ}).fixingSubgroup
  refine ⟨(fun h => g₀ * h) '' (U : Set Gal(D.L/D.F)), ?_, ?_, ⟨1, one_mem _, mul_one g₀⟩⟩
  · rintro _ ⟨h, hh, rfl⟩
    have hfix : h ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh ζ
      (IntermediateField.mem_adjoin_simple_self D.F ζ)
    change cyclotomicModP D (g₀ * h) = a
    rw [cyclotomicModP_mul, cyclotomicModP_eq_one D (hζ D) h hfix, mul_one]
    exact hg₀
  · exact isOpenMap_mul_left g₀ _ (IntermediateField.adjoin D.F {ζ}).fixingSubgroup_isOpen

end Cyclotomic

variable {T : Set (SpaceP D.p D.n)}

theorem residueAct_locallyConstant (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ)
    (x : Residue D T k) : IsLocallyConstant fun g => residueAct D T k g x :=
  isLocallyConstant_of_fibers fun y => by
    have e : {g | residueAct D T k g x = y} = {g | twistedAct D T k (trivialChar D) g x = y} := by
      ext g
      simp only [Set.mem_ofPred_eq, residueAct_eq_twistedAct]
    rw [e]
    exact isOpen_setOf_twistedAct_eq hT k _ x y

theorem vector_isGaloisAction (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsGaloisAction (fun g (x : Residue D T 1) => residueAct D T 1 g x) :=
  ⟨residueAct_one T, residueAct_mul T, fun _ => map_add _, residueAct_locallyConstant hT 1⟩

theorem scalar_isGaloisAction : IsGaloisAction (D := D) (fun _ (t : ZMod D.p) => t) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => IsLocallyConstant.const _⟩

theorem dualAction_apply (g : Gal(D.L/D.F)) (l : Residue D T 1 →+ ZMod D.p)
    (x : Residue D T 1) :
    dualAction D T g l x = cyclotomicModP D g * l (residueAct D T 1 g⁻¹ x) := rfl

theorem dual_isGaloisAction (hT : IsStableLatticeP D.p D.ρ D.Z T) (hζ : Main.ZetaSpec) :
    IsGaloisAction (dualAction D T) := by
  have := residue_finite hT 1
  refine ⟨fun l => AddMonoidHom.ext fun x => ?_, fun g h l => AddMonoidHom.ext fun x => ?_,
    fun g l l' => AddMonoidHom.ext fun x => ?_, fun l => ?_⟩
  · rw [dualAction_apply, cyclotomicModP_one, inv_one, residueAct_one, one_mul]
  · rw [dualAction_apply, dualAction_apply, dualAction_apply, cyclotomicModP_mul, mul_inv_rev,
      residueAct_mul, mul_assoc]
  · rw [AddMonoidHom.add_apply, dualAction_apply, dualAction_apply, dualAction_apply,
      AddMonoidHom.add_apply, mul_add]
  · refine isLocallyConstant_of_fibers fun l' => ?_
    have e : {g | dualAction D T g l = l'} =
        ⋂ x, {g | cyclotomicModP D g * l (residueAct D T 1 g⁻¹ x) = l' x} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h x => by rw [← h]; rfl, fun h => AddMonoidHom.ext h⟩
    rw [e]
    refine isOpen_iInter_of_finite fun x => ?_
    have hc : IsLocallyConstant fun g => cyclotomicModP D g * l (residueAct D T 1 g⁻¹ x) :=
      IsLocallyConstant.comp₂ (cyclotomicModP_locallyConstant D hζ)
        (((residueAct_locallyConstant hT 1 x).comp_continuous continuous_inv).comp l)
        fun a b => a * b
    exact hc.isOpen_fiber (l' x)

variable (d : LowDatum D)

theorem column_cocycle (g h : Gal(D.L/D.F)) :
    d.column (g * h) = d.column g + residueAct D d.lattice 1 g (d.column h) := by
  obtain ⟨χ, τ, hτ, hcol⟩ := d.2
  show d.1.2.1 (g * h) = d.1.2.1 g + residueAct D d.1.1.1 1 g (d.1.2.1 h)
  rw [← hcol, ← hcol, ← hcol, hτ.2.1, map_add, residueMap_twistedAct, twistedAct_one]

theorem column_locallyConstant : IsLocallyConstant d.column := by
  obtain ⟨χ, τ, hτ, hcol⟩ := d.2
  have e : d.column = fun g => residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) :=
    funext fun g => (hcol g).symm
  rw [e]
  exact hτ.1.comp _

theorem extended_isGaloisAction (hT : IsStableLatticeP D.p D.ρ D.Z d.lattice) :
    IsGaloisAction (extendedAction d) := by
  have hc1 : d.column 1 = 0 := by
    have e := column_cocycle d 1 1
    rw [mul_one, residueAct_one] at e
    exact left_eq_add.mp e
  refine ⟨fun m => ?_, fun g h m => ?_, fun g m m' => ?_, fun m => ?_⟩
  · unfold extendedAction
    rw [residueAct_one, hc1, nsmul_zero, sub_zero]
  · unfold extendedAction
    ext
    · simp only
      rw [column_cocycle, residueAct_mul, map_sub, map_nsmul, nsmul_add]
      abel
    · rfl
  · unfold extendedAction
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      rw [val_add_nsmul (residue_one_nsmul_eq_zero D d.lattice (d.column g))]
      abel
    · rfl
  · exact ((residueAct_locallyConstant hT 1 m.1).comp₂ (column_locallyConstant d)
      fun a b => (a - m.2.val • b, m.2) : IsLocallyConstant _)

theorem extendedDualAction_apply (hT : IsStableLatticeP D.p D.ρ D.Z d.lattice)
    (g : Gal(D.L/D.F)) (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
    (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedDualAction d g l m = cyclotomicModP D g * l (extendedAction d g⁻¹ m) := by
  have hE := extended_isGaloisAction d hT
  let l' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p :=
    { toFun := fun m => cyclotomicModP D g * l (extendedAction d g⁻¹ m)
      map_zero' := by rw [hE.zero, map_zero, mul_zero]
      map_add' := fun x y => by rw [hE.add, map_add, mul_add] }
  exact Classical.epsilon_spec (p := fun l'' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p =>
    ∀ m, l'' m = cyclotomicModP D g * l (extendedAction d g⁻¹ m)) ⟨l', fun _ => rfl⟩ m

theorem extendedDual_isGaloisAction (hT : IsStableLatticeP D.p D.ρ D.Z d.lattice)
    (hζ : Main.ZetaSpec) : IsGaloisAction (extendedDualAction d) := by
  have hE := extended_isGaloisAction d hT
  have := residue_finite hT 1
  refine ⟨fun l => AddMonoidHom.ext fun x => ?_, fun g h l => AddMonoidHom.ext fun x => ?_,
    fun g l l' => AddMonoidHom.ext fun x => ?_, fun l => ?_⟩
  · rw [extendedDualAction_apply d hT, cyclotomicModP_one, inv_one, hE.one, one_mul]
  · rw [extendedDualAction_apply d hT, extendedDualAction_apply d hT,
      extendedDualAction_apply d hT, cyclotomicModP_mul, mul_inv_rev, hE.mul, mul_assoc]
  · rw [AddMonoidHom.add_apply, extendedDualAction_apply d hT, extendedDualAction_apply d hT,
      extendedDualAction_apply d hT, AddMonoidHom.add_apply, mul_add]
  · refine isLocallyConstant_of_fibers fun l' => ?_
    have e : {g | extendedDualAction d g l = l'} =
        ⋂ x, {g | cyclotomicModP D g * l (extendedAction d g⁻¹ x) = l' x} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h x => by rw [← h, extendedDualAction_apply d hT], fun h =>
        AddMonoidHom.ext fun x => by rw [extendedDualAction_apply d hT]; exact h x⟩
    rw [e]
    refine isOpen_iInter_of_finite fun x => ?_
    have hc : IsLocallyConstant fun g => cyclotomicModP D g * l (extendedAction d g⁻¹ x) :=
      IsLocallyConstant.comp₂ (cyclotomicModP_locallyConstant D hζ)
        (((hE.cont x).comp_continuous continuous_inv).comp l) fun a b => a * b
    exact hc.isOpen_fiber (l' x)

end B0199.Moment.Cube
