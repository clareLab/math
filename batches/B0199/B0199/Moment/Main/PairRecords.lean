module

public import B0199.Moment.Main.FibreRectangles
public import B0199.Moment.Main.DetectionMass
public import B0199.Moment.Main.LevelFields
public import B0199.Moment.Main.LabelBound
public import B0199.Moment.Main.MatchingSets
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

theorem isLocallyConstant_of_mul_mem {G X : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) (hN : IsOpen (N : Set G)) (f : G → X)
    (hf : ∀ g, ∀ n ∈ N, f (g * n) = f g) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun g₀ => ?_
  have o : IsOpen ((fun k => g₀⁻¹ * k) ⁻¹' (N : Set G)) :=
    hN.preimage (continuous_const.mul continuous_id)
  have m : g₀ ∈ (fun k => g₀⁻¹ * k) ⁻¹' (N : Set G) := by
    change g₀⁻¹ * g₀ ∈ N
    rw [inv_mul_cancel]
    exact N.one_mem
  filter_upwards [o.mem_nhds m] with k hk
  have e : k = g₀ * (g₀⁻¹ * k) := by group
  rw [e, hf g₀ _ hk]

theorem exists_card_eq_pow {M : Type} [AddCommGroup M] [Finite M] (p : ℕ) [Fact p.Prime]
    (h : ∀ x : M, p • x = 0) : ∃ k : ℕ, Nat.card M = p ^ k := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : Module (ZMod p) M := AddCommGroup.zmodModule h
  have : Fintype M := Fintype.ofFinite M
  refine ⟨Module.finrank (ZMod p) M, ?_⟩
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

def crossedHomSet {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    (ρ : G →* AddMonoid.End M) : Set (G → M) :=
  {z | IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + ρ g (z h)}

set_option linter.deprecated false in
theorem finite_crossedHomSet (hloc : Arith.LocalCocycleFiniteness) (D : Datum) (v : Place D.F)
    {M : Type} [AddCommGroup M] [Finite M] (ρ : decomposition D.L v →* AddMonoid.End M)
    (hM : ∃ k : ℕ, Nat.card M = D.p ^ k) (hρ : ∀ x : M, IsLocallyConstant fun g => ρ g x) :
    (crossedHomSet ρ).Finite := by
  obtain ⟨N, hN⟩ := hloc D v M ρ 1 hM hρ (fun g => by rw [one_mul, mul_one]) (one_pow _)
  have h := hN 1 (IsLocallyConstant.const _)
  have e : {z : decomposition D.L v → M | IsLocallyConstant z ∧ ∀ g h, z (g * h) =
      z g + ((1 : AddMonoid.End M) ^ (Multiplicative.toAdd
        ((1 : decomposition D.L v →* Multiplicative (ZMod D.p)) g)).val * ρ g) (z h)} =
      crossedHomSet ρ := by
    ext z
    simp only [crossedHomSet, Set.mem_setOf_eq, one_pow, one_mul]
  rw [e] at h
  exact Set.finite_of_encard_le_coe h

variable {D : Datum}

abbrev OldIndex (D : Datum) := ↥(enlargedSet D) ⊕ InfinitePlace D.F

def oldPlace : OldIndex D → Place D.F := Sum.elim (fun q => .inl q.1) .inr

theorem exists_oldPlace {v : Place D.F} (hv : IsOld (enlargedSet D) v) :
    ∃ i : OldIndex D, oldPlace i = v := by
  rcases v with q | w
  · exact ⟨.inl ⟨q, hv⟩, rfl⟩
  · exact ⟨.inr w, rfl⟩

open scoped Classical in
def oldRecord {M : Type} [AddCommGroup M]
    (ρ : ∀ v : Place D.F, decomposition D.L v →* AddMonoid.End M) (Y : Gal(D.L/D.F) → M) :
    ∀ i : OldIndex D, Option (crossedHomSet (ρ (oldPlace i))) := fun i =>
  if h : (fun g : decomposition D.L (oldPlace i) => Y g.1) ∈ crossedHomSet (ρ (oldPlace i)) then
    some ⟨_, h⟩ else none

set_option linter.deprecated false in
theorem eq_of_oldRecord {M : Type} [AddCommGroup M]
    {ρ : ∀ v : Place D.F, decomposition D.L v →* AddMonoid.End M} {act : Gal(D.L/D.F) → M → M}
    (hρ : ∀ v g x, ρ v g x = act g.1 x) {Y Y' : Gal(D.L/D.F) → M}
    (hY : IsLocallyConstant Y) (hYc : ∀ g h, Y (g * h) = Y g + act g (Y h))
    (hY' : IsLocallyConstant Y') (hYc' : ∀ g h, Y' (g * h) = Y' g + act g (Y' h))
    (e : oldRecord ρ Y = oldRecord ρ Y') {v : Place D.F} (hv : IsOld (enlargedSet D) v) :
    ∀ g ∈ decomposition D.L v, Y g = Y' g := by
  classical
  obtain ⟨i, rfl⟩ := exists_oldPlace hv
  have hmem : ∀ Z : Gal(D.L/D.F) → M, IsLocallyConstant Z →
      (∀ g h, Z (g * h) = Z g + act g (Z h)) →
      (fun g : decomposition D.L (oldPlace i) => Z g.1) ∈ crossedHomSet (ρ (oldPlace i)) :=
    fun Z hZ hZc => ⟨hZ.comp_continuous continuous_subtype_val, fun g h => by
      rw [hρ]
      exact hZc g.1 h.1⟩
  have e' := congrFun e i
  simp only [oldRecord, dif_pos (hmem Y hY hYc), dif_pos (hmem Y' hY' hYc'),
    Option.some.injEq, Subtype.mk.injEq] at e'
  exact fun g hg => congrFun e' ⟨g, hg⟩

variable (d : LowDatum D)

theorem extendedDualAction_apply (g : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedDualAction d g l m = cyclotomicModP D g * l (extendedAction d g⁻¹ m) := by
  have hex : ∃ l' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p,
      ∀ m, l' m = cyclotomicModP D g * l (extendedAction d g⁻¹ m) :=
    ⟨{ toFun := fun m => cyclotomicModP D g * l (extendedAction d g⁻¹ m)
       map_zero' := by simp [extendedAction_zero]
       map_add' := fun m m' => by simp only [extendedAction_add, map_add, mul_add] },
      fun m => rfl⟩
  exact Classical.epsilon_spec hex m

theorem extendedDualAction_zero (g : Gal(D.L/D.F)) : extendedDualAction d g 0 = 0 :=
  AddMonoidHom.ext fun m => by
    rw [extendedDualAction_apply, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, mul_zero]

theorem extendedDualAction_add (g : Gal(D.L/D.F))
    (l l' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    extendedDualAction d g (l + l') = extendedDualAction d g l + extendedDualAction d g l' :=
  AddMonoidHom.ext fun m => by
    simp only [extendedDualAction_apply, AddMonoidHom.add_apply, mul_add]

theorem extendedDualAction_one (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    extendedDualAction d 1 l = l :=
  AddMonoidHom.ext fun m => by
    rw [extendedDualAction_apply, cyclotomicModP_one, inv_one, extendedAction_one, one_mul]

theorem extendedDualAction_mul (g h : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    extendedDualAction d (g * h) l = extendedDualAction d g (extendedDualAction d h l) :=
  AddMonoidHom.ext fun m => by
    rw [extendedDualAction_apply, extendedDualAction_apply, extendedDualAction_apply,
      cyclotomicModP_mul, mul_inv_rev, extendedAction_mul, mul_assoc]

theorem extendedDualAction_fixed {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) : extendedDualAction d g l = l := by
  have hT := lattice_stable d
  have hk : g ∈ residualKernel d.lattice := by rw [← (residualField_spec hT).1]; exact hg
  refine AddMonoidHom.ext fun m => ?_
  rw [extendedDualAction_apply, cyclotomicModP_eq_one hk.2, one_mul,
    extendedAction_fixed d (inv_mem hg)]

def extendedActionEnd (v : Place D.F) :
    decomposition D.L v →* AddMonoid.End (Residue D d.lattice 1 × ZMod D.p) where
  toFun g := ⟨⟨extendedAction d g.1, extendedAction_zero d g.1⟩, extendedAction_add d g.1⟩
  map_one' := AddMonoidHom.ext fun m => extendedAction_one d m
  map_mul' g h := AddMonoidHom.ext fun m => extendedAction_mul d g.1 h.1 m

def extendedDualActionEnd (v : Place D.F) :
    decomposition D.L v →* AddMonoid.End (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) where
  toFun g := ⟨⟨extendedDualAction d g.1, extendedDualAction_zero d g.1⟩,
    extendedDualAction_add d g.1⟩
  map_one' := AddMonoidHom.ext fun l => extendedDualAction_one d l
  map_mul' g h := AddMonoidHom.ext fun l => extendedDualAction_mul d g.1 h.1 l

theorem isLocallyConstant_extendedAction (m : Residue D d.lattice 1 × ZMod D.p) :
    IsLocallyConstant fun g : Gal(D.L/D.F) => extendedAction d g m :=
  isLocallyConstant_of_mul_mem _ (isOpen_fixingSubgroup_residualField (lattice_stable d)) _
    fun g n hn => by rw [extendedAction_mul, extendedAction_fixed d hn]

theorem isLocallyConstant_extendedDualAction
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :
    IsLocallyConstant fun g : Gal(D.L/D.F) => extendedDualAction d g l :=
  isLocallyConstant_of_mul_mem _ (isOpen_fixingSubgroup_residualField (lattice_stable d)) _
    fun g n hn => by rw [extendedDualAction_mul, extendedDualAction_fixed d hn]

theorem finite_extendedModule : Finite (Residue D d.lattice 1 × ZMod D.p) := by
  have := residue_finite (lattice_stable d) 1
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  infer_instance

theorem finite_extendedDual : Finite (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) := by
  have := finite_extendedModule d
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  exact Finite.of_injective (fun l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p => (l : _ → _))
    DFunLike.coe_injective

theorem card_extendedModule : ∃ k : ℕ, Nat.card (Residue D d.lattice 1 × ZMod D.p) = D.p ^ k := by
  have := finite_extendedModule d
  exact exists_card_eq_pow D.p fun x => by ext <;> simp [residue_one_p_smul, nsmul_eq_mul]

theorem card_extendedDual :
    ∃ k : ℕ, Nat.card (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) = D.p ^ k := by
  have := finite_extendedDual d
  exact exists_card_eq_pow D.p fun l => AddMonoidHom.ext fun m => by simp [nsmul_eq_mul]

theorem extendedAction_label {q : PrimeIdeal D.F} {s : Residue D d.lattice 1}
    (hs : d.column (selPhi D q) = residueAct D d.lattice 1 (selPhi D q) s - s) :
    extendedAction d (selPhi D q) (s, 1) = (s, 1) := by
  have : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩
  simp only [extendedAction, ZMod.val_one, one_smul, hs, sub_sub_cancel]

theorem extendedDualAction_dualLift {q : PrimeIdeal D.F} (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) {s : Residue D d.lattice 1}
    {l : Residue D d.lattice 1 →+ ZMod D.p}
    (hs : d.column (selPhi D q) = residueAct D d.lattice 1 (selPhi D q) s - s)
    (hl : ∀ x, l (frobeniusMap d q x) = 0) :
    extendedDualAction d (selPhi D q) (dualLift d s l) = dualLift d s l := by
  have hinv : ∀ x, l (residueAct D d.lattice 1 (selPhi D q)⁻¹ x) = l x := fun x => by
    have h := hl (residueAct D d.lattice 1 (selPhi D q)⁻¹ x)
    rw [frobeniusMap_apply, ← residueAct_mul, mul_inv_cancel, residueAct_one, map_sub,
      sub_eq_zero] at h
    exact h.symm
  have hcol : d.column (selPhi D q)⁻¹ = residueAct D d.lattice 1 (selPhi D q)⁻¹ s - s := by
    have h := (column_isLowColumn d).2.1 (selPhi D q)⁻¹ (selPhi D q)
    rw [inv_mul_cancel, column_one, hs, map_sub, ← residueAct_mul, inv_mul_cancel,
      residueAct_one] at h
    calc d.column (selPhi D q)⁻¹ = d.column (selPhi D q)⁻¹ +
          (s - residueAct D d.lattice 1 (selPhi D q)⁻¹ s) -
          (s - residueAct D d.lattice 1 (selPhi D q)⁻¹ s) := by abel
      _ = residueAct D d.lattice 1 (selPhi D q)⁻¹ s - s := by rw [← h]; abel
  refine AddMonoidHom.ext fun m => ?_
  rw [extendedDualAction_apply, cyclotomicModP_selPhi q hq hN, one_mul]
  simp only [dualLift_apply, extendedAction, map_sub, map_nsmul, hinv, hcol, sub_self,
    smul_zero, sub_zero]

end B0199.Moment.Main
