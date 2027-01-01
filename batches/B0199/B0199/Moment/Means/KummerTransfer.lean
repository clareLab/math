module

public import B0199.Moment.Means.KummerCharacter
public import B0199.Moment.Means.PrefixAction

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology

variable {D : Datum} {M : Type} [AddCommGroup M]

def kummerTransfer (T : IntermediateField D.F D.L) [Fintype (Gal(D.L/D.F) ⧸ T.fixingSubgroup)]
    (r : Gal(D.L/D.F) ⧸ T.fixingSubgroup → Gal(D.L/D.F)) (act : Gal(D.L/D.F) → M → M)
    (x : D.L) (z : M) : Gal(D.L/D.F) → M :=
  corestriction T.fixingSubgroup r act fun h => (kummerValue x h).val • z

variable (T : IntermediateField D.F D.L)
  {r : Gal(D.L/D.F) ⧸ T.fixingSubgroup → Gal(D.L/D.F)} {act : Gal(D.L/D.F) → M → M}
  {x : D.L} (z : M)

theorem fixing_fixes {g : Gal(D.L/D.F)} (hg : g ∈ T.fixingSubgroup) {y : D.L} (hy : y ∈ T) :
    g y = y :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg y hy

theorem kummerValue_fixing_mul (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hζT : (zetaL D : D.L) ∈ T) (hx : x ≠ 0) (hxT : x ∈ T) {h h' : Gal(D.L/D.F)}
    (hh : h ∈ T.fixingSubgroup) (hh' : h' ∈ T.fixingSubgroup) :
    kummerValue x (h * h') = kummerValue x h + kummerValue x h' :=
  kummerValue_mul hζ hx (fixing_fixes T hh hζT) (fixing_fixes T hh hxT) (fixing_fixes T hh' hxT)

theorem kummerValue_fixing_inv (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hζT : (zetaL D : D.L) ∈ T) (hx : x ≠ 0) (hxT : x ∈ T) {h : Gal(D.L/D.F)}
    (hh : h ∈ T.fixingSubgroup) : kummerValue x h⁻¹ = -kummerValue x h := by
  have e := kummerValue_fixing_mul T hζ hζT hx hxT (Subgroup.inv_mem _ hh) hh
  rw [inv_mul_cancel, kummerValue_one hζ hx] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem kummerValue_fixing_conj (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hζT : (zetaL D : D.L) ∈ T) (hx : x ≠ 0) (hxT : x ∈ T) {h τ : Gal(D.L/D.F)}
    (hh : h ∈ T.fixingSubgroup) (hτ : τ ∈ T.fixingSubgroup) :
    kummerValue x (h⁻¹ * τ * h) = kummerValue x τ := by
  rw [kummerValue_fixing_mul T hζ hζT hx hxT (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh) hτ) hh,
    kummerValue_fixing_mul T hζ hζT hx hxT (Subgroup.inv_mem _ hh) hτ,
    kummerValue_fixing_inv T hζ hζT hx hxT hh]
  ring

variable [Fintype (Gal(D.L/D.F) ⧸ T.fixingSubgroup)]
  (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p) (hζT : (zetaL D : D.L) ∈ T)
  (hx : x ≠ 0) (hxT : x ∈ T) (hact : IsDistribAction act)
  (htriv : ∀ h ∈ T.fixingSubgroup, ∀ X, act h X = X) (hM : ∀ X : M, D.p • X = 0)
include hζ hζT hx hxT hact htriv hM

theorem kummerTransfer_cocycle (hr : IsTransversal T.fixingSubgroup r) :
    IsCocycle act (kummerTransfer T r act x z) := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  refine corestriction_cocycle hact hr fun h hh h' hh' => ?_
  rw [htriv h hh, kummerValue_fixing_mul T hζ hζT hx hxT hh hh', val_add_nsmul' hM]

omit htriv hM in
theorem kummerTransfer_single [T.fixingSubgroup.Normal] (hr : IsTransversal T.fixingSubgroup r)
    (htriv : ∀ h ∈ T.fixingSubgroup, ∀ X, act h X = X) {τ : Gal(D.L/D.F)}
    (hτ : τ ∈ T.fixingSubgroup)
    (hzero : ∀ c : Gal(D.L/D.F) ⧸ T.fixingSubgroup, c ≠ 1 →
      kummerValue x ((r c)⁻¹ * τ * r c) = 0) :
    kummerTransfer T r act x z τ = (kummerValue x τ).val • z := by
  unfold kummerTransfer
  rw [corestriction_single hact hτ 1 fun c hc => by rw [hzero c hc, ZMod.val_zero, zero_smul]]
  have h1 : r 1 ∈ T.fixingSubgroup := by
    have e := hr 1
    rwa [QuotientGroup.eq_one_iff] at e
  rw [htriv _ h1, kummerValue_fixing_conj T hζ hζT hx hxT h1 hτ]

omit hζ hζT hx hxT htriv hM in
theorem kummerTransfer_eq_zero {g : Gal(D.L/D.F)}
    (hzero : ∀ c, kummerValue x (cosetFactor T.fixingSubgroup r g c) = 0) :
    kummerTransfer T r act x z g = 0 :=
  corestriction_eq_zero hact fun c => by rw [hzero c, ZMod.val_zero, zero_smul]

omit hζ hζT hx hxT hact htriv hM in
theorem kummerTransfer_mul_right [T.fixingSubgroup.Normal] {g k : Gal(D.L/D.F)}
    (hk : k ∈ T.fixingSubgroup) (hfix : ∀ c, k (r c (kummerRoot D x)) = r c (kummerRoot D x)) :
    kummerTransfer T r act x z (g * k) = kummerTransfer T r act x z g := by
  unfold kummerTransfer corestriction
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : (g * k) • c = g • c := by rw [mul_smul, smul_eq_of_normal hk]
  have hv : kummerValue x (cosetFactor T.fixingSubgroup r (g * k) c) =
      kummerValue x (cosetFactor T.fixingSubgroup r g c) := by
    apply kummerValue_congr
    simp only [cosetFactor, hc, AlgEquiv.mul_apply, hfix]
  simp only [hv, hc]

omit hζ hζT hx hxT hact htriv hM in
theorem isLocallyConstant_kummerTransfer [T.fixingSubgroup.Normal]
    (hT : IsOpen (T.fixingSubgroup : Set Gal(D.L/D.F))) :
    IsLocallyConstant (kummerTransfer T r act x z) := by
  let E := IntermediateField.adjoin D.F (Set.range fun c => r c (kummerRoot D x))
  have hfin : FiniteDimensional D.F E :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  refine isLocallyConstant_of_subgroup (T.fixingSubgroup ⊓ E.fixingSubgroup)
    (by rw [Subgroup.coe_inf]; exact hT.inter E.fixingSubgroup_isOpen) fun g k hk => ?_
  refine kummerTransfer_mul_right T z (Subgroup.mem_inf.mp hk).1 fun c => ?_
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (Subgroup.mem_inf.mp hk).2 _
    (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)

end B0199.Moment.Means
