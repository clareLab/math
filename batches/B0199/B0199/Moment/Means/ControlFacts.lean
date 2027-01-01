module

public import B0199.Moment.Means.EndpointUnit
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open scoped Pointwise

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem isAlgClosure_intermediate (K : IntermediateField D.F D.L) : IsAlgClosure K D.L :=
  ⟨IsAlgClosure.isAlgClosed D.F, Algebra.IsAlgebraic.tower_top (K := D.F) K⟩

theorem smul_ideal_fixing (K : IntermediateField D.F D.L) (τ : Gal(D.L/K))
    (I : Ideal (𝓞 D.L)) : (K.fixingSubgroupEquiv.symm τ).1 • I = τ • I := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : ((K.fixingSubgroupEquiv.symm τ).1)⁻¹ • x = τ⁻¹ • x := by
    rw [← Subgroup.coe_inv, ← map_inv]
    exact RingOfIntegers.ext rfl
  rw [e]

theorem stabilizer_trivial_of_splitIn (K : IntermediateField D.F D.L) [NumberField K]
    [IsGalois D.F K] {e : PrimeIdeal D.F} (hsplit : IsSplitIn K e) (σ : Gal(K/D.F))
    (hσ : σ • (primeOver K e).asIdeal = (primeOver K e).asIdeal) : σ = 1 := by
  have := isAlgClosure_intermediate K
  obtain ⟨σ', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := D.F) (K₁ := K) (E := D.L) σ
  have key : ∀ x : 𝓞 K, x ∈ (primeOver K e).asIdeal ↔
      (AlgEquiv.restrictNormalHom K σ')⁻¹ • x ∈ (primeOver K e).asIdeal := by
    intro x
    conv_lhs => rw [← hσ]
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem
  have hl' : (σ' • primeAbove D.L e).LiesOver (primeOver K e).asIdeal := by
    constructor
    ext x
    rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have ex : algebraMap (𝓞 K) (𝓞 D.L) (AlgEquiv.restrictNormalHom K σ'⁻¹ • x) =
        σ'⁻¹ • algebraMap (𝓞 K) (𝓞 D.L) x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply K σ'⁻¹ x.val)
    rw [← ex, key x, map_inv]
    rfl
  have hP : (primeAbove D.L e).IsPrime := inferInstance
  have hl : (primeAbove D.L e).LiesOver (primeOver K e).asIdeal :=
    primeBelow_liesOver K (primeAbove D.L e) e
  obtain ⟨τ, hτ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy K D.L (primeOver K e)
    (σ' • primeAbove D.L e) (primeAbove D.L e) (hP.smul σ') hl' hP hl
  have hτ' : (K.fixingSubgroupEquiv.symm τ).1 ∈ K.fixingSubgroup :=
    (K.fixingSubgroupEquiv.symm τ).2
  have hstab : (K.fixingSubgroupEquiv.symm τ).1 * σ' ∈ decomposition D.L (.inl e) := by
    change _ ∈ MulAction.stabilizer Gal(D.L/D.F) (primeAbove D.L e)
    rw [MulAction.mem_stabilizer_iff, mul_smul, smul_ideal_fixing, hτ]
  have hσK : σ' ∈ K.fixingSubgroup := by
    have h := K.fixingSubgroup.mul_mem (inv_mem hτ') (hsplit _ hstab)
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at h
  rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
  exact hσK

theorem ord_inv_unit {K : Type} [Field K] [NumberField K] (w : PrimeIdeal K) (x : Kˣ) :
    ord w x⁻¹ = -ord w x := by
  have h := ord_mul_unit w x x⁻¹
  rw [mul_inv_cancel, ord_one_unit] at h
  linarith

variable {fr : Shape D d m} {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} {z : Xi D d.lattice (m - 2)}
  {rec : GridRecord D m}

theorem isTransversal_out (N : Subgroup Gal(D.L/D.F)) :
    IsTransversal N (fun c : Gal(D.L/D.F) ⧸ N => Quotient.out c) :=
  fun c => QuotientGroup.out_eq' c

section Config

theorem controlAt_not {e : PrimeIdeal D.F} (he : ¬ IsEndpointPrime fr P₀ P₁ e) :
    controlAt fr z rec P₀ P₁ e = 0 := by
  unfold controlAt
  rw [dite_eq_right fun h => he h.2]

theorem controlField_normal (hc : IsControlConfiguration fr P₀ P₁) :
    (controlField fr P₀ P₁).fixingSubgroup.Normal := by
  have : IsGalois D.F D.L := {}
  exact (InfiniteGalois.normal_iff_isGalois _).mpr hc.isGalois

theorem mem_fixing_of_split {e : PrimeIdeal D.F} (he : IsEndpointPrime fr P₀ P₁ e)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L e).inertia Gal(D.L/D.F)) :
    g ∈ (controlField fr P₀ P₁).fixingSubgroup :=
  he.2.2 g (Ideal.inertia_le_stabilizer _ hg)

variable (hc : IsControlConfiguration fr P₀ P₁)
  [NumberField (controlField fr P₀ P₁)]
  [Fintype (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)]
include hc

theorem controlAt_eq {e : PrimeIdeal D.F} (he : IsEndpointPrime fr P₀ P₁ e) :
    controlAt fr z rec P₀ P₁ e = kummerTransfer (controlField fr P₀ P₁)
      (fun c => Quotient.out c) (prefixXiAct fr P₀ P₁)
      (algebraMap (controlField fr P₀ P₁) D.L (endpointUnit fr P₀ P₁ rec e).val) z := by
  unfold controlAt
  rw [dite_eq_left ⟨hc, he⟩]
  congr
  exact Subsingleton.elim _ _

theorem controlAt_isLocallyConstant (e : PrimeIdeal D.F) :
    IsLocallyConstant (controlAt fr z rec P₀ P₁ e) := by
  by_cases he : IsEndpointPrime fr P₀ P₁ e
  · rw [controlAt_eq hc he]
    have := controlField_normal hc
    exact isLocallyConstant_kummerTransfer _ z hc.isOpen
  · rw [controlAt_not he]
    exact IsLocallyConstant.const 0

variable (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
include hζ

theorem controlAt_cocycle (e : PrimeIdeal D.F) :
    IsCocycle (prefixXiAct fr P₀ P₁) (controlAt fr z rec P₀ P₁ e) := by
  by_cases he : IsEndpointPrime fr P₀ P₁ e
  · rw [controlAt_eq hc he]
    exact kummerTransfer_cocycle _ z hζ hc.roots ((map_ne_zero _).mpr (Units.ne_zero _))
      (endpointUnit fr P₀ P₁ rec e).val.2 hc.distrib hc.trivial xi_torsion
      (isTransversal_out _)
  · rw [controlAt_not he]
    intro g h
    simp only [Pi.zero_apply, act_zero hc.distrib, add_zero]

theorem controlAt_sub {e e' : PrimeIdeal D.F} (he : IsEndpointPrime fr P₀ P₁ e)
    (he' : IsEndpointPrime fr P₀ P₁ e') (g : Gal(D.L/D.F)) :
    controlAt fr z rec P₀ P₁ e' g - controlAt fr z rec P₀ P₁ e g =
      kummerTransfer (controlField fr P₀ P₁) (fun c => Quotient.out c) (prefixXiAct fr P₀ P₁)
        (algebraMap (controlField fr P₀ P₁) D.L
          (endpointUnit fr P₀ P₁ rec e' * (endpointUnit fr P₀ P₁ rec e)⁻¹).val) z g := by
  rw [controlAt_eq hc he, controlAt_eq hc he']
  exact kummerTransfer_sub _ hζ hc.roots hc.distrib xi_torsion (isTransversal_out _) _ _ z g

open scoped Classical in
theorem transfer_inertia_zero {e e' : PrimeIdeal D.F} (y : (controlField fr P₀ P₁)ˣ)
    (hy : ∀ w, ((ord w y : ℤ) : ZMod D.p) =
      (if w = primeOver (controlField fr P₀ P₁) e' then 1 else 0) -
        (if w = primeOver (controlField fr P₀ P₁) e then 1 else 0))
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hqP : ∀ i, q ≠ P₀ i ∧ q ≠ P₁ i) (hqe : q ≠ e) (hqe' : q ≠ e')
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    kummerTransfer (controlField fr P₀ P₁) (fun c => Quotient.out c) (prefixXiAct fr P₀ P₁)
      (algebraMap (controlField fr P₀ P₁) D.L y.val) z g = 0 := by
  have := controlField_normal hc
  refine kummerTransfer_inertia_zero _ z hζ hc.distrib y hpq (hc.unramified q hq hqP)
    (fun w hw => ?_) hg
  have hne : ∀ e₁ : PrimeIdeal D.F, q ≠ e₁ → w ≠ primeOver (controlField fr P₀ P₁) e₁ := by
    intro e₁ hq₁ hw₁
    have h1 : (primeOver (controlField fr P₀ P₁) e₁).asIdeal.LiesOver e₁.asIdeal :=
      primeBelow_liesOver_base _ _ e₁
    rw [← hw₁] at h1
    exact hq₁ (IsDedekindDomain.HeightOneSpectrum.ext (hw.over.trans h1.over.symm))
  have h := hy w
  rw [ite_eq_right (hne e' hqe'), ite_eq_right (hne e hqe), sub_self] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h

open scoped Classical in
theorem transfer_tame {e e' : PrimeIdeal D.F} (y : (controlField fr P₀ P₁)ˣ)
    (hy : ∀ w, ((ord w y : ℤ) : ZMod D.p) =
      (if w = primeOver (controlField fr P₀ P₁) e' then 1 else 0) -
        (if w = primeOver (controlField fr P₀ P₁) e then 1 else 0))
    (hee : e ≠ e') (he' : IsEndpointPrime fr P₀ P₁ e') (hpe : (D.p : 𝓞 D.F) ∉ e'.asIdeal)
    (hτ : IsNormalisedTame D.p D.F D.L (zetaL D) e' (selTau D e')) (π : D.Fˣ)
    (hπ : ord e' π = 1) :
    kummerTransfer (controlField fr P₀ P₁) (fun c => Quotient.out c) (prefixXiAct fr P₀ P₁)
      (algebraMap (controlField fr P₀ P₁) D.L y.val) z (selTau D e') = z := by
  have := controlField_normal hc
  have := hc.isGalois
  have hne : ∀ e₁ : PrimeIdeal D.F, ∀ w : PrimeIdeal (controlField fr P₀ P₁),
      w.asIdeal.LiesOver e'.asIdeal → e' ≠ e₁ → w ≠ primeOver (controlField fr P₀ P₁) e₁ := by
    intro e₁ w hw hq₁ hw₁
    have h1 : (primeOver (controlField fr P₀ P₁) e₁).asIdeal.LiesOver e₁.asIdeal :=
      primeBelow_liesOver_base _ _ e₁
    rw [← hw₁] at h1
    exact hq₁ (IsDedekindDomain.HeightOneSpectrum.ext (hw.over.trans h1.over.symm))
  refine kummerTransfer_tame _ z hζ hc.roots hc.distrib (isTransversal_out _) hc.trivial y hpe
    hτ (mem_fixing_of_split he' hτ.1) (stabilizer_trivial_of_splitIn _ he'.2.2) π hπ ?_ ?_
  · have h := hy (primeOver (controlField fr P₀ P₁) e')
    have hn : primeOver (controlField fr P₀ P₁) e' ≠ primeOver (controlField fr P₀ P₁) e :=
      fun h' => hee (primeOver_injective _ h').symm
    rw [ite_eq_left rfl, ite_eq_right hn, sub_zero] at h
    exact h
  · intro w hw hw'
    have h := hy w
    have hw'' : w ≠ primeOver (controlField fr P₀ P₁) e' := hw'
    rw [ite_eq_right hw'', ite_eq_right (hne e w hw (Ne.symm hee)), sub_self] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h

end Config

open scoped Classical in
theorem ord_endpointQuotient [NumberField (controlField fr P₀ P₁)] {e e' e₀ : PrimeIdeal D.F}
    (h : basePrime fr P₀ P₁ rec e = some e₀) (h' : basePrime fr P₀ P₁ rec e' = some e₀)
    (w : PrimeIdeal (controlField fr P₀ P₁)) :
    ((ord w (endpointUnit fr P₀ P₁ rec e' * (endpointUnit fr P₀ P₁ rec e)⁻¹) : ℤ) :
        ZMod D.p) =
      (if w = primeOver (controlField fr P₀ P₁) e' then 1 else 0) -
        (if w = primeOver (controlField fr P₀ P₁) e then 1 else 0) := by
  rw [ord_mul_unit, ord_inv_unit, Int.cast_add, Int.cast_neg, ord_endpointUnit h',
    ord_endpointUnit h]
  ring

end B0199.Moment.Means
