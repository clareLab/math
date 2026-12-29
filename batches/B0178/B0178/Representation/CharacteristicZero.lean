module

public import B0178.Representation.LinearForms
public import B0178.Representation.RowSpace
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

noncomputable section

namespace B0178

open TrivSqZeroExt Polynomial Submodule

def derivationOfDualNumber {E : Type} [Field E] (ψ : E →+* TrivSqZeroExt E E)
    (hψ : ∀ a, (ψ a).fst = a) : Derivation ℤ E E :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => (ψ a).snd
      map_zero' := by simp
      map_add' := fun a b => by simp [snd_add] }) fun a b => by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul,
      snd_mul, hψ, smul_eq_mul, op_smul_eq_mul]
    ring

theorem derivationOfDualNumber_apply {E : Type} [Field E] (ψ : E →+* TrivSqZeroExt E E)
    (hψ : ∀ a, (ψ a).fst = a) (a : E) : derivationOfDualNumber ψ hψ a = (ψ a).snd :=
  rfl

def derivationOfAlgebraMap {K L : Type} [Field K] [Field L] [Algebra K L]
    (D : Derivation ℤ L L) (hD : ∀ k : K, D (algebraMap K L k) = 0) : Derivation K L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun k a => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, hD, mul_zero,
          add_zero, Algebra.algebraMap_self] }
    fun a b => D.leibniz a b

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_derivation_of_algebraicIndependent {K L : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [Algebra.EssFiniteType K L] {ι : Type} [DecidableEq ι] {y : ι → L}
    (hy : AlgebraicIndependent K y) (i : ι) :
    ∃ D : Derivation K L L, ∀ j, D (y j) = if j = i then 1 else 0 := by
  classical
  have hs : AlgebraicIndepOn K id (Set.range y) := hy.to_subtype_range
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  set S : Set L := Set.range ((↑) : t → L)
  set E := IntermediateField.adjoin K S
  set A := Algebra.adjoin K S
  have : Algebra.IsAlgebraic E L := ht.isAlgebraic_field
  have : Algebra.EssFiniteType E L := Algebra.EssFiniteType.of_comp K E L
  have : Module.Finite E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let g : t → TrivSqZeroExt E E := fun u =>
    inl ⟨u, IntermediateField.subset_adjoin K S ⟨u, rfl⟩⟩ +
      (if (u : L) = y i then inr 1 else 0)
  let ψ₀ : A →ₐ[K] TrivSqZeroExt E E :=
    (MvPolynomial.aeval g).comp ht.1.aevalEquiv.symm.toAlgHom
  have hcomp : (TrivSqZeroExt.fstHom K E E).comp (MvPolynomial.aeval g) =
      (IsScalarTower.toAlgHom K A E).comp ht.1.aevalEquiv.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro u
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
    apply Subtype.ext
    change ((g u).fst : L) = ((ht.1.aevalEquiv (MvPolynomial.X u) : A) : L)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
    simp only [g, fst_add, fst_inl]
    split_ifs <;> simp
  have hfst : ∀ a : A, (ψ₀ a).fst = algebraMap A E a := by
    intro a
    have := congrArg (fun f => f (ht.1.aevalEquiv.symm a)) hcomp
    simpa [ψ₀] using this
  have hunit : ∀ z : nonZeroDivisors A, IsUnit (ψ₀.toRingHom z) := by
    intro z
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, isUnit_iff_isUnit_fst, hfst]
    exact IsLocalization.map_units E z
  let ψ : E →+* TrivSqZeroExt E E := IsLocalization.lift (M := nonZeroDivisors A) hunit
  have hψa : ∀ a : A, ψ (algebraMap A E a) = ψ₀ a := fun a => IsLocalization.lift_eq hunit a
  have hψ : ∀ e : E, (ψ e).fst = e := by
    have h : (TrivSqZeroExt.fstHom K E E).toRingHom.comp ψ = RingHom.id E := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      ext a
      simp [hψa, hfst]
    intro e
    exact RingHom.congr_fun h e
  let D₀ := derivationOfDualNumber ψ hψ
  have hD₀t : ∀ u : t, D₀ ⟨u, IntermediateField.subset_adjoin K S ⟨u, rfl⟩⟩ =
      if (u : L) = y i then 1 else 0 := by
    intro u
    have h1 : (⟨u, IntermediateField.subset_adjoin K S ⟨u, rfl⟩⟩ : E) =
        algebraMap A E (ht.1.aevalEquiv (MvPolynomial.X u)) := by
      apply Subtype.ext
      change (u : L) = ((ht.1.aevalEquiv (MvPolynomial.X u) : A) : L)
      rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
    rw [derivationOfDualNumber_apply, h1, hψa]
    change ((MvPolynomial.aeval g) (ht.1.aevalEquiv.symm
      (ht.1.aevalEquiv (MvPolynomial.X u)))).snd = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
    simp only [g, snd_add, snd_inl, zero_add]
    split_ifs <;> simp
  have hD₀K : ∀ k : K, D₀ (algebraMap K E k) = 0 := by
    intro k
    rw [derivationOfDualNumber_apply, IsScalarTower.algebraMap_apply K A E, hψa,
      AlgHom.commutes]
    rfl
  let _ : Differential E := ⟨D₀⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let _ : Differential L := Differential.differentialFiniteDimensional E L
  have : DifferentialAlgebra E L := Differential.differentialAlgebraFiniteDimensional
  have hD₁ : ∀ e : E, (Differential.deriv : Derivation ℤ L L) (algebraMap E L e) =
      algebraMap E L (D₀ e) := fun e => DifferentialAlgebra.deriv_algebraMap e
  refine ⟨derivationOfAlgebraMap Differential.deriv (fun k => ?_), fun j => ?_⟩
  · rw [IsScalarTower.algebraMap_apply K E L, hD₁, hD₀K, map_zero]
  · have hyj : y j ∈ t := hst ⟨j, rfl⟩
    have hj : y j = algebraMap E L ⟨y j, IntermediateField.subset_adjoin K S ⟨⟨y j, hyj⟩, rfl⟩⟩ :=
      rfl
    change (Differential.deriv : Derivation ℤ L L) (y j) = _
    rw [hj, hD₁, hD₀t ⟨y j, hyj⟩]
    by_cases hji : j = i
    · subst hji
      simp
    · have hne : y j ≠ y i := fun h => hji (hy.injective h)
      simp [hne, hji]

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem D_mem_span_of_mem_adjoin (S : Set L) {c : L} (hc : c ∈ Algebra.adjoin K S) :
    KaehlerDifferential.D K L c ∈ span L (KaehlerDifferential.D K L '' S) := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [Derivation.leibniz]; exact add_mem (smul_mem _ _ hy) (smul_mem _ _ hx)

theorem D_aeval_sub_mem (S : Set L) (p : (Algebra.adjoin K S)[X]) (z : L) :
    KaehlerDifferential.D K L (aeval z p) -
        aeval z (derivative p) • KaehlerDifferential.D K L z ∈
      span L (KaehlerDifferential.D K L '' S) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_smul]
    convert add_mem hp hq using 1
    abel
  | monomial n a =>
    have ha := D_mem_span_of_mem_adjoin S a.2
    have h : KaehlerDifferential.D K L (aeval z (monomial n a)) -
        aeval z (derivative (monomial n a)) • KaehlerDifferential.D K L z =
          z ^ n • KaehlerDifferential.D K L (a : L) := by
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow, map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul L, mul_smul,
        mul_smul]
      simp only [smul_smul, add_sub_cancel_left]
      rfl
    rw [h]
    exact smul_mem _ _ ha

theorem D_mem_span_of_isAlgebraic [CharZero K] (S : Set L) {z : L}
    (hz : IsAlgebraic (Algebra.adjoin K S) z) :
    KaehlerDifferential.D K L z ∈ span L (KaehlerDifferential.D K L '' S) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hex : ∃ n, ∃ p : (Algebra.adjoin K S)[X], p.natDegree = n ∧ p ≠ 0 ∧ aeval z p = 0 := by
    obtain ⟨p, hp, hpz⟩ := hz
    exact ⟨_, p, rfl, hp, hpz⟩
  obtain ⟨p, hpn, hp0, hpz⟩ := Nat.find_spec hex
  have hmin : ∀ q : (Algebra.adjoin K S)[X], q ≠ 0 → aeval z q = 0 →
      Nat.find hex ≤ q.natDegree := fun q hq hqz => Nat.find_min' hex ⟨q, rfl, hq, hqz⟩
  have hpos : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, aeval_C] at hpz
    apply hp0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    have : p.coeff 0 = 0 := Subtype.ext hpz
    rw [this, map_zero]
  have hd : derivative p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff (p.natDegree - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)] at hc
    have hL : ((p.coeff p.natDegree : L)) * (((p.natDegree - 1 : ℕ) : L) + 1) = 0 := by
      have := congrArg (fun a : Algebra.adjoin K S => (a : L)) hc
      simpa using this
    rcases mul_eq_zero.1 hL with h | h
    · exact hp0 (leadingCoeff_eq_zero.1 (Subtype.ext h))
    · have : (((p.natDegree - 1 + 1 : ℕ)) : L) = 0 := by rw [Nat.cast_succ]; exact h
      rw [Nat.cast_eq_zero] at this
      omega
  have hu : aeval z (derivative p) ≠ 0 := by
    intro h0
    have := hmin _ hd h0
    have := natDegree_derivative_lt hpos
    omega
  have hmem := D_aeval_sub_mem S p z
  rw [hpz, map_zero, zero_sub] at hmem
  have := smul_mem (span L (KaehlerDifferential.D K L '' S)) (-(aeval z (derivative p))⁻¹) hmem
  rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hu, one_smul] at this

theorem algebraicIndepOn_iff_linearIndepOn_D [CharZero K] [Algebra.EssFiniteType K L]
    {ι : Type} (y : ι → L) {I : Set ι} (hI : I.Finite) :
    AlgebraicIndepOn K y I ↔ LinearIndepOn L (fun j => KaehlerDifferential.D K L (y j)) I := by
  classical
  constructor
  · intro h
    rw [LinearIndepOn, linearIndependent_iff']
    intro s g hg i hi
    obtain ⟨D, hD⟩ := exists_derivation_of_algebraicIndependent h i
    have := congrArg D.liftKaehlerDifferential hg
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, hD, map_zero,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, ite_true] at this
    exact this
  · intro h
    by_contra hn
    obtain ⟨J, hJ⟩ := Set.Finite.exists_maximal
      (s := {J : Set ι | J ⊆ I ∧ AlgebraicIndepOn K y J}) (hI.finite_subsets.subset
        fun J hJ => hJ.1) ⟨∅, Set.empty_subset I, algebraicIndependent_empty_type⟩
    obtain ⟨⟨hJI, hJ⟩, hmax⟩ := hJ
    have hne : ¬ I ⊆ J := fun h' => hn (Set.Subset.antisymm hJI h' ▸ hJ)
    obtain ⟨e, heI, heJ⟩ := Set.not_subset.1 hne
    have halg : IsAlgebraic (Algebra.adjoin K (y '' J)) (y e) := by
      by_contra ht
      have hins := hmax ⟨Set.insert_subset heI hJI, (AlgebraicIndepOn.insert_iff heJ).2 ⟨hJ, ht⟩⟩
        (Set.subset_insert e J)
      exact heJ (hins (Set.mem_insert e J))
    have hspan := D_mem_span_of_isAlgebraic (y '' J) halg
    rw [Set.image_image] at hspan
    exact ((linearIndepOn_insert heJ).1 (h.mono (Set.insert_subset heI hJI))).2 hspan

theorem zero_mem_linearCharacteristicSet {α : Type} [Finite α] {M : Matroid α}
    (h : 0 ∈ algebraicCharacteristicSet M) : 0 ∈ linearCharacteristicSet M := by
  classical
  obtain ⟨K, _, hK, H, _, _, x, hx⟩ := h
  have : CharP K 0 := hK ▸ ringChar.charP K
  have : CharZero K := CharP.charP_to_charZero K
  set L := IntermediateField.adjoin K (Set.range x)
  let x' : α → L := fun e => ⟨x e, IntermediateField.subset_adjoin K _ ⟨e, rfl⟩⟩
  have hx' : ∀ I : Set α, M.Indep I ↔ AlgebraicIndepOn K x' I := by
    intro I
    rw [hx I]
    constructor
    · intro hI
      exact AlgebraicIndependent.of_comp (x := fun i : I => x' i) L.val hI
    · intro hI
      exact AlgebraicIndependent.map' (f := L.val) (x := fun i : I => x' i) hI
        Subtype.val_injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  set ω : α → KaehlerDifferential K L := fun e => KaehlerDifferential.D K L (x' e)
  set W := span L (Set.range ω)
  have : FiniteDimensional L W := FiniteDimensional.span_of_finite L (Set.finite_range ω)
  set b := Module.finBasis L W
  let ω' : α → W := fun e => ⟨ω e, subset_span ⟨e, rfl⟩⟩
  refine ⟨L, inferInstance, Module.finrank L W, fun e => b.equivFun (ω' e), ringChar.eq_zero,
    fun I => ?_⟩
  rw [hx' I, algebraicIndepOn_iff_linearIndepOn_D x' (Set.toFinite I)]
  change LinearIndependent L (fun j : I => ω j) ↔ _
  have h1 : (fun j : I => ω j) = W.subtype ∘ fun j : I => ω' j := rfl
  have h2 : (fun j : I => b.equivFun (ω' j)) = b.equivFun.toLinearMap ∘ fun j : I => ω' j := rfl
  rw [h1, h2, LinearMap.linearIndependent_iff _ (Submodule.ker_subtype W),
    LinearMap.linearIndependent_iff _ (LinearEquiv.ker _)]

theorem zero_mem_algebraicCharacteristicSet_iff {α : Type} [Finite α] (M : Matroid α) :
    0 ∈ algebraicCharacteristicSet M ↔ 0 ∈ linearCharacteristicSet M :=
  ⟨zero_mem_linearCharacteristicSet,
    fun h => linearCharacteristicSet_subset_algebraicCharacteristicSet M h⟩

theorem zero_mem_algebraicCharacteristicSet_dual_iff {α : Type} [Fintype α] [DecidableEq α]
    {M : Matroid α} (hE : M.E = Set.univ) :
    0 ∈ algebraicCharacteristicSet M✶ ↔ 0 ∈ algebraicCharacteristicSet M := by
  rw [zero_mem_algebraicCharacteristicSet_iff, zero_mem_algebraicCharacteristicSet_iff,
    linearCharacteristicSet_dual hE]

end B0178
