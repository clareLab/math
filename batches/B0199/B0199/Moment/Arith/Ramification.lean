module

public import B0199.Moment.Arith.EnlargedConditions
public import B0198.RamifiedCharacters.Arithmetic.InertiaField
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField

section Fields

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem fixingSubgroup_fixedField_of_isOpen (N : Subgroup Gal(L/F))
    (hN : IsOpen (N : Set Gal(L/F))) : (fixedField N).fixingSubgroup = N :=
  InfiniteGalois.fixingSubgroup_fixedField
    { toSubgroup := N, isClosed' := Subgroup.isClosed_of_isOpen N hN }

theorem finiteDimensional_fixedField_of_isOpen (N : Subgroup Gal(L/F))
    (hN : IsOpen (N : Set Gal(L/F))) : FiniteDimensional F (fixedField N) := by
  refine (InfiniteGalois.isOpen_iff_finite _).mp ?_
  change IsOpen ((fixedField N).fixingSubgroup : Set Gal(L/F))
  rw [fixingSubgroup_fixedField_of_isOpen N hN]
  exact hN

theorem isGalois_fixedField_of_isOpen (N : Subgroup Gal(L/F))
    (hN : IsOpen (N : Set Gal(L/F))) [hn : N.Normal] : IsGalois F (fixedField N) := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ?_
  rw [fixingSubgroup_fixedField_of_isOpen N hN]
  exact hn

omit [IsAlgClosure F L] in
theorem inertia_le_fixingSubgroup (B : IntermediateField F L) [NumberField B] [IsGalois F B]
    (q : PrimeIdeal F) (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver q.asIdeal]
    (he : (P.under (𝓞 B)).ramificationIdx (𝓞 F) = 1) :
    P.inertia Gal(L/F) ≤ B.fixingSubgroup := by
  intro g hg
  rw [← IntermediateField.restrictNormalHom_ker]
  let w : PrimeIdeal B := ⟨P.under (𝓞 B), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  have mem : AlgEquiv.restrictNormalHom B g ∈ w.asIdeal.inertia Gal(B/F) := by
    refine Ideal.mem_inertia.mpr fun x => ?_
    have hx : algebraMap (𝓞 B) (𝓞 L) (AlgEquiv.restrictNormalHom B g • x) =
        g • algebraMap (𝓞 B) (𝓞 L) x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply B g x.val)
    change _ ∈ P.under (𝓞 B)
    rw [Ideal.mem_under, map_sub, hx]
    exact Ideal.mem_inertia.mp hg _
  have hcard : Nat.card (w.asIdeal.inertia Gal(B/F)) = 1 := by
    rw [B0198.RamifiedCharacters.inertia_card (K := F) Gal(B/F) w]
    exact he
  have hbot := (Subgroup.card_eq_one).mp hcard
  rw [hbot] at mem
  exact mem

omit [IsAlgClosure F L] in
theorem ramificationIdx_eq_one_of_not_mem (B : IntermediateField F L) [NumberField B]
    (q : PrimeIdeal F) (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver q.asIdeal]
    (hq : algebraMap ℤ (𝓞 F) (discr B) ∉ q.asIdeal) :
    (P.under (𝓞 B)).ramificationIdx (𝓞 F) = 1 := by
  set I : Ideal ℤ := q.asIdeal.under ℤ with hI
  have hIne : I ≠ ⊥ := Ideal.IsIntegral.under_ne_bot ℤ q.ne_bot
  have hℓ := Submodule.IsPrincipal.prime_generator_of_isPrime I hIne
  set ℓ := Submodule.IsPrincipal.generator I with hℓdef
  have hspan : Ideal.span {ℓ} = I := Ideal.span_singleton_generator I
  have hnd : ¬ ℓ ∣ discr B := by
    intro h
    apply hq
    have hmem : discr B ∈ I := by
      rw [← hspan]
      exact Ideal.mem_span_singleton.mpr h
    exact Ideal.mem_comap.mp hmem
  set P' : Ideal (𝓞 B) := P.under (𝓞 B) with hP'
  have hP'q : P'.LiesOver q.asIdeal := Ideal.LiesOver.tower_bot P P' q.asIdeal
  have hqI : q.asIdeal.LiesOver I := ⟨rfl⟩
  have hP'ℓ : P'.LiesOver (Ideal.span {ℓ}) := by
    rw [hspan]
    exact Ideal.LiesOver.trans P' q.asIdeal I
  have hP'ne : P' ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot P'
  have hmax : P'.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP'ne
  have hunr := (NumberField.not_dvd_discr_iff_forall_liesOver B (𝓞 B) hℓ).mp hnd P' hmax hP'ℓ
  have h1 : P'.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one P' ℤ
  have htower := Ideal.ramificationIdx_tower (R := ℤ) q.asIdeal P'
  rw [h1] at htower
  exact Nat.eq_one_of_mul_eq_one_left htower.symm

theorem finite_not_inertia_le (N : Subgroup Gal(L/F)) (hN : IsOpen (N : Set Gal(L/F)))
    [N.Normal] : {q : PrimeIdeal F | ¬ (primeAbove L q).inertia Gal(L/F) ≤ N}.Finite := by
  have := finiteDimensional_fixedField_of_isOpen N hN
  have : NumberField (fixedField N) := NumberField.of_module_finite F (fixedField N)
  have := isGalois_fixedField_of_isOpen N hN
  set d := algebraMap ℤ (𝓞 F) (discr (fixedField N)) with hd
  have hd0 : d ≠ 0 := by
    rw [hd, map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 F))]
    exact discr_ne_zero _
  have hspan : Ideal.span {d} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hspan).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq] at hq ⊢
  rw [Ideal.dvd_span_singleton]
  by_contra hmem
  apply hq
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have he := ramificationIdx_eq_one_of_not_mem (fixedField N) q (primeAbove L q) hmem
  have hle := inertia_le_fixingSubgroup (fixedField N) q (primeAbove L q) he
  rwa [fixingSubgroup_fixedField_of_isOpen N hN] at hle

end Fields

end B0199.Moment.Arith
