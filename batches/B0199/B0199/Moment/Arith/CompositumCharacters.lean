module

public import B0199.Moment.Arith.SchreierBound
public import B0198.Moment.Arith.SplitPrimes
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction
public import B0198.RamifiedCharacters.Arithmetic.ClassGroupPowers
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open B0198.RamifiedCharacters
open scoped Pointwise Classical

theorem isLocallyConstant_of_open_ker {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] (f : G →* H) (N : Subgroup G) (hNo : IsOpen (N : Set G))
    (hN : ∀ g ∈ N, f g = 1) : IsLocallyConstant f := by
  refine IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun x => ?_
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h1 : (fun g => y⁻¹ * g) ⁻¹' (N : Set G) ∈ nhds y := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    show (N : Set G) ∈ nhds (y⁻¹ * y)
    rw [inv_mul_cancel]
    exact hNo.mem_nhds N.one_mem
  refine Filter.mem_of_superset h1 fun g hg => ?_
  have e : f (y⁻¹ * g) = 1 := hN _ hg
  rw [map_mul, map_inv, inv_mul_eq_one] at e
  show f g = f x
  rw [← e]
  exact hy

variable {p : ℕ} [Fact p.Prime]
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] in
theorem liesOver_smul {K : IntermediateField F L} [NumberField K] (q : PrimeIdeal K)
    (P : Ideal (𝓞 L)) [P.LiesOver q.asIdeal] (s : Gal(L/K)) : (s • P).LiesOver q.asIdeal := by
  constructor
  ext x
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have fix : s⁻¹ • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext ((s⁻¹).commutes x.val)
  rw [fix]
  exact Ideal.mem_of_liesOver P q.asIdeal x

omit [Fact p.Prime] in
theorem continuous_fixingSubgroupEquiv (T : IntermediateField F L) [FiniteDimensional F T] :
    Continuous T.fixingSubgroupEquiv := by
  have : IsAlgClosure T L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) T⟩
  exact Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := T.fixingSubgroupEquiv.symm.toEquiv) (continuous_restriction T)

variable (p) in
def unramifiedPChars (T : IntermediateField F L) (A : Finset (PrimeIdeal F)) :=
  {ψ : Gal(L/T) →* Multiplicative (ZMod p) // IsLocallyConstant ψ ∧
    ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      ∀ g ∈ Q.inertia Gal(L/T), ψ g = 1}

theorem unramifiedPChars_card_le (K₀ T : IntermediateField F L) [FiniteDimensional F K₀]
    [NumberField K₀] [IsGalois F K₀] [FiniteDimensional F T] [IsGalois F T]
    (hμ : ∃ ζ : K₀, IsPrimitiveRoot ζ p) (hle : K₀ ≤ T) {s : ℕ}
    (hdeg : Module.finrank F T = p ^ s * Module.finrank F K₀) (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup) :
    Finite (unramifiedPChars p T A) ∧ Nat.card (unramifiedPChars p T A) ≤
      p ^ (1 + (powerClassSet p K₀ ∅).ncard * p ^ (Module.finrank F K₀ * A.card) * p ^ s) := by
  have : IsAlgClosure K₀ L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K₀⟩
  let ρ : Gal(L/K₀) →* Gal(L/F) :=
    K₀.fixingSubgroup.subtype.comp K₀.fixingSubgroupEquiv.symm.toMonoidHom
  have hρc : Continuous ρ := continuous_subtype_val.comp (continuous_restriction K₀)
  have hρx : ∀ (σ : Gal(L/K₀)) (x : 𝓞 L), ρ σ • x = σ • x := fun σ x => RingOfIntegers.ext rfl
  let N : Subgroup Gal(L/K₀) := T.fixingSubgroup.comap ρ
  have hrange : ρ.range = K₀.fixingSubgroup := by
    ext g
    constructor
    · rintro ⟨σ, rfl⟩
      exact (K₀.fixingSubgroupEquiv.symm σ).property
    · intro hg
      refine ⟨K₀.fixingSubgroupEquiv ⟨g, hg⟩, ?_⟩
      show ((K₀.fixingSubgroupEquiv.symm (K₀.fixingSubgroupEquiv ⟨g, hg⟩)) : Gal(L/F)) = g
      rw [MulEquiv.symm_apply_apply]
  have hcard : Nat.card (Gal(L/K₀) ⧸ N) = p ^ s := by
    show N.index = p ^ s
    rw [Subgroup.index_comap, hrange]
    have h2 := Subgroup.relIndex_mul_index (IntermediateField.fixingSubgroup_le hle)
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
      ← IntermediateField.finrank_eq_fixingSubgroup_index, hdeg] at h2
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h2
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : Finite (Gal(L/K₀) ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hp : IsPGroup p (Gal(L/K₀) ⧸ N) := IsPGroup.of_card hcard
  have hNopen : IsOpen (N : Set Gal(L/K₀)) := T.fixingSubgroup_isOpen.preimage hρc
  let π := QuotientGroup.mk' N
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  have hπc : IsLocallyConstant π := isLocallyConstant_of_open_ker π N hNopen fun g hg => by
    rw [← MonoidHom.mem_ker, hker]
    exact hg
  let T₀ := B0198.Moment.Arith.primesAbove K₀ A
  have hincl : absoluteInertia T₀ (primeAbove L) ⊆ π.ker := by
    rintro σ ⟨q, hq', hi⟩
    rw [hker]
    show ρ σ ∈ T.fixingSubgroup
    have hq : B0198.Moment.Arith.primeBelow K₀ q ∉ A := fun h =>
      hq' ((B0198.Moment.Arith.mem_primesAbove K₀ A q).mpr h)
    obtain ⟨prime, lies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
    have lies' := Ideal.LiesOver.trans (primeAbove L q) q.asIdeal
      (B0198.Moment.Arith.primeBelow K₀ q).asIdeal
    refine hA _ hq (primeAbove L q) prime lies' ?_
    rw [Ideal.mem_inertia] at hi ⊢
    intro x
    rw [hρx]
    exact hi x
  obtain ⟨hfin₀, hbound₀⟩ := absolute_pCharacters_le (L := L) hμ T₀
  obtain ⟨hfin, hbound⟩ := schreier_bound_p π (absoluteInertia T₀ (primeAbove L)) hp
    (QuotientGroup.mk'_surjective N) hπc hincl hfin₀
  let r := T.fixingSubgroupEquiv
  have hr : Continuous r := continuous_fixingSubgroupEquiv T
  have hmemT : ∀ x : π.ker, ρ x.val ∈ T.fixingSubgroup := fun x =>
    (QuotientGroup.eq_one_iff (N := N) x.val).mp (MonoidHom.mem_ker.mp x.property)
  let Φ : π.ker →* Gal(L/T) :=
    { toFun := fun x => r ⟨ρ x.val, hmemT x⟩
      map_one' := by
        show r ⟨ρ 1, _⟩ = 1
        rw [← map_one r]
        exact congrArg r (Subtype.ext (map_one ρ))
      map_mul' := fun x y => by
        show r ⟨ρ (x * y).val, _⟩ = r ⟨ρ x.val, _⟩ * r ⟨ρ y.val, _⟩
        rw [← map_mul r]
        exact congrArg r (Subtype.ext (map_mul ρ x.val y.val)) }
  have hΦc : Continuous Φ :=
    hr.comp ((hρc.comp continuous_subtype_val).subtype_mk fun x => hmemT x)
  have hΦx : ∀ (x : π.ker) (y : 𝓞 L), Φ x • y = x.val • y := fun x y => RingOfIntegers.ext rfl
  have hΦs : Function.Surjective Φ := by
    intro g
    have hy := (r.symm g).property
    obtain ⟨σ, hσ⟩ : (r.symm g).val ∈ ρ.range := by
      rw [hrange]
      exact IntermediateField.fixingSubgroup_le hle hy
    have hσN : σ ∈ π.ker := MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff (N := N) σ).mpr
      (show ρ σ ∈ T.fixingSubgroup from hσ ▸ hy))
    refine ⟨⟨σ, hσN⟩, ?_⟩
    show r ⟨ρ σ, _⟩ = g
    rw [show (⟨ρ σ, hmemT ⟨σ, hσN⟩⟩ : T.fixingSubgroup) = r.symm g from Subtype.ext hσ,
      MulEquiv.apply_symm_apply]
  have hvan : ∀ (χ : unramifiedPChars p T A) (x : π.ker),
      x.val ∈ conjugates (absoluteInertia T₀ (primeAbove L)) → χ.val (Φ x) = 1 := by
    rintro χ x ⟨a, t, ⟨q, hq', hi⟩, he⟩
    have hq : B0198.Moment.Arith.primeBelow K₀ q ∉ A := fun h =>
      hq' ((B0198.Moment.Arith.mem_primesAbove K₀ A q).mpr h)
    obtain ⟨prime, lies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
    have ho : (a • primeAbove L q).LiesOver q.asIdeal := liesOver_smul q (primeAbove L q) a
    have ho' := Ideal.LiesOver.trans (a • primeAbove L q) q.asIdeal
      (B0198.Moment.Arith.primeBelow K₀ q).asIdeal
    have hin : x.val ∈ (a • primeAbove L q).inertia Gal(L/K₀) := by
      rw [Ideal.inertia_smul]
      exact ⟨t, hi, he.symm⟩
    refine χ.property.2 _ hq (a • primeAbove L q) (prime.smul a) ho' (Φ x) ?_
    rw [Ideal.mem_inertia] at hin ⊢
    intro y
    rw [hΦx]
    exact hin y
  let H := pCharacterGroup p (Subtype.val ⁻¹' conjugates (absoluteInertia T₀ (primeAbove L)) :
    Set π.ker)
  let m : unramifiedPChars p T A → H := fun χ =>
    ⟨fun x => Multiplicative.toAdd (χ.val (Φ x)),
      (χ.property.1.comp_continuous hΦc).comp _,
      fun x y => by
        show Multiplicative.toAdd (χ.val (Φ (x * y))) =
          Multiplicative.toAdd (χ.val (Φ x)) + Multiplicative.toAdd (χ.val (Φ y))
        rw [map_mul, map_mul, toAdd_mul],
      fun x hx => by
        show Multiplicative.toAdd (χ.val (Φ x)) = 0
        rw [hvan χ x hx, toAdd_one]⟩
  have minj : Function.Injective m := by
    intro χ ψ h
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    obtain ⟨x, rfl⟩ := hΦs g
    exact congrFun (congrArg (fun z : H => z.val) h) x
  have : Finite H := hfin
  refine ⟨Finite.of_injective m minj, ?_⟩
  have hT₀ : T₀.card ≤ Module.finrank F K₀ * A.card :=
    B0198.Moment.Arith.card_primesAbove_le K₀ A
  have hN₀ : Nat.card (pCharacterGroup p (absoluteInertia T₀ (primeAbove L))) ≤
      (powerClassSet p K₀ ∅).ncard * p ^ (Module.finrank F K₀ * A.card) :=
    hbound₀.trans ((ncard_powerClassSet_le T₀).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 hT₀)))
  calc Nat.card (unramifiedPChars p T A) ≤ Nat.card H := Nat.card_le_card_of_injective m minj
    _ ≤ _ := hbound
    _ ≤ _ := by
      rw [hcard]
      exact Nat.pow_le_pow_right hp0 (by gcongr)

omit [NumberField F] [IsAlgClosure F L] in
theorem fixes_root_of_unity (T : IntermediateField F L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (hζT : ζ ∈ T) (σ : Gal(L/T)) {u : L} (hu : u ^ p = 1) : σ u = u := by
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
  rw [map_pow]
  congr 1
  exact σ.commutes ⟨ζ, hζT⟩

theorem powerClassSet_le_unramified (T : IntermediateField F L) [NumberField T] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (hζT : ζ ∈ T) (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ A)
    (hfin : Finite (unramifiedPChars p T A)) :
    (powerClassSet p T ∅).ncard ≤ Nat.card (unramifiedPChars p T A) := by
  have : IsAlgClosure T L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) T⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp0.ne'
  have : NeZero p := ⟨hp0.ne'⟩
  have hcardμ : Nat.card (rootsOfUnity p L) = p := hζ.card_rootsOfUnity
  let e : rootsOfUnity p L ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hcardμ (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have hx : ∀ a : powerClassSet p T ∅, ∃ x : Tˣ, QuotientGroup.mk x = a.val ∧
      ∀ Q : PrimeIdeal T, (p : ℤ) ∣ ord Q x := fun a => by
    obtain ⟨x, hx, hv⟩ := a.property
    exact ⟨x, hx, fun Q => hv Q (Finset.notMem_empty Q)⟩
  choose x hxa hxv using hx
  have hr : ∀ a : powerClassSet p T ∅, ∃ r : L, r ^ p = algebraMap T L (x a).val := fun a =>
    IsAlgClosed.exists_pow_nat_eq _ hp0
  choose r hrp using hr
  have hr0 : ∀ a, r a ≠ 0 := fun a h => by
    have := hrp a
    rw [h, zero_pow hp0.ne', eq_comm, map_eq_zero_iff _ (algebraMap T L).injective] at this
    exact (x a).ne_zero this
  have hquot : ∀ a (σ : Gal(L/T)), (σ (r a) / r a) ^ p = 1 := fun a σ => by
    have h0 : algebraMap T L (x a).val ≠ 0 := by rw [← hrp]; exact pow_ne_zero p (hr0 a)
    rw [div_pow, ← map_pow, hrp, σ.commutes, div_self h0]
  have hquot0 : ∀ a (σ : Gal(L/T)), σ (r a) / r a ≠ 0 := fun a σ =>
    div_ne_zero ((map_ne_zero σ).mpr (hr0 a)) (hr0 a)
  have hmul : ∀ a (σ τ : Gal(L/T)), (σ * τ) (r a) / r a =
      (σ (r a) / r a) * (τ (r a) / r a) := fun a σ τ => by
    have h1 : τ (r a) = (τ (r a) / r a) * r a := by field_simp [hr0 a]
    rw [AlgEquiv.mul_apply, h1, map_mul, fixes_root_of_unity T hζ hζT σ (hquot a τ)]
    field_simp [hr0 a]
  let κ : powerClassSet p T ∅ → Gal(L/T) →* rootsOfUnity p L := fun a =>
    { toFun := fun σ => ⟨Units.mk0 _ (hquot0 a σ), by
        rw [mem_rootsOfUnity]
        ext
        simp [hquot a σ]⟩
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        show (1 : Gal(L/T)) (r a) / r a = 1
        rw [AlgEquiv.one_apply, div_self (hr0 a)]
      map_mul' := fun σ τ => by
        apply Subtype.ext
        apply Units.ext
        show (σ * τ) (r a) / r a = (σ (r a) / r a) * (τ (r a) / r a)
        exact hmul a σ τ }
  have hκfix : ∀ a σ, κ a σ = 1 ↔ σ (r a) = r a := fun a σ => by
    constructor
    · intro h
      have e1 := congrArg (fun u : rootsOfUnity p L => ((u : Lˣ) : L)) h
      simp only [κ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, OneMemClass.coe_one,
        Units.val_one] at e1
      exact (div_eq_one_iff_eq (hr0 a)).mp e1
    · intro h
      ext
      simp [κ, h, div_self (hr0 a)]
  let χ : powerClassSet p T ∅ → unramifiedPChars p T A := fun a =>
    ⟨e.toMonoidHom.comp (κ a), by
      have hint : IsIntegral T (r a) := (Algebra.IsAlgebraic.isAlgebraic (r a)).isIntegral
      have : FiniteDimensional T (IntermediateField.adjoin T {r a}) :=
        IntermediateField.adjoin.finiteDimensional hint
      refine isLocallyConstant_of_open_ker _ (IntermediateField.adjoin T {r a}).fixingSubgroup
        (IntermediateField.adjoin T {r a}).fixingSubgroup_isOpen fun σ hσ => ?_
      have hσr : σ (r a) = r a := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
        (IntermediateField.mem_adjoin_simple_self T (r a))
      simp only [MonoidHom.coe_comp, Function.comp_apply, (hκfix a σ).mpr hσr, map_one],
      fun q hq Q hQ hl g hg => by
        let w : PrimeIdeal T := ⟨Q.under (𝓞 T), inferInstance,
          Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
        have hw : Q.LiesOver w.asIdeal := ⟨rfl⟩
        have hwq : w.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.tower_bot Q w.asIdeal _
        have hpw : (p : 𝓞 T) ∉ w.asIdeal := by
          intro h
          apply hq
          apply hA
          rw [Ideal.mem_of_liesOver w.asIdeal q.asIdeal, map_natCast]
          exact h
        have hfix := inertia_fixes_root_of_dvd p w hpw Q g hg (fun z => g.commutes z) (x a)
          (hxv a w) (r a) (hrp a)
        simp only [MonoidHom.coe_comp, Function.comp_apply, (hκfix a g).mpr hfix, map_one]⟩
  have χinj : Function.Injective χ := by
    intro a b h
    have hfix : ∀ σ : Gal(L/T), σ (r a / r b) = r a / r b := by
      intro σ
      have e1 : κ a σ = κ b σ := e.injective (DFunLike.congr_fun (congrArg Subtype.val h) σ)
      have e2 := congrArg (fun u : rootsOfUnity p L => ((u : Lˣ) : L)) e1
      simp only [κ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0] at e2
      rw [map_div₀]
      field_simp [hr0 a, hr0 b, (map_ne_zero σ).mpr (hr0 b)] at e2 ⊢
      linear_combination e2
    have hmem : r a / r b ∈ (⊥ : IntermediateField T L) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField T L)]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ => hfix σ
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, div_eq_zero_iff] at hc
      exact hc.elim (hr0 a) (hr0 b)
    apply Subtype.ext
    rw [← hxa a, ← hxa b, QuotientGroup.eq]
    refine ⟨(Units.mk0 c hc0)⁻¹, ?_⟩
    apply Units.ext
    apply (algebraMap T L).injective
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, Units.val_mul, map_mul, map_inv₀, map_pow]
    rw [hc, ← hrp a, ← hrp b]
    field_simp [hr0 a, hr0 b]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero p (hr0 a))]
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective χ χinj

theorem classGroup_quotient_le (T : IntermediateField F L) [NumberField T] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (hζT : ζ ∈ T) (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ A)
    (hfin : Finite (unramifiedPChars p T A)) :
    Nat.card (ClassGroup (𝓞 T) ⧸
      (powMonoidHom p : ClassGroup (𝓞 T) →* ClassGroup (𝓞 T)).range) ≤
        Nat.card (unramifiedPChars p T A) := by
  refine (class_group_power_bound T p (Fact.out : p.Prime).pos).trans ?_
  have e : Nat.card (powerClasses T p ∅) = (powerClassSet p T ∅).ncard := by
    rw [← Nat.card_coe_set_eq]
    rfl
  rw [e]
  exact powerClassSet_le_unramified T hζ hζT A hA hfin

end B0199.Moment.Arith
