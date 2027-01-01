module

public import B0198.Moment.Arith.SplitPrimes
public import B0198.RamifiedCharacters.Arithmetic.ClassGroupExtension
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField IntermediateField B0198.RamifiedCharacters
open scoped Pointwise Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

def UnramifiedCharacters (T : IntermediateField F L) (A : Finset (PrimeIdeal F)) :=
  {χ : Gal(L/T) → ZMod 2 // IsLocallyConstant χ ∧ (∀ g h, χ (g * h) = χ g + χ h) ∧
    ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      ∀ g ∈ Q.inertia Gal(L/T), χ g = 0}

omit [NumberField F] [IsAlgClosure F L] in
theorem liesOver_smul {K : IntermediateField F L} [NumberField K] (p : PrimeIdeal K)
    (P : Ideal (𝓞 L))
    [P.LiesOver p.asIdeal] (s : Gal(L/K)) : (s • P).LiesOver p.asIdeal := by
  constructor
  ext x
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have fix : s⁻¹ • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext ((s⁻¹).commutes x.val)
  rw [fix]
  exact Ideal.mem_of_liesOver P p.asIdeal x

theorem continuous_fixingSubgroupEquiv (T : IntermediateField F L) [FiniteDimensional F T] :
    Continuous T.fixingSubgroupEquiv := by
  have : IsAlgClosure T L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) T⟩
  exact Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := T.fixingSubgroupEquiv.symm.toEquiv) (continuous_restriction T)

theorem unramifiedCharacters_card_le (K₀ T : IntermediateField F L) [FiniteDimensional F K₀]
    [NumberField K₀] [IsGalois F K₀] [FiniteDimensional F T] [IsGalois F T] (hle : K₀ ≤ T) {s : ℕ}
    (hdeg : Module.finrank F T = 2 ^ s * Module.finrank F K₀) (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup) :
    Finite (UnramifiedCharacters T A) ∧ Nat.card (UnramifiedCharacters T A) ≤
      (2 ^ (Module.finrank F K₀ * A.card) * Nat.card (powerClasses K₀ 2 ∅)) ^ (2 ^ s) := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have : IsAlgClosure K₀ L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K₀⟩
  have pick (p : PrimeIdeal K₀) : ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver p.asIdeal := by
    obtain ⟨P, prime, lies⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 L)))
    exact ⟨P, prime, lies⟩
  choose P over using pick
  let ρ : Gal(L/K₀) →* Gal(L/F) :=
    K₀.fixingSubgroup.subtype.comp K₀.fixingSubgroupEquiv.symm.toMonoidHom
  have hρc : Continuous ρ := continuous_subtype_val.comp (continuous_restriction K₀)
  have hρx : ∀ (σ : Gal(L/K₀)) (x : 𝓞 L), ρ σ • x = σ • x := fun σ x => RingOfIntegers.ext rfl
  have hTn : T.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois T).mpr inferInstance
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
  have hcard : Nat.card (Gal(L/K₀) ⧸ N) = 2 ^ s := by
    show N.index = 2 ^ s
    rw [Subgroup.index_comap, hrange]
    have h2 := Subgroup.relIndex_mul_index (IntermediateField.fixingSubgroup_le hle)
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
      ← IntermediateField.finrank_eq_fixingSubgroup_index, hdeg] at h2
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h2
  have : Finite (Gal(L/K₀) ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hp : IsPGroup 2 (Gal(L/K₀) ⧸ N) := IsPGroup.of_card hcard
  have hNopen : IsOpen (N : Set Gal(L/K₀)) := T.fixingSubgroup_isOpen.preimage hρc
  have : DiscreteTopology (Gal(L/K₀) ⧸ N) := by
    apply discreteTopology_of_isOpen_singleton_one
    have him : ((QuotientGroup.mk : Gal(L/K₀) → Gal(L/K₀) ⧸ N) '' N) = {1} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (QuotientGroup.eq_one_iff x).mpr hx
      · rintro rfl
        exact ⟨1, N.one_mem, rfl⟩
    rw [← him]
    exact QuotientGroup.isOpenMap_coe (N := N) _ hNopen
  let π := QuotientGroup.mk' N
  have hπc : Continuous π := continuous_quot_mk
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  let T₀ := primesAbove K₀ A
  have hincl : absoluteInertia T₀ P ⊆ π.ker := by
    rintro σ ⟨p, hp', hi⟩
    rw [hker]
    show ρ σ ∈ T.fixingSubgroup
    have hq : primeBelow K₀ p ∉ A := fun h => hp' ((mem_primesAbove K₀ A p).mpr h)
    obtain ⟨prime, lies⟩ := over p
    have lies' := Ideal.LiesOver.trans (P p) p.asIdeal (primeBelow K₀ p).asIdeal
    refine hA _ hq (P p) prime lies' ?_
    rw [Ideal.mem_inertia] at hi ⊢
    intro x
    rw [hρx]
    exact hi x
  obtain ⟨hfin, hbound⟩ := absolute_schreier_bound K₀ L ∅ T₀ P (Finset.empty_subset _) over
    (Gal(L/K₀) ⧸ N) π hp (QuotientGroup.mk'_surjective N) hπc hincl
  let r := T.fixingSubgroupEquiv
  have hr : Continuous r := continuous_fixingSubgroupEquiv T
  have hmemT : ∀ x : π.ker, ρ x.val ∈ T.fixingSubgroup := fun x =>
    (QuotientGroup.eq_one_iff (N := N) x.val).mp (MonoidHom.mem_ker.mp x.property)
  let Φ : π.ker → Gal(L/T) := fun x => r ⟨ρ x.val, hmemT x⟩
  have hΦc : Continuous Φ :=
    hr.comp ((hρc.comp continuous_subtype_val).subtype_mk fun x => hmemT x)
  have hΦm : ∀ x y, Φ (x * y) = Φ x * Φ y := fun x y => by
    show r ⟨ρ (x * y).val, _⟩ = r ⟨ρ x.val, _⟩ * r ⟨ρ y.val, _⟩
    rw [← map_mul r]
    exact congrArg r (Subtype.ext (map_mul ρ x.val y.val))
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
  have hvan : ∀ (χ : UnramifiedCharacters T A) (x : π.ker),
      x.val ∈ conjugates (absoluteInertia T₀ P) → χ.val (Φ x) = 0 := by
    rintro χ x ⟨a, t, ⟨p, hp', hi⟩, he⟩
    have hq : primeBelow K₀ p ∉ A := fun h => hp' ((mem_primesAbove K₀ A p).mpr h)
    obtain ⟨prime, lies⟩ := over p
    have ho : (a • P p).LiesOver p.asIdeal := liesOver_smul p (P p) a
    have ho' := Ideal.LiesOver.trans (a • P p) p.asIdeal (primeBelow K₀ p).asIdeal
    have hin : x.val ∈ (a • P p).inertia Gal(L/K₀) := by
      rw [Ideal.inertia_smul]
      exact ⟨t, hi, he.symm⟩
    refine χ.property.2.2 _ hq (a • P p) (prime.smul a) ho' (Φ x) ?_
    rw [Ideal.mem_inertia] at hin ⊢
    intro y
    rw [hΦx]
    exact hin y
  let H := binaryCharacters (Subtype.val ⁻¹' conjugates (absoluteInertia T₀ P) : Set π.ker)
  let m : UnramifiedCharacters T A → H := fun χ =>
    ⟨fun x => χ.val (Φ x), (χ.property.1.comp_continuous hΦc).continuous,
      fun x y => by
        show χ.val (Φ (x * y)) = χ.val (Φ x) + χ.val (Φ y)
        rw [hΦm, χ.property.2.1],
      fun x hx => hvan χ x hx⟩
  have minj : Function.Injective m := by
    intro χ ψ h
    apply Subtype.ext
    funext g
    obtain ⟨x, rfl⟩ := hΦs g
    exact congrFun (congrArg (fun z : H => z.val) h) x
  have : Finite H := hfin
  have hW : Finite (UnramifiedCharacters T A) := Finite.of_injective m minj
  refine ⟨hW, ?_⟩
  have h1 := Nat.card_le_card_of_injective m minj
  rw [hcard, Finset.sdiff_empty] at hbound
  have hT₀ : T₀.card ≤ Module.finrank F K₀ * A.card := card_primesAbove_le K₀ A
  have hXY : 2 ^ T₀.card * Nat.card (powerClasses K₀ 2 ∅) ≤
      2 ^ (Module.finrank F K₀ * A.card) * Nat.card (powerClasses K₀ 2 ∅) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hT₀)
  have h2 : 2 ≤ 2 ^ 2 ^ s := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ s := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  have hH : Nat.card H ≤ (2 ^ T₀.card * Nat.card (powerClasses K₀ 2 ∅)) ^ 2 ^ s := by
    have h3 : 2 * Nat.card H ≤ 2 * (2 ^ T₀.card * Nat.card (powerClasses K₀ 2 ∅)) ^ 2 ^ s :=
      le_trans (Nat.mul_le_mul_right _ h2) hbound
    omega
  exact h1.trans (hH.trans (Nat.pow_le_pow_left hXY _))

def unitsSign (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1

theorem unitsSign_mul (u v : ℤˣ) : unitsSign (u * v) = unitsSign u + unitsSign v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    decide

theorem unitsSign_injective : Function.Injective unitsSign := by
  intro u v h
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem unitsSign_eq_zero {u : ℤˣ} : unitsSign u = 0 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem classGroup_quotient_card_le (T : IntermediateField F L) [NumberField T]
    (A : Finset (PrimeIdeal F)) (hA : ∀ q : PrimeIdeal F, (2 : 𝓞 F) ∈ q.asIdeal → q ∈ A)
    [Finite (UnramifiedCharacters T A)] :
    Nat.card (ClassGroup (𝓞 T) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 T) →* ClassGroup (𝓞 T)).range)
      ≤ Nat.card (UnramifiedCharacters T A) := by
  have : IsAlgClosure T L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) T⟩
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  obtain ⟨e, spec⟩ := quadratic_kummer T L (by norm_num)
  let c (a : powerClasses T 2 ∅) := e.symm a.val
  have kill (a : powerClasses T 2 ∅) (q : PrimeIdeal F) (hq : q ∉ A) (Q : Ideal (𝓞 L))
      (hQ : Q.IsPrime) (hl : Q.LiesOver q.asIdeal) (g : Gal(L/T))
      (hg : g ∈ Q.inertia Gal(L/T)) : (c a).val g = 0 := by
    let w : PrimeIdeal T := ⟨Q.under (𝓞 T), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
    have hw : Q.LiesOver w.asIdeal := ⟨rfl⟩
    have hwq : w.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.tower_bot Q w.asIdeal _
    have h2 : (2 : 𝓞 T) ∉ w.asIdeal := by
      intro h
      apply hq
      apply hA
      rw [Ideal.mem_of_liesOver w.asIdeal q.asIdeal, map_ofNat]
      exact h
    obtain ⟨x, hx, hv⟩ := a.property
    obtain ⟨z, hz, eq⟩ := (spec (c a) x).mp ((e.apply_symm_apply a.val).trans hx.symm)
    exact (eq g).mp (unramified_square_root T L w Q h2 hQ hw x
      (by simpa using hv w (Finset.notMem_empty _)) z hz g hg)
  let f (a : powerClasses T 2 ∅) : UnramifiedCharacters T A :=
    ⟨(c a).val, (IsLocallyConstant.iff_continuous _).mpr (c a).property.1,
      (c a).property.2.1, kill a⟩
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply e.symm.injective
    apply Subtype.ext
    exact congrArg (fun χ : UnramifiedCharacters T A => χ.val) h
  exact (class_group_power_bound T 2 (by decide)).trans (Nat.card_le_card_of_injective f inj)

end B0198.Moment.Arith
