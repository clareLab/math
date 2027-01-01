module

public import B0199.Moment.Arith.FiniteGroupCohomology
public import B0199.Moment.Arith.SplitWeights

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField Topology
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {T L : Type} [Field T] [NumberField T] [Field L] [Algebra T L]
  [IsAlgClosure T L]

omit [NumberField T] [IsAlgClosure T L] in
theorem roots_fixed_of_primitive {ζ : T} (hζ : IsPrimitiveRoot ζ p) :
    ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/T), g y = y := by
  intro y hy g
  have hζL : IsPrimitiveRoot (algebraMap T L ζ) p :=
    hζ.map_of_injective (algebraMap T L).injective
  obtain ⟨k, -, rfl⟩ := hζL.eq_pow_of_pow_eq_one hy
  rw [← map_pow, AlgEquiv.commutes]

omit [NumberField T] in
theorem kummerCocycle_locallyConstant (hμ : ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/T), g y = y)
    {π : T} (hπ : π ≠ 0) : IsLocallyConstant (kummerCocycle p T L π) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed T
  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap T L π) hp0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne', eq_comm, map_eq_zero_iff _ (algebraMap T L).injective] at hr
    exact hπ hr
  have hint : IsIntegral T r := (Algebra.IsAlgebraic.isAlgebraic r).isIntegral
  have : FiniteDimensional T (IntermediateField.adjoin T {r}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hU := (IntermediateField.adjoin T {r}).fixingSubgroup_isOpen
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hmem : (fun h => g * h) '' ((IntermediateField.adjoin T {r}).fixingSubgroup :
      Set Gal(L/T)) ∈ 𝓝 g :=
    (hU.leftCoset g).mem_nhds ⟨1, one_mem _, mul_one g⟩
  filter_upwards [hmem]
  rintro _ ⟨h, hh, rfl⟩
  have hfix : h r = r := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh r
    (IntermediateField.mem_adjoin_simple_self T r)
  rw [kummerCocycle_mul p hμ hπ g h, (kummerCocycle_eq_zero_iff p hμ hr hr0 h).mpr hfix,
    add_zero]

theorem sum_ord_frobenius_eq_zero (hp2 : p ≠ 2) (hin : CoreInputs p) {ζ : T}
    (hζ : IsPrimitiveRoot ζ p) (ψ : Gal(L/T) →* Multiplicative (ZMod p))
    (hψc : IsLocallyConstant ψ) (Z : Finset (PrimeIdeal T))
    (hZ : ∀ w : PrimeIdeal T, (p : 𝓞 T) ∈ w.asIdeal → w ∈ Z)
    (hψ : ∀ w, w ∉ Z → ∀ g ∈ (primeAbove L w).inertia Gal(L/T), ψ g = 1)
    (φ : PrimeIdeal T → Gal(L/T)) (hφ : ∀ w, IsFrobenius L w (primeAbove L w) (φ w))
    (x : Tˣ) (hxint : ∀ w, 0 ≤ ord w x) (hxZ : ∀ w ∈ Z, ord w x = 0)
    (hloc : ∀ w ∈ Z, ∃ r : L, r ^ p = algebraMap T L x ∧ r ≠ 0 ∧
      ∀ g ∈ decomposition L (.inl w), g r = r) :
    ∑ w ∈ (ord_support_finite x).toFinset,
      ((ord w x : ℤ) : ZMod p) * Multiplicative.toAdd (ψ (φ w)) = 0 := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed T
  have hμ := roots_fixed_of_primitive (L := L) hζ
  obtain ⟨inv, h1, h2, ⟨c, h3⟩, -⟩ := hin T L
  let ω : (muModule p T L).Two := fun g h =>
    (Multiplicative.toAdd (ψ g)).val • kummerCocycle p T L (x : T) h
  have hωc : (muModule p T L).Continuous₂ ω := by
    have hκ := kummerCocycle_locallyConstant hμ x.ne_zero
    have hf : IsLocallyConstant fun q : Gal(L/T) × Gal(L/T) => ψ q.1 :=
      hψc.comp_continuous continuous_fst
    have hg : IsLocallyConstant fun q : Gal(L/T) × Gal(L/T) => kummerCocycle p T L (x : T) q.2 :=
      hκ.comp_continuous continuous_snd
    exact hf.comp₂ hg fun a b => (Multiplicative.toAdd a).val • b
  have hωd : (muModule p T L).d₂ ω = 0 := cup_kummer_cocycle p hμ x.ne_zero ψ
  obtain ⟨-, hsum⟩ := h2 ω hωc hωd
  set f : B0198.Arithmetic.Place T → ZMod p := fun v => inv v (fun g h => ω g.1 h.1) with hf
  have hinr : ∀ w : InfinitePlace T, f (.inr w) = 0 := fun w =>
    inv_inr_eq_zero hp2 w (inv (.inr w)) (h1 (.inr w)) ω hωd
  have hZ0 : ∀ w ∈ Z, f (.inl w) = 0 := by
    intro w hw
    obtain ⟨r, hr, hr0, hfix⟩ := hloc w hw
    have e : (fun g h : decomposition L (.inl w) => ω g.1 h.1) = 0 := by
      funext g h
      show (Multiplicative.toAdd (ψ g.1)).val • kummerCocycle p T L (x : T) h.1 = 0
      rw [(kummerCocycle_eq_zero_iff p hμ hr hr0 h.1).mpr (hfix h.1 h.2), nsmul_zero]
    show inv (.inl w) (fun g h : decomposition L (.inl w) => ω g.1 h.1) = 0
    rw [e]
    exact map_zero (inv (.inl w))
  have hout : ∀ w, w ∉ Z → f (.inl w) =
      ((ord w x : ℤ) : ZMod p) * ((c : ZMod p) * Multiplicative.toAdd (ψ (φ w))) := by
    intro w hw
    have hpw : (p : 𝓞 T) ∉ w.asIdeal := fun h => hw (hZ w h)
    have hφD := frobenius_mem_decomposition L w (φ w) (hφ w)
    have hN : Ideal.absNorm w.asIdeal ≡ 1 [MOD p] :=
      norm_mod_of_split p w hpw ⊥ (fun y hy => by
        have hζL : IsPrimitiveRoot (algebraMap T L ζ) p :=
          hζ.map_of_injective (algebraMap T L).injective
        obtain ⟨k, -, rfl⟩ := hζL.eq_pow_of_pow_eq_one hy
        rw [← map_pow]
        exact IntermediateField.algebraMap_mem ⊥ _) (fun g _ => by simp)
    have htame : ∀ π : Tˣ, ord w π = 1 →
        inv (.inl w) (cupKummer p T L (.inl w) (fun g => Multiplicative.toAdd (ψ g.1)) (π : T)) =
          (c : ZMod p) * Multiplicative.toAdd (ψ (φ w)) := fun π hπ =>
      h3 w (ψ.comp (decomposition L (.inl w)).subtype) π ⟨φ w, hφD⟩ hpw hN
        (hψc.comp_continuous continuous_subtype_val) (fun g hg => hψ w hw g.1 hg) hπ (hφ w)
    have key := inv_cupKummer_eq p hμ w (inv (.inl w)) (fun g => Multiplicative.toAdd (ψ g.1))
      _ htame (ord w x).toNat x (Int.toNat_of_nonneg (hxint w)).symm
    have e2 : (((ord w x).toNat : ℕ) : ZMod p) = ((ord w x : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hxint w)]
    rw [← e2]
    exact key
  have hsupp : Function.support f ⊆ ↑((ord_support_finite x).toFinset.image
      (fun w => (Sum.inl w : B0198.Arithmetic.Place T))) := by
    intro v hv
    rcases v with w | w
    · by_cases hw : w ∈ Z
      · exact absurd (hZ0 w hw) hv
      · by_cases ho : ord w x = 0
        · refine absurd ?_ hv
          rw [hout w hw, ho]
          simp
        · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨w, (ord_support_finite x).mem_toFinset.mpr ho, rfl⟩)
    · exact absurd (hinr w) hv
  rw [finsum_eq_sum_of_support_subset f hsupp,
    Finset.sum_image fun a _ b _ h => Sum.inl_injective h] at hsum
  have e3 : ∑ w ∈ (ord_support_finite x).toFinset, f (.inl w) =
      (c : ZMod p) * ∑ w ∈ (ord_support_finite x).toFinset,
        ((ord w x : ℤ) : ZMod p) * Multiplicative.toAdd (ψ (φ w)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' : w ∉ Z := fun h => (ord_support_finite x).mem_toFinset.mp hw (hxZ w h)
    rw [hout w hw']
    ring
  rw [e3] at hsum
  have hc := c.isUnit
  exact (hc.mul_right_eq_zero).mp hsum

end B0199.Moment.Arith
