module

public import B0199.Moment.Local.UnitOrthogonality
import Mathlib.RingTheory.QuasiFinite.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment Module
open scoped Pointwise

section Degrees

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
theorem sum_localDegree_le (p : ℕ) [Fact p.Prime] (S : Finset (PrimeIdeal K)) :
    ∑ w ∈ S, (if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0) ≤ finrank ℚ K := by
  have hp : p.Prime := Fact.out
  set P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hPm : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have : P.IsPrime := hPm.isPrime
  have hfin : (P.primesOver (𝓞 K)).Finite := Algebra.QuasiFinite.finite_primesOver P
  let : Fintype (P.primesOver (𝓞 K)) := hfin.fintype
  have htot := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [RingOfIntegers.rank] at htot
  rw [← htot, ← Finset.sum_filter]
  have hmem : ∀ w ∈ S.filter (fun w => (p : 𝓞 K) ∈ w.asIdeal),
      w.asIdeal ∈ hfin.toFinset := by
    intro w hw
    rw [Set.Finite.mem_toFinset]
    refine ⟨w.isPrime, ⟨?_⟩⟩
    have hle : P ≤ w.asIdeal.under ℤ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ w.asIdeal
      rw [map_natCast]
      exact (Finset.mem_filter.mp hw).2
    exact hPm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
  rw [← Finset.sum_subtype hfin.toFinset (fun _ => Set.Finite.mem_toFinset hfin)
    (fun q => q.ramificationIdx ℤ * q.inertiaDeg ℤ)]
  unfold localDegree
  rw [← Finset.sum_image (f := fun q : Ideal (𝓞 K) => q.ramificationIdx ℤ * q.inertiaDeg ℤ)
    (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    exact hmem w hw) fun _ _ _ => Nat.zero_le _

theorem finrank_le_two_mul_card : finrank ℚ K ≤ 2 * Fintype.card (InfinitePlace K) := by
  rw [← InfinitePlace.card_add_two_mul_card_eq_rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

end Degrees
section Lagrange

variable {p : ℕ} [Fact p.Prime] [NeZero p] {K L : Type} [Field K] [NumberField K] [Field L]
  [Algebra K L] [IsAlgClosure K L]

omit [NeZero p] [IsAlgClosure K L] in
theorem kummerCocycle_one (hμ : RootsFixed p K L) (g : Gal(L/K)) :
    kummerCocycle p K L 1 g = 0 := by
  have h := kummerCocycle_pow hμ (one_ne_zero : (1 : K) ≠ 0) g
  rwa [one_pow] at h

omit [NeZero p] in
theorem zmod_module_nsmul {V : Type} [AddCommGroup V] [Module (ZMod p) V] (v : V) :
    p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

def kummerVector (hμ : RootsFixed p K L) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p) (y : Kˣ)
    (w : PrimeIdeal K) : localChars p L (.inl w) :=
  ⟨fun g => rootLog hζ (kummerCocycle p K L y.val g.1),
    ((kummerCocycle_locallyConstant hμ y.ne_zero).comp_continuous continuous_subtype_val).comp _,
    fun g h => by
      change rootLog hζ (kummerCocycle p K L y.val (g.1 * h.1)) = _
      rw [kummerCocycle_mul_right hμ y.ne_zero, map_add]⟩

variable (hμ : RootsFixed p K L) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p)
  (inv : ∀ v : B0198.Arithmetic.Place K,
    ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p)

theorem localPairing_kummerVector (u y : Kˣ) (w : PrimeIdeal K) :
    localPairing p inv hζ (.inl w) (kummerVector hμ hζ u w).1 (kummerVector hμ hζ y w).1 =
      inv (.inl w) (cupKummer p K L (.inl w)
        (fun g => Multiplicative.toAdd (kummerHom hμ hζ u.ne_zero (.inl w) g)) y.val) := by
  unfold localPairing
  refine congrArg (inv (.inl w)) ?_
  funext (g : decomposition L (.inl w)) (h : decomposition L (.inl w))
  change (rootLog hζ (kummerCocycle p K L u.val g.1)).val •
      (rootLog hζ).symm (rootLog hζ (kummerCocycle p K L y.val h.1)) =
    (rootLog hζ (kummerCocycle p K L u.val g.1)).val • kummerCocycle p K L y.val h.1
  rw [AddEquiv.symm_apply_apply]

variable {ζK : K} (hζK : IsPrimitiveRoot ζK p) (hp2 : p ≠ 2)
  (h1 : ∀ v (b : ((muModule p K L).restrict (decomposition L v)).One), IsLocallyConstant b →
      inv v (((muModule p K L).restrict (decomposition L v)).d₁ b) = 0)
  (h2 : ∀ ω : (muModule p K L).Two, (muModule p K L).Continuous₂ ω →
      (muModule p K L).d₂ ω = 0 →
      {v | inv v (fun g h => ω g.1 h.1) ≠ 0}.Finite ∧
        ∑ᶠ v, inv v (fun g h => ω g.1 h.1) = 0)
  (c : ZMod p)
  (hc : ∀ (q : PrimeIdeal K) (x : decomposition L (.inl q) →* Multiplicative (ZMod p)) (π : Kˣ)
      (φ : decomposition L (.inl q)),
      (p : 𝓞 K) ∉ q.asIdeal → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] → IsLocallyConstant x →
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/K) → x g = 1) →
      ord q π = 1 → IsFrobenius L q (primeAbove L q) φ.1 →
      inv (.inl q) (cupKummer p K L (.inl q) (fun g => Multiplicative.toAdd (x g)) (π : K)) =
        c * Multiplicative.toAdd (x φ))
  (S : Finset (PrimeIdeal K)) (hpS : ∀ r : PrimeIdeal K, (p : 𝓞 K) ∈ r.asIdeal → r ∈ S)

open scoped Classical in
include hμ hζ hζK hp2 h1 h2 hc hpS in
theorem exists_unit_matching (hc0 : c ≠ 0) (hcl : outsidePrincipal S)
    (h4l : ∀ w : PrimeIdeal K, ∀ a : decomposition L (.inl w) →* Multiplicative (ZMod p),
      IsLocallyConstant a →
      (∀ b : decomposition L (.inl w) →* rootsOfUnity p L, IsLocallyConstant b →
        inv (.inl w) (fun g h => (Multiplicative.toAdd (a g)).val • Additive.ofMul (b h)) = 0) →
      a = 1)
    (h4c : ∀ w : PrimeIdeal K,
      Nat.card {a : decomposition L (.inl w) →* Multiplicative (ZMod p) // IsLocallyConstant a} =
        p ^ (2 + if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0))
    {𝔓 : PrimeIdeal K} (h𝔓 : 𝔓 ∉ S) {x0 : Kˣ}
    (hx0 : ∀ r : PrimeIdeal K, r ∉ S → ord r x0 = if r = 𝔓 then 1 else 0)
    (hsplit : ∀ u ∈ sUnits S, ∀ σ ∈ decomposition L (.inl 𝔓), kummerCocycle p K L u.val σ = 0) :
    ∃ u0 ∈ sUnits S, ∀ w ∈ S, ∀ σ ∈ decomposition L (.inl w),
      kummerCocycle p K L x0.val σ = kummerCocycle p K L u0.val σ := by
  have hp : p.Prime := Fact.out
  have hfinw : ∀ w : S, Finite (localChars p L (.inl (w : PrimeIdeal K))) :=
    fun w => (localChars_finrank w.1 (h4c w.1)).1
  let V := (w : S) → localChars p L (.inl (w : PrimeIdeal K))
  let B : LinearMap.BilinForm (ZMod p) V := LinearMap.mk₂ (ZMod p)
    (fun v v' => ∑ w : S, localPairing p inv hζ (.inl w.1) (v w).1 (v' w).1)
    (fun v v' v'' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ =>
        localPairing_add_left hζ _ inv (v w).1 (v' w).1 (v'' w).1)
    (fun c v v' => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => localPairing_smul_left hζ _ inv c (v w).1 (v' w).1)
    (fun v v' v'' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ =>
        localPairing_add_right hζ _ inv (v w).1 (v' w).1 (v'' w).1)
    (fun c v v' => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => localPairing_smul_right hζ _ inv c (v w).1 (v' w).1)
  have hBapp (v v' : V) : B v v' = ∑ w : S, localPairing p inv hζ (.inl w.1) (v w).1 (v' w).1 :=
    rfl
  have hB : ∀ x : V, (∀ v, B x v = 0) → x = 0 := by
    intro x hx
    funext w
    apply localPairing_left_nondegenerate inv hζ h4l w.1 (x w)
    intro b
    have e := hx (Pi.single w b)
    rw [hBapp, Finset.sum_eq_single w] at e
    · simpa using e
    · intro w' _ hne
      rw [Pi.single_eq_of_ne hne]
      have h0 := localPairing_smul_right hζ (.inl w'.1) inv 0 (x w').1 0
      simpa using h0
    · intro h
      exact absurd (Finset.mem_univ w) h
  let Φ : Additive (sUnits S) →+ V :=
    { toFun := fun u w => kummerVector hμ hζ (Additive.toMul u).1 w.1
      map_zero' := by
        funext w
        apply Subtype.ext
        funext g
        change rootLog hζ (kummerCocycle p K L 1 g.1) = 0
        rw [kummerCocycle_one hμ, map_zero]
      map_add' := fun u v => by
        funext w
        apply Subtype.ext
        funext g
        change rootLog hζ (kummerCocycle p K L ((Additive.toMul u).1.val *
          (Additive.toMul v).1.val) g.1) = rootLog hζ (kummerCocycle p K L
            (Additive.toMul u).1.val g.1) + rootLog hζ (kummerCocycle p K L
              (Additive.toMul v).1.val g.1)
        rw [kummerCocycle_mul_left hμ (Additive.toMul u).1.ne_zero (Additive.toMul v).1.ne_zero,
          map_add] }
  let X : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p Φ.range
  have hsumS (u y : Kˣ) : (∑ w : S, localPairing p inv hζ (.inl w.1)
      (kummerVector hμ hζ u w.1).1 (kummerVector hμ hζ y w.1).1) =
      ∑ w ∈ S, inv (.inl w) (cupKummer p K L (.inl w)
        (fun g => Multiplicative.toAdd (kummerHom hμ hζ u.ne_zero (.inl w) g)) y.val) := by
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun w _ => localPairing_kummerVector hμ hζ inv u y w.1
  have iso : ∀ x ∈ X, ∀ y ∈ X, B x y = 0 := by
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩
    rw [hBapp]
    change (∑ w : S, localPairing p inv hζ (.inl w.1)
      (kummerVector hμ hζ (Additive.toMul u).1 w.1).1
      (kummerVector hμ hζ (Additive.toMul u').1 w.1).1) = 0
    rw [hsumS]
    have h := reciprocity_sum hμ hζ inv hζK hp2 h1 h2 c hc S hpS (Additive.toMul u).2 ∅
      (y := (Additive.toMul u').1) (fun r hr _ => (mem_sUnits S _).mp (Additive.toMul u').2 r hr)
    rwa [Finset.union_empty] at h
  let v0 : V := fun w => kummerVector hμ hζ x0 w.1
  have hv : ∀ x ∈ X, B x v0 = 0 := by
    rintro _ ⟨u, rfl⟩
    rw [hBapp]
    change (∑ w : S, localPairing p inv hζ (.inl w.1)
      (kummerVector hμ hζ (Additive.toMul u).1 w.1).1 (kummerVector hμ hζ x0 w.1).1) = 0
    rw [hsumS]
    have h := reciprocity_sum hμ hζ inv hζK hp2 h1 h2 c hc S hpS (Additive.toMul u).2 {𝔓}
      (y := x0) (fun r hrS hrT => by
        rw [hx0 r hrS]
        exact ite_eq_right_iff.mpr fun h => absurd h (by simpa using hrT))
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr h𝔓), Finset.sum_singleton,
      (congrArg (inv (.inl 𝔓)) (cupKummer_kummerHom_eq_zero hμ hζ
        (hsplit _ (Additive.toMul u).2) x0.val)).trans (map_zero _), add_zero] at h
    exact h
  have hfinV : Finite V := Pi.finite
  have hdimV : finrank (ZMod p) V ≤ 2 * (S.card + Fintype.card (InfinitePlace K)) := by
    rw [Module.finrank_pi_fintype]
    have e : ∀ w : S, finrank (ZMod p) (localChars p L (.inl (w : PrimeIdeal K))) =
        2 + if (p : 𝓞 K) ∈ (w : PrimeIdeal K).asIdeal then localDegree K w.1 else 0 :=
      fun w => (localChars_finrank w.1 (h4c w.1)).2
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, Finset.sum_coe_sort S
        (fun w => if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0)]
    have h1' := sum_localDegree_le p S
    have h2' := finrank_le_two_mul_card (K := K)
    omega
  have hker : Φ.ker = (nsmulAddMonoidHom (α := Additive (sUnits S)) p).range := by
    ext u
    constructor
    · intro hu
      have hu0 : Φ u = 0 := hu
      have hloc : ∀ w ∈ S, ∀ σ ∈ decomposition L (.inl w),
          kummerCocycle p K L (Additive.toMul u).1.val σ = 0 := by
        intro w hw σ hσ
        have e := congrFun (congrArg Subtype.val (congrFun hu0 ⟨w, hw⟩)) ⟨σ, hσ⟩
        exact (rootLog hζ).map_eq_zero_iff.mp e
      obtain ⟨b, hb⟩ := pth_power_of_locallyTrivial hμ hζ inv hζK hp2 h1 h2 c hc S hpS hc0 hcl
        (Additive.toMul u).2 hloc
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [zero_pow hp.ne_zero] at hb
        exact (Additive.toMul u).1.ne_zero hb.symm
      let bu : Kˣ := Units.mk0 b hb0
      have hbuS : bu ∈ sUnits S := by
        rw [mem_sUnits]
        intro r hr
        have h := ord_zpow r bu p
        have e : bu ^ (p : ℤ) = (Additive.toMul u).1 := by
          rw [zpow_natCast]
          exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hb)
        rw [e, (mem_sUnits S _).mp (Additive.toMul u).2 r hr] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hp.ne_zero)
      refine ⟨Additive.ofMul ⟨bu, hbuS⟩, ?_⟩
      change p • Additive.ofMul _ = u
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      change ((⟨bu, hbuS⟩ : sUnits S) ^ p : sUnits S).1.val = (Additive.toMul u).1.val
      rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
      exact hb
    · rintro ⟨b, rfl⟩
      change Φ (p • b) = 0
      rw [map_nsmul, zmod_module_nsmul]
  have hfinX : Finite X := Subtype.finite
  have hcardX : Nat.card X = p ^ (S.card + Fintype.card (InfinitePlace K)) := by
    have e1 : Nat.card X = Nat.card Φ.range :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [e1, ← AddSubgroup.index_ker, hker, sUnits_pow_index hp hζK S]
  have hdimX : finrank (ZMod p) X = S.card + Fintype.card (InfinitePlace K) := by
    have : Fintype X := Fintype.ofFinite _
    have e := Module.card_eq_pow_finrank (K := ZMod p) (V := X)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcardX] at e
    exact (Nat.pow_right_injective hp.two_le e).symm
  have hmem := mem_of_orthogonal B hB X iso (by rw [hdimX]; exact hdimV) hv
  obtain ⟨u, hu⟩ := hmem
  refine ⟨(Additive.toMul u).1, (Additive.toMul u).2, fun w hw σ hσ => ?_⟩
  have e := congrFun (congrArg Subtype.val (congrFun hu ⟨w, hw⟩)) ⟨σ, hσ⟩
  exact ((rootLog hζ).injective e).symm

end Lagrange

end B0199.Moment.Local
