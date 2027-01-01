module

public import B0198.Moment.Arith.SplitPrimes
public import B0198.Moment.Arith.GaloisRectangle
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField IntermediateField IsDedekindDomain
open scoped Pointwise Classical

theorem crossed_one {G U : Type*} [Group G] [AddCommGroup U] [DistribMulAction G U]
    (z : G → U) (hz : ∀ g h, z (g * h) = z g + g • z h) : z 1 = 0 := by
  have h := hz 1 1
  rw [one_mul, one_smul] at h
  have h' : z 1 + z 1 = z 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

theorem crossed_conj {G U : Type*} [Group G] [AddCommGroup U] [DistribMulAction G U]
    (z : G → U) (hz : ∀ g h, z (g * h) = z g + g • z h) (g h : G) (hh : ∀ x : U, h • x = x) :
    z (g * h * g⁻¹) = g • z h := by
  have e3 := hz g g⁻¹
  rw [mul_inv_cancel, crossed_one z hz] at e3
  rw [hz, hz, mul_smul, hh, add_right_comm, ← e3, zero_add]

theorem exists_kummer_binary {T L : Type} [Field T] [NumberField T] [Field L] [Algebra T L]
    [IsAlgClosure T L] (Z : Finset (PrimeIdeal T))
    (hZ : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z)
    (Q : PrimeIdeal T → Ideal (𝓞 L)) (hQ : ∀ p, (Q p).IsPrime ∧ (Q p).LiesOver p.asIdeal)
    (f : Gal(L/T) → ZMod 2) (hf : IsLocallyConstant f) (hfa : ∀ g h, f (g * h) = f g + f h)
    (hfv : ∀ p, p ∉ Z → ∀ g ∈ (Q p).inertia Gal(L/T), f g = 0) :
    ∃ (a : Tˣ) (w : L), (∀ p, p ∉ Z → Even (ord p a)) ∧ w ^ 2 = algebraMap T L a ∧
      ∀ g : Gal(L/T), g w = w ↔ f g = 0 := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hodd : ∀ p : PrimeIdeal T, p ∉ Z → (2 : 𝓞 T) ∉ p.asIdeal := fun p hp h => hp (hZ p h)
  obtain ⟨e, he⟩ := B0198.RamifiedCharacters.restricted_kummer T L Z Q hodd hQ
  let χ : B0198.RamifiedCharacters.binaryCharacters
      (B0198.RamifiedCharacters.absoluteInertia Z Q) :=
    ⟨f, hf.continuous, hfa, fun g ⟨p, hp, hg⟩ => hfv p hp g hg⟩
  obtain ⟨x, hx, hxo⟩ := (e χ).2
  obtain ⟨w, hw, hwg⟩ := (he χ x).mp hx.symm
  exact ⟨x, w, fun p hp => even_iff_two_dvd.mpr (by exact_mod_cast hxo p hp), hw, hwg⟩

theorem isSquare_iff_of_mk_eq {T : Type} [Field T] [NumberField T] (p : PrimeIdeal T)
    (x y : Tˣ)
    (h : (QuotientGroup.mk x : Tˣ ⧸ (powMonoidHom 2 : Tˣ →* Tˣ).range) = QuotientGroup.mk y) :
    IsSquare (algebraMap T (p.adicCompletion T) x) ↔
      IsSquare (algebraMap T (p.adicCompletion T) y) := by
  obtain ⟨u, hu⟩ := QuotientGroup.eq.mp h
  have e : (y : T) = x * (u : T) ^ 2 := by
    have h' := congrArg (fun v : Tˣ => (v : T)) hu
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul] at h'
    rw [h', ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [e, map_mul, map_pow, isSquare_mul_sq_iff _ _ ((map_ne_zero _).mpr u.ne_zero)]

theorem exists_classCharacter {T : Type} [Field T] [NumberField T] (Z : Finset (PrimeIdeal T))
    (hZ : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z)
    (c : B0198.RamifiedCharacters.powerClasses T 2 Z)
    (hc : c.val ≠ 1) :
    ∃ χ : RayCharacter T, χ.Nonprincipal ∧ χ.Quadratic ∧ χ.modulus.val = rayModulus Z ∧
      ∀ x : Tˣ, QuotientGroup.mk x = c.val → ∀ p : PrimeIdeal T, p ∉ Z →
        χ.value p.asIdeal = if IsSquare (algebraMap T (p.adicCompletion T) x) then 1 else -1 := by
  obtain ⟨x₀, hx₀, hev⟩ := c.2
  have hns : ¬ IsSquare (x₀ : T) := by
    rintro ⟨y, hy⟩
    apply hc
    rw [← hx₀, QuotientGroup.eq_one_iff]
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hy
      exact x₀.ne_zero hy
    exact ⟨Units.mk0 y hy0, Units.ext (by simp [hy, sq])⟩
  have hS : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal ∨ ¬ Even (ord p x₀) → p ∈ Z := by
    rintro p (h | h)
    · exact hZ p h
    · by_contra hp
      exact h (even_iff_two_dvd.mpr (by exact_mod_cast hev p hp))
  obtain ⟨χ, hnp, hq, hm, hv⟩ := quadraticRayCharacter T x₀ hns Z hS
  refine ⟨χ, hnp, hq, hm, fun x hx p hp => ?_⟩
  have hsq := isSquare_iff_of_mk_eq p x x₀ (hx.trans hx₀.symm)
  rw [hv p hp]
  by_cases h : IsSquare (algebraMap T (p.adicCompletion T) x₀)
  · rw [ite_eq_right (show ¬ nonsplit x₀ (.inl p) from fun hn => hn h), ite_eq_left (hsq.mpr h)]
  · rw [ite_eq_left (show nonsplit x₀ (.inl p) from h), ite_eq_right (fun h' => h (hsq.mp h'))]

theorem exists_powerClass_of_crossed {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (K : IntermediateField F L) [FiniteDimensional F K]
    [NumberField K] [IsGalois F K] (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S)
    {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [DistribMulAction Gal(L/F) U]
    (hUK : ∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x)
    (hUI : ∀ p : PrimeIdeal F, p ∉ S →
      ∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ x : U, g • x = x)
    (φ : PrimeIdeal F → Gal(L/F)) (hφ : ∀ p, IsFrobenius L p (primeAbove L p) (φ p))
    (t : Finset (PrimeIdeal F)) (W : Set (PrimeIdeal F))
    (z : Gal(L/F) → U) (hzl : IsLocallyConstant z) (hz : ∀ g h, z (g * h) = z g + g • z h)
    (hz0 : ∃ g ∈ K.fixingSubgroup, z g ≠ 0)
    (hzI : ∀ p : PrimeIdeal F, p ∉ S → p ∉ t →
      ∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0)
    (hzφ : ∀ p ∈ W, (∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup) → z (φ p) = 0) :
    ∃ c : B0198.RamifiedCharacters.powerClasses K 2 (primesAbove K (S ∪ t)), c.val ≠ 1 ∧
      ∀ x : Kˣ, QuotientGroup.mk x = c.val → ∀ q : PrimeIdeal K, primeBelow K q ∉ S →
        primeBelow K q ∉ t → primeBelow K q ∈ W → splitsCompletely K (primeBelow K q) →
        IsSquare (algebraMap K (q.adicCompletion K) x) := by
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  obtain ⟨g₀, hg₀K, hg₀⟩ := hz0
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hg₀
  let e : Gal(L/K) → Gal(L/F) := fun h => (K.fixingSubgroupEquiv.symm h : Gal(L/F))
  have heK : ∀ h, e h ∈ K.fixingSubgroup := fun h => (K.fixingSubgroupEquiv.symm h).property
  have hemul : ∀ h₁ h₂, e (h₁ * h₂) = e h₁ * e h₂ := fun h₁ h₂ => by
    simp only [e, map_mul, Subgroup.coe_mul]
  let f : Gal(L/K) → ZMod 2 := fun h => μ (z (e h))
  have hfl : IsLocallyConstant f :=
    (hzl.comp_continuous (continuous_subtype_val.comp
      (B0198.RamifiedCharacters.continuous_restriction K))).comp μ
  have hfa : ∀ h₁ h₂, f (h₁ * h₂) = f h₁ + f h₂ := by
    intro h₁ h₂
    simp only [f, hemul, hz, hUK _ (heK h₁), map_add]
  let Q₀ : PrimeIdeal K → Ideal (𝓞 L) := fun q => primeAbove L (primeBelow K q)
  have hQ₀ := fun q => B0198.RamifiedCharacters.primeAbove_spec (L := L) (primeBelow K q)
  choose σ hσ using fun q : PrimeIdeal K => B0198.RamifiedCharacters.conjugate_prime F L K
    (primeBelow K q) q (Q₀ q) inferInstance (hQ₀ q).1 (hQ₀ q).2
  let Q : PrimeIdeal K → Ideal (𝓞 L) := fun q => σ q • Q₀ q
  have hQ : ∀ q, (Q q).IsPrime ∧ (Q q).LiesOver q.asIdeal := fun q =>
    ⟨(hQ₀ q).1.smul (σ q), hσ q⟩
  set Z := primesAbove K (S ∪ t) with hZdef
  have hmemZ : ∀ q : PrimeIdeal K, q ∈ Z ↔ primeBelow K q ∈ S ∪ t := fun q =>
    mem_primesAbove K _ q
  have hdy : ∀ q : PrimeIdeal K, (2 : 𝓞 K) ∈ q.asIdeal → q ∈ Z := by
    intro q h2
    rw [hmemZ, Finset.mem_union]
    left
    apply hS
    change (2 : 𝓞 F) ∈ q.asIdeal.under (𝓞 F)
    rw [Ideal.under_def, Ideal.mem_comap, map_ofNat]
    exact h2
  have hfv : ∀ q, q ∉ Z → ∀ h ∈ (Q q).inertia Gal(L/K), f h = 0 := by
    intro q hq h hh
    rw [hmemZ, Finset.mem_union, not_or] at hq
    have hi : e h ∈ (Q q).inertia Gal(L/F) := by
      rw [Ideal.mem_inertia] at hh ⊢
      exact hh
    rw [Ideal.inertia_smul] at hi
    obtain ⟨i, hi, hie⟩ := hi
    have hzi : z i = 0 := hzI _ hq.1 hq.2 i hi
    have hc := crossed_conj z hz (σ q) i (hUI _ hq.1 i hi)
    change μ (z (e h)) = 0
    rw [← hie]
    change μ (z (σ q * i * (σ q)⁻¹)) = 0
    rw [hc, hzi, smul_zero, map_zero]
  obtain ⟨a, w, hae, hw, hwf⟩ := exists_kummer_binary Z hdy Q hQ f hfl hfa hfv
  refine ⟨⟨QuotientGroup.mk a, a, rfl, fun q hq => ?_⟩, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hae q hq
    exact ⟨m, by rw [hm]; ring⟩
  · intro h1
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff a).mp h1
    have hwu : w ^ 2 = (algebraMap K L (u : K)) ^ 2 := by
      rw [hw, ← map_pow, ← Units.val_pow_eq_pow_val]
      congr 2
      exact hu.symm
    have hfix : ∀ h : Gal(L/K), h w = w := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwu with h' | h' <;> rw [h'] <;>
        simp only [map_neg, AlgEquiv.commutes]
    have h0 := (hwf (K.fixingSubgroupEquiv ⟨g₀, hg₀K⟩)).mp (hfix _)
    apply hμ
    simpa [f, e, MulEquiv.symm_apply_apply] using h0
  · intro x hx q hpS hpt hpW hsp
    set p := primeBelow K q with hpdef
    have hqZ : q ∉ Z := by
      rw [hmemZ, Finset.mem_union, not_or]
      exact ⟨hpS, hpt⟩
    have hodd : (2 : 𝓞 K) ∉ q.asIdeal := fun h => hqZ (hdy q h)
    have := (hQ q).1
    have := (hQ q).2
    obtain ⟨φK, hφK⟩ :=
      B0198.RamifiedCharacters.absolute_frobenius K L q (Q q) (hQ q).1 (hQ q).2
    have key := frobenius_fixes_sqrt_iff q hodd (Q q) φK hφK a (hae q hqZ) w hw
    rw [isSquare_iff_of_mk_eq q x a hx, ← key, hwf]
    have hN := card_quotient_eq_of_split K p hsp q
    have hF1 : IsFrobenius L p (Q q) (e φK) :=
      isFrobenius_of_fixingSubgroup K p q hN (Q q) φK hφK
    have hF2 : IsFrobenius L p (Q₀ q) ((σ q)⁻¹ * e φK * (σ q)⁻¹⁻¹) := by
      have h' := isFrobenius_smul p (Q q) (e φK) (σ q)⁻¹ hF1
      rwa [show (σ q)⁻¹ • Q q = Q₀ q from inv_smul_smul _ _] at h'
    have := (hQ₀ q).1
    have := (hQ₀ q).2
    set m := (σ q)⁻¹ * e φK * (σ q)⁻¹⁻¹ with hmdef
    have hi := isFrobenius_inv_mul_mem_inertia p (Q₀ q) m (φ p) hF2 (hφ p)
    have hzp : z (φ p) = 0 := hzφ p hpW (decomposition_le_of_split K p hsp)
    have hsplit : φ p = m * (m⁻¹ * φ p) := by group
    have hzi : z (m⁻¹ * φ p) = 0 := hzI p hpS hpt _ hi
    rw [hsplit, hz, hzi, smul_zero, add_zero] at hzp
    have hm := crossed_conj z hz (σ q)⁻¹ (e φK) (hUK _ (heK φK))
    rw [hmdef, hm, smul_eq_zero_iff_eq] at hzp
    change μ (z (e φK)) = 0
    rw [hzp, map_zero]

end B0198.Moment.Arith
