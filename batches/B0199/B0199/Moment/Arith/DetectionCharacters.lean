module

public import B0199.Moment.Arith.GaloisRectangle
public import B0199.Moment.Arith.UnramifiedCharacters
public import B0199.Moment.Arith.PowerClassCount
public import B0198.Moment.Arith.Detection
public import B0198.Moment.Arith.SplitPrimes
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L] (K : IntermediateField F L) [FiniteDimensional F K] [IsGalois F K]
  [NumberField K]

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] [FiniteDimensional F K] [IsGalois F K]
  [NumberField K] in
theorem restrictScalars_mem_fixingSubgroup (g : Gal(L/K)) :
    (g.restrictScalars F : Gal(L/F)) ∈ K.fixingSubgroup :=
  (K.fixingSubgroupEquiv.symm g).2

omit [NumberField F] [FiniteDimensional F K] [IsGalois F K] [NumberField K] in
theorem exists_character_of_crossed {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    [DistribMulAction Gal(L/F) U] (hUK : ∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x)
    (z : Gal(L/F) → U) (hzl : IsLocallyConstant z) (hz : ∀ g g', z (g * g') = z g + g • z g')
    (g₀ : Gal(L/F)) (hg₀ : g₀ ∈ K.fixingSubgroup) (hz0 : z g₀ ≠ 0) :
    ∃ (θ : PChar p K L) (ℓ : U →+ ZMod p), θ.1 ≠ 1 ∧
      ∀ g : Gal(L/K), Multiplicative.toAdd (θ.1 g) = ℓ (z (g.restrictScalars F)) := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod p) U, f (z g₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 ((Module.forall_dual_apply_eq_zero_iff (ZMod p) (z g₀)).mp h)
  let ℓ : U →+ ZMod p := f.toAddMonoidHom
  let θ0 : Gal(L/K) →* Multiplicative (ZMod p) :=
    { toFun := fun g => Multiplicative.ofAdd (ℓ (z (g.restrictScalars F)))
      map_one' := by
        change Multiplicative.ofAdd (ℓ (z 1)) = 1
        rw [B0198.Moment.Arith.crossed_one z hz, map_zero, ofAdd_zero]
      map_mul' := by
        intro g h
        change Multiplicative.ofAdd (ℓ (z (g.restrictScalars F * h.restrictScalars F))) = _
        rw [hz, hUK _ (restrictScalars_mem_fixingSubgroup K g), map_add, ofAdd_add] }
  have hθl : IsLocallyConstant θ0 := by
    have h1 := hzl.comp_continuous (continuous_restrictScalars K)
    exact h1.comp fun u => Multiplicative.ofAdd (ℓ u)
  refine ⟨⟨θ0, hθl⟩, ℓ, ?_, fun g => rfl⟩
  intro h1
  let gK : Gal(L/K) := K.fixingSubgroupEquiv ⟨g₀, hg₀⟩
  have hres : (gK.restrictScalars F : Gal(L/F)) = g₀ := AlgEquiv.ext fun _ => rfl
  have h2 : θ0 gK = 1 := by
    change (⟨θ0, hθl⟩ : PChar p K L).1 gK = 1
    rw [h1]
    rfl
  change Multiplicative.ofAdd (ℓ (z (gK.restrictScalars F))) = 1 at h2
  rw [hres] at h2
  have h3 : ℓ (z g₀) = 0 := by simpa using h2
  exact hf h3

omit [FiniteDimensional F K] [IsGalois F K] in
theorem crossed_character_unramified {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    [DistribMulAction Gal(L/F) U] (hUK : ∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x)
    (z : Gal(L/F) → U) (hz : ∀ g g', z (g * g') = z g + g • z g') (θ : PChar p K L)
    (ℓ : U →+ ZMod p)
    (hθ : ∀ g : Gal(L/K), Multiplicative.toAdd (θ.1 g) = ℓ (z (g.restrictScalars F)))
    (w : PrimeIdeal K)
    (hKS : (primeAbove L (B0198.Moment.Arith.primeBelow K w)).inertia Gal(L/F) ≤
      K.fixingSubgroup)
    (hzI : ∀ g ∈ (primeAbove L (B0198.Moment.Arith.primeBelow K w)).inertia Gal(L/F), z g = 0) :
    ∀ g ∈ (primeAbove L w).inertia Gal(L/K), θ.1 g = 1 := by
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  set q := B0198.Moment.Arith.primeBelow K w with hq
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨hP', hlies'⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  have hl' : (primeAbove L w).LiesOver q.asIdeal :=
    Ideal.LiesOver.trans (primeAbove L w) w.asIdeal q.asIdeal
  obtain ⟨σ, hσ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy F L q (primeAbove L q)
    (primeAbove L w) hP hlies hP' hl'
  intro g hg
  have hg' : (g.restrictScalars F : Gal(L/F)) ∈ (σ • primeAbove L q).inertia Gal(L/F) := by
    rw [hσ, Ideal.mem_inertia]
    exact Ideal.mem_inertia.mp hg
  have hc := inv_mul_mul_mem_inertia (primeAbove L q) σ _ hg'
  have h0 := hzI _ hc
  have he := B0198.Moment.Arith.crossed_conj z hz σ (σ⁻¹ * g.restrictScalars F * σ)
    (hUK _ (hKS hc))
  rw [show σ * (σ⁻¹ * g.restrictScalars F * σ) * σ⁻¹ = g.restrictScalars F by group, h0,
    smul_zero] at he
  have h1 := hθ g
  rw [he, map_zero] at h1
  exact h1

omit [FiniteDimensional F K] in
theorem crossed_character_split {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    [DistribMulAction Gal(L/F) U] (hUK : ∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x)
    (z : Gal(L/F) → U) (hz : ∀ g g', z (g * g') = z g + g • z g') (θ : PChar p K L)
    (ℓ : U →+ ZMod p)
    (hθ : ∀ g : Gal(L/K), Multiplicative.toAdd (θ.1 g) = ℓ (z (g.restrictScalars F)))
    (q : PrimeIdeal F) (hs : splitsCompletely K q) (φ : Gal(L/F))
    (hφ : IsFrobenius L q (primeAbove L q) φ) (hzφ : z φ = 0)
    (w : PrimeIdeal K) (hw : B0198.Moment.Arith.primeBelow K w = q)
    (hθI : ∀ g ∈ (primeAbove L w).inertia Gal(L/K), θ.1 g = 1)
    (φw : Gal(L/K)) (hφw : IsFrobenius L w (primeAbove L w) φw) : θ.1 φw = 1 := by
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨hP', hlies'⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  have hwq : w.asIdeal.LiesOver q.asIdeal := by
    rw [← hw]
    exact B0198.Moment.Arith.liesOver_primeBelow K w
  have hl' : (primeAbove L w).LiesOver q.asIdeal :=
    Ideal.LiesOver.trans (primeAbove L w) w.asIdeal q.asIdeal
  obtain ⟨σ, hσ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy F L q (primeAbove L q)
    (primeAbove L w) hP hlies hP' hl'
  have hφK : φ ∈ K.fixingSubgroup := B0198.Moment.Arith.decomposition_le_of_split K q hs φ
    (frobenius_mem_decomposition L q φ hφ)
  have hnorm : K.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K).mpr inferInstance
  have hψK : σ * φ * σ⁻¹ ∈ K.fixingSubgroup := hnorm.conj_mem φ hφK σ
  have hψF : IsFrobenius L q (primeAbove L w) (σ * φ * σ⁻¹) := by
    have h := B0198.Moment.Arith.isFrobenius_smul q (primeAbove L q) φ σ hφ
    rwa [hσ] at h
  let ψK : Gal(L/K) := K.fixingSubgroupEquiv ⟨σ * φ * σ⁻¹, hψK⟩
  have hres : (ψK.restrictScalars F : Gal(L/F)) = σ * φ * σ⁻¹ := AlgEquiv.ext fun _ => rfl
  have hN := B0198.Moment.Arith.card_quotient_eq_of_split K q hs w
  have hψKF : IsFrobenius L w (primeAbove L w) ψK := by
    intro x
    rw [hN]
    exact hψF x
  have hall : ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver w.asIdeal →
      ∀ g ∈ P.inertia Gal(L/K), θ.1 g = 1 := fun P hPp hPl =>
    trivial_on_inertia θ w hθI P
  have heq := character_frobenius_eq θ.1 w hall (primeAbove L w) hP' hlies' ψK φw hψKF hφw
  rw [← heq]
  have h1 := hθ ψK
  rw [hres, B0198.Moment.Arith.crossed_conj z hz σ φ (hUK φ hφK), hzφ, smul_zero,
    map_zero] at h1
  exact h1

omit [FiniteDimensional F K] [IsGalois F K] in
theorem exists_detection_character (hp2 : p ≠ 2) (hin : CoreInputs p)
    (hμ : ∀ x : L, x ^ p = 1 → x ∈ K) (θ : PChar p K L) (hθ1 : θ.1 ≠ 1)
    (Zt : Finset (PrimeIdeal K)) (hZt : ∀ w : PrimeIdeal K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ Zt)
    (hθ : ∀ w, w ∉ Zt → ∀ g ∈ (primeAbove L w).inertia Gal(L/K), θ.1 g = 1) :
    ∃ χ : RayCharacter K, χ.Nonprincipal ∧ χ.modulus.val = rayModulusP p Zt ∧
      ∀ w, w ∉ Zt → ∀ φw : Gal(L/K), IsFrobenius L w (primeAbove L w) φw →
        χ.value w.asIdeal = charValue p (θ.1 φw) := by
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  let ζK : K := ⟨ζ, hμ ζ hζ.pow_eq_one⟩
  have hζK : IsPrimitiveRoot ζK p :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap K L) hζ (algebraMap K L).injective
  have hφ' : ∀ w : PrimeIdeal K, ∃ φ' : Gal(L/K), IsFrobenius L w (primeAbove L w) φ' :=
    fun w => B0198.RamifiedCharacters.absolute_frobenius K L w _
      (B0198.RamifiedCharacters.primeAbove_spec w).1
      (B0198.RamifiedCharacters.primeAbove_spec w).2
  choose φ' hφ' using hφ'
  obtain ⟨χ, hχm, hχv⟩ := exists_powerRayCharacter hp2 hin hζK θ.1 θ.2 Zt hZt hθ φ' hφ'
  have hval : ∀ w, w ∉ Zt → ∀ φw : Gal(L/K), IsFrobenius L w (primeAbove L w) φw →
      χ.value w.asIdeal = charValue p (θ.1 φw) := by
    intro w hw φw hφw
    obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
    rw [hχv w hw, character_frobenius_eq θ.1 w (fun P hPp hPl => trivial_on_inertia θ w (hθ w hw) P)
      (primeAbove L w) hP hlies (φ' w) φw (hφ' w) hφw]
  refine ⟨χ, ?_, hχm, hval⟩
  obtain ⟨w, hw, hne⟩ := exists_frobenius_ne hζK θ hθ1 Zt hZt hθ φ' hφ'
  refine ⟨primeIntegral w, ?_, ?_⟩
  · rw [hχm]
    exact isCoprime_rayModulusP hw
  · change χ.value w.asIdeal ≠ 1
    rw [hval w hw (φ' w) (hφ' w), ← charValue_one p]
    exact fun h => hne (charValue_injective p h)

end B0199.Moment.Arith
