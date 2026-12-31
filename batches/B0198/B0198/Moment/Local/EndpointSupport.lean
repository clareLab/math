module

public import B0198.Moment.Local.PrefixPlace
public import B0198.Moment.Local.EndpointClass
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaFactorization
public import B0198.RamifiedCharacters.Algebra.PrescribedLocalValues
public import B0198.RamifiedCharacters.Algebra.LocalReplacement
public import B0198.RamifiedCharacters.Algebra.DoubleCoordinates
public import B0198.Cohomology.Support
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k n : ℕ}

theorem inertiaProduct_eq [NeZero (2 ^ n)] (x : InertiaProduct n) :
    x = inertiaBasis n ^ x.1.toAdd.val * frobeniusBasis n ^ x.2.toAdd.val := by
  obtain ⟨a, b⟩ := x
  refine Prod.ext ?_ ?_
  · change a = Multiplicative.ofAdd (1 : ZMod 2) ^ a.toAdd.val * 1 ^ b.toAdd.val
    rw [one_pow, mul_one, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · change b = 1 ^ a.toAdd.val * Multiplicative.ofAdd (1 : ZMod (2 ^ n)) ^ b.toAdd.val
    rw [one_pow, one_mul, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

theorem inertiaProduct_hom_ext [NeZero (2 ^ n)] {Q : Type} [Group Q]
    (f₁ f₂ : InertiaProduct n →* Q) (h1 : f₁ (inertiaBasis n) = f₂ (inertiaBasis n))
    (h2 : f₁ (frobeniusBasis n) = f₂ (frobeniusBasis n)) : f₁ = f₂ := by
  ext x
  rw [inertiaProduct_eq x, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h1, h2]

theorem decomposition_hom_ext {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    {τ φ : decomposition D.L (.inl p)} (hτ : τ.1 = selTau D.L p)
    (hy : ∀ c : 𝓞 D.L, φ.1 • c - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal) ∈ primeAbove D.L p)
    (hn : 0 < n) {Q : Type} [Group Q] (hQ : ∀ z : Q, z ^ (2 ^ n : ℕ) = 1)
    (ρ₁ ρ₂ : decomposition D.L (.inl p) →* Q) (h2 : ρ₁ τ ^ 2 = 1) (e1 : ρ₁ τ = ρ₂ τ)
    (e2 : ρ₁ φ = ρ₂ φ) : ρ₁ = ρ₂ := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have hx : τ.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
    rw [hτ]
    exact (selTau_spec p odd).1
  have mx : ∃ c : D.F, ∃ z : D.L, z ^ 2 = algebraMap D.F D.L c ∧ τ.1 z ≠ z := by
    rw [hτ]
    exact (selTau_spec p odd).2
  obtain ⟨π, -, -, πτ, πφ, -⟩ := quadratic_inertia_product D.F D.L p (primeAbove D.L p) odd
    over.1 over.2 τ φ hx mx hy n hn
  have fac := abstract_inertia_factorization D.F D.L p (primeAbove D.L p) odd over.1 over.2 τ φ
    hx mx hy n hn π πτ πφ hQ
  obtain ⟨f₁, hf₁, -⟩ := (fac ρ₁).mpr h2
  obtain ⟨f₂, hf₂, -⟩ := (fac ρ₂).mpr (by
    have h := h2
    rw [e1] at h
    exact h)
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  have hf : f₁ = f₂ := by
    apply inertiaProduct_hom_ext
    · calc f₁ (inertiaBasis n) = f₁ (π τ) := by rw [πτ]
        _ = ρ₁ τ := DFunLike.congr_fun hf₁ τ
        _ = ρ₂ τ := e1
        _ = f₂ (π τ) := (DFunLike.congr_fun hf₂ τ).symm
        _ = f₂ (inertiaBasis n) := by rw [πτ]
    · calc f₁ (frobeniusBasis n) = f₁ (π φ) := by rw [πφ]
        _ = ρ₁ φ := DFunLike.congr_fun hf₁ φ
        _ = ρ₂ φ := e2
        _ = f₂ (π φ) := (DFunLike.congr_fun hf₂ φ).symm
        _ = f₂ (frobeniusBasis n) := by rw [πφ]
  rw [← hf₁, ← hf₂, hf]

def additiveHom {G M : Type} [Group G] [AddCommGroup M] (f : G → M)
    (hf : ∀ g h, f (g * h) = f g + f h) : G →* Multiplicative M where
  toFun g := Multiplicative.ofAdd (f g)
  map_one' := by
    have h := hf 1 1
    rw [mul_one] at h
    change Multiplicative.ofAdd (f 1) = Multiplicative.ofAdd 0
    rw [eq_zero_of_self_add h]
  map_mul' g h := by
    change Multiplicative.ofAdd (f (g * h)) = Multiplicative.ofAdd (f g + f h)
    rw [hf]

theorem decomposition_add_ext {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    {τ φ : decomposition D.L (.inl p)} (hτ : τ.1 = selTau D.L p)
    (hy : ∀ c : 𝓞 D.L, φ.1 • c - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal) ∈ primeAbove D.L p)
    (hn : 0 < n) {M : Type} [AddCommGroup M] (hM : ∀ x : M, (2 ^ n : ℕ) • x = 0)
    (f₁ f₂ : decomposition D.L (.inl p) → M) (h₁ : ∀ g h, f₁ (g * h) = f₁ g + f₁ h)
    (h₂ : ∀ g h, f₂ (g * h) = f₂ g + f₂ h) (h2 : f₁ τ + f₁ τ = 0) (e1 : f₁ τ = f₂ τ)
    (e2 : f₁ φ = f₂ φ) : f₁ = f₂ := by
  have e := decomposition_hom_ext odd hτ hy hn (Q := Multiplicative M)
    (fun z => congrArg Multiplicative.ofAdd (hM (Multiplicative.toAdd z)))
    (additiveHom f₁ h₁) (additiveHom f₂ h₂)
    (by
      change Multiplicative.ofAdd (f₁ τ) ^ 2 = Multiplicative.ofAdd 0
      rw [← ofAdd_nsmul, two_nsmul, h2])
    (by change Multiplicative.ofAdd (f₁ τ) = Multiplicative.ofAdd (f₂ τ); rw [e1])
    (by change Multiplicative.ofAdd (f₁ φ) = Multiplicative.ofAdd (f₂ φ); rw [e2])
  funext g
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun e g)

theorem residueAction_of_trivial (hT : IsStableLattice D.ρ T) {K : ℕ} (hk : k ≤ K)
    {g : Gal(D.L/D.F)} (hg : ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T K) (x : Residue D T k) :
    residueAction D T k g x = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueAction D T k g (toResidue D T k y) = toResidue D T k y
  rw [residueAction_mk hT.2]
  apply (toResidue_eq_iff _ _).mpr
  have e := scaled_mono hk (neg_mem (hg y y.2))
  rwa [neg_sub] at e

theorem betaResidue_symm (hT : IsStableLattice D.ρ T) (x y : Residue D T 1) :
    betaResidue D T x y = betaResidue D T y x := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  change betaResidue D T (toResidue D T 1 x₁) (toResidue D T 1 y₁) =
    betaResidue D T (toResidue D T 1 y₁) (toResidue D T 1 x₁)
  rw [betaResidue_mk hT, betaResidue_mk hT, latticeValue_symm]

theorem betaResidue_zero_left (hT : IsStableLattice D.ρ T) (y : Residue D T 1) :
    betaResidue D T 0 y = 0 := by
  have h := betaResidue_add_right hT y 0 0
  rw [add_zero] at h
  rw [betaResidue_symm hT]
  have h2 : ∀ x : ZMod 2, x = x + x → x = 0 := by decide
  exact h2 _ h

theorem prefixPairing_zero_left (hT : IsStableLattice D.ρ T) (t : PrefixRing D T k) :
    prefixPairing D T 0 t = 0 := by
  unfold prefixPairing
  simp only [Pi.zero_apply, betaResidue_zero_left hT, Finset.sum_const_zero]

theorem prefixQuadratic_zero (hT : IsStableLattice D.ρ T) :
    prefixQuadratic D T (0 : PrefixRing D T k) = 0 := by
  unfold prefixQuadratic
  split_ifs
  · simp only [Pi.zero_apply, betaResidue_zero_left hT, Finset.sum_const_zero]
  · rfl

theorem card_of_trivial (hT : IsStableLattice D.ρ T) {p : PrimeIdeal D.F}
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) {K : ℕ} (hK : 3 ≤ K)
    (hρ : ∀ g : decomposition D.L (.inl p), ∀ y ∈ Lat D T, D.ρ g.1 y - y ∈ scaled D T K) :
    ∃ d : ℕ, Nat.card (𝓞 D.F ⧸ p.asIdeal) = 8 * d + 1 := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  let φ : decomposition D.L (.inl p) := ⟨selPhi D.L p, (selPhi_spec (L := D.L) p).2⟩
  have hprim : IsPrimitiveRoot (rootSystem D.L 3) (2 ^ 3) := (rootSystem_spec D.L 3).1
  have hfix : selPhi D.L p • rootSystem D.L 3 = rootSystem D.L 3 := by
    have h3 := cyclotomic_of_trivial hT (K := 3) (g := selPhi D.L p)
      (fun y hy => scaled_mono hK (hρ φ y hy))
    rw [cyclotomic_root, h3]
    exact pow_one _
  have h8 : (rootSystem D.L 3 : D.L) ^ 8 = 1 := by
    rw [← Units.val_pow_eq_pow_val, show (8 : ℕ) = 2 ^ 3 by norm_num, hprim.pow_eq_one,
      Units.val_one]
  have hint : IsIntegral ℤ (rootSystem D.L 3 : D.L) :=
    IsIntegral.of_pow (by norm_num : 0 < 8) (by rw [h8]; exact isIntegral_one)
  let z : 𝓞 D.L := ⟨(rootSystem D.L 3 : D.L), hint⟩
  have hz : z ^ 8 = 1 := Subtype.ext (by
    change (rootSystem D.L 3 : D.L) ^ 8 = 1
    exact h8)
  have hφz : selPhi D.L p • z = z := Subtype.ext (by
    change ((selPhi D.L p • rootSystem D.L 3 : D.Lˣ) : D.L) = (rootSystem D.L 3 : D.L)
    rw [hfix])
  have hmem := (selPhi_spec (L := D.L) p).1 z
  rw [hφz] at hmem
  set N := Nat.card (𝓞 D.F ⧸ p.asIdeal)
  have hzN : (z ^ N) ^ 8 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have := over.2
  have h2P : (2 : 𝓞 D.L) ∉ primeAbove D.L p := fun h =>
    odd ((Ideal.mem_of_liesOver (primeAbove D.L p) p.asIdeal 2).mpr (by rwa [map_ofNat]))
  have h8P : ((8 : ℕ) : 𝓞 D.L) ∉ primeAbove D.L p := by
    intro h
    apply h2P
    apply over.1.mem_of_pow_mem 3
    rw [show (2 : 𝓞 D.L) ^ 3 = ((8 : ℕ) : 𝓞 D.L) by norm_num]
    exact h
  have e := root_reduction_injective over.1 h8P hz hzN hmem
  have eL : rootSystem D.L 3 ^ N = rootSystem D.L 3 := by
    apply Units.ext
    have : (z : D.L) = ((z ^ N : 𝓞 D.L) : D.L) := by rw [← e]
    have hc : ∀ x : 𝓞 D.L, (x : D.L) = algebraMap (𝓞 D.L) D.L x := fun x => rfl
    rw [hc, hc, map_pow] at this
    rw [Units.val_pow_eq_pow_val]
    exact this.symm
  have hN : 1 ≤ N := by
    by_contra h0
    rw [show N = 0 by omega, pow_zero] at eL
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one, ← eL] at this
    exact absurd (this.mp rfl) (by norm_num)
  have hdvd : 2 ^ 3 ∣ N - 1 := by
    apply (hprim.pow_eq_one_iff_dvd (N - 1)).mp
    have e2 : rootSystem D.L 3 ^ (N - 1) * rootSystem D.L 3 = rootSystem D.L 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hN, eL]
    exact mul_eq_right.mp e2
  obtain ⟨d, hd⟩ := hdvd
  norm_num at hd
  exact ⟨d, by omega⟩

theorem mod_nsmul {M : Type} [AddCommGroup M] {N : ℕ} {y : M} (hN : N • y = 0) (x : ℕ) :
    (x % N) • y = x • y := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  rw [add_nsmul, mul_nsmul, hN, nsmul_zero, add_zero]

theorem residue_pow_zsmul (m : ℕ) (w : Residue D T m) : ((2 : ℤ) ^ m) • w = 0 := by
  rw [show ((2 : ℤ) ^ m) = ((2 ^ m : ℕ) : ℤ) by norm_cast, natCast_zsmul, residue_pow_smul]

end B0198.Moment.Local
