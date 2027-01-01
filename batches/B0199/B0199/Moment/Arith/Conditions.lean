module

public import B0199.Moment.Local.Conditions
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

section Supports

variable (p : ℕ) {F : Type} [Field F] [NumberField F]

def IsAllowed (S : Finset (PrimeIdeal F)) (q : PrimeIdeal F) : Prop :=
  q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p]

def setNorm (h : Finset (PrimeIdeal F)) : ℝ := ∏ q ∈ h, primeNorm q

open scoped Classical in
def supportWeight (S : Finset (PrimeIdeal F)) (h : Finset (PrimeIdeal F)) : ℝ :=
  if ∀ q ∈ h, IsAllowed p S q then ((p : ℝ) - 1) ^ h.card else 0

def charValue (a : Multiplicative (ZMod p)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd a).val : ℂ) / p)

end Supports

def rayModulusP (p : ℕ) [Fact p.Prime] {T : Type} [Field T] [NumberField T]
    (Z : Finset (PrimeIdeal T)) : Ideal (𝓞 T) :=
  ∏ w ∈ Z, w.asIdeal ^ (p * (ord w (Units.mk0 (p : T)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).toNat / (p - 1) + 1)

open scoped Classical in
def WeightedSupportCounts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (S : Finset (PrimeIdeal F)),
    (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) →
  ∃ C : ℝ, 0 < C ∧
    (∀ H : ℝ, 3 ≤ H →
      ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H}, supportWeight p S h ≤
        C * scale p F L H) ∧
    (∀ (c : Finset (PrimeIdeal F)) (H : ℝ), 3 ≤ H →
      ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | c ⊆ h ∧ setNorm h ≤ H}, supportWeight p S h ≤
        C * supportWeight p S c * scale p F L H / setNorm c) ∧
    (∀ (Q : Set (PrimeIdeal F)) (l : ℕ) (H : ℝ), 3 ≤ H →
      ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ l ≤ (h.filter (· ∈ Q)).card},
          supportWeight p S h ≤
        C * scale p F L H *
          (∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, supportWeight p S {q} / primeNorm q) ^ l /
            l.factorial) ∧
    ∀ (Q : Set (PrimeIdeal F)) (l : ℕ) (H : ℝ), 3 ≤ H → (∀ q ∈ Q, IsAllowed p S q) →
      ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ (h.filter (· ∈ Q)).card < l},
          supportWeight p S h ≤
        C * 2 ^ l * Real.exp (-(((p : ℝ) - 1) / 4) *
          ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹) * scale p F L H

def CharacterFibres : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (S : Finset (PrimeIdeal F)),
    (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) →
  ∃ (E : ℕ) (C : ℝ), 0 < C ∧ (∀ H : ℝ, (charSample p L S H).Finite) ∧
    (∀ χ : PChar p F L, (supportSet p L S χ).Finite ∧
      ∀ q ∈ supportSet p L S χ, (p : 𝓞 F) ∉ q.asIdeal ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p]) ∧
    (∀ (ζ : Lˣ) (τ : PrimeIdeal F → Gal(L/F)), IsPrimitiveRoot ζ p →
      (∀ q : PrimeIdeal F, q ∉ S → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] →
        IsNormalisedTame p F L ζ q (τ q)) →
      (∀ (χ : PChar p F L) (q : PrimeIdeal F), q ∈ supportSet p L S χ → χ.1 (τ q) ≠ 1) ∧
      ∀ (h : Finset (PrimeIdeal F)) (γ : PrimeIdeal F → ZMod p),
        {χ : PChar p F L | supportSet p L S χ = ↑h ∧
          ∀ q ∈ h, Multiplicative.toAdd (χ.1 (τ q)) = γ q}.encard ≤ E) ∧
    (∀ (𝒮 : Set (Set (PrimeIdeal F))) (H : ℝ),
      ({χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∈ 𝒮}.ncard : ℝ) ≤
        E * ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | (↑h : Set (PrimeIdeal F)) ∈ 𝒮 ∧ setNorm h ≤ H},
          supportWeight p S h) ∧
    ∀ H : ℝ, 3 ≤ H → ((charSample p L S H).ncard : ℝ) ≤ C * scale p F L H

def CocycleCountP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (S : Finset (PrimeIdeal F)),
  ∀ (K : IntermediateField F L), FiniteDimensional F K → IsGalois F K →
    (∀ x : L, x ^ p = 1 → x ∈ K) →
    (∀ q : PrimeIdeal F, q ∉ S → (primeAbove L q).inertia Gal(L/F) ≤ K.fixingSubgroup) →
  ∀ (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Finite U] [DistribMulAction Gal(L/F) U],
    (∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x) →
  ∃ C : ℕ, ∀ t : Finset (PrimeIdeal F),
    {z : Gal(L/F) → U | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + g • z h) ∧
      ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
        ∀ g ∈ (primeAbove L q).inertia Gal(L/F), z g = 0}.encard ≤ C ^ (1 + t.card)

def GaloisRectangleP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → CoreInputs p →
  ∀ (n : ℕ) (c : ℝ), 0 < c → ∃ K₀ : ℝ, 0 < K₀ ∧
  ∀ (T L : Type) [Field T] [NumberField T] [Field L] [Algebra T L] [IsAlgClosure T L],
    Module.finrank ℚ T ≤ n → (∃ ζ : T, IsPrimitiveRoot ζ p) →
  ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
  ∀ (r : ℕ) (ψ : Fin r → Gal(L/T) →* Multiplicative (ZMod p)) (Z : Fin r → Finset (PrimeIdeal T)),
    (∀ i, IsLocallyConstant (ψ i)) →
    (∀ i (w : PrimeIdeal T), (p : 𝓞 T) ∈ w.asIdeal → w ∈ Z i) →
    (∀ i (w : PrimeIdeal T), w ∉ Z i → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver w.asIdeal →
      ∀ g ∈ P.inertia Gal(L/T), ψ i g = 1) →
    (∀ i, (Ideal.absNorm (rayModulusP p (Z i)) : ℝ) ≤ A ^ C₀) →
    (∀ i j, i ≠ j → ψ i ≠ ψ j) →
  ∀ (s : Finset (PrimeIdeal T)) (P : PrimeIdeal T → Ideal (𝓞 L)) (φ : PrimeIdeal T → Gal(L/T)),
    (∀ w ∈ s, (P w).IsPrime ∧ (P w).LiesOver w.asIdeal ∧ IsFrobenius L w (P w) (φ w)) →
    (∀ w ∈ s, ∀ i, w ∉ Z i) → (∀ w ∈ s, primeNorm w ∈ Set.Icc B (2 * B)) →
    (r : ℝ) ≤ c * A → (s.card : ℝ) ≤ c * B →
  ∀ (u : Fin r → ℂ) (v : PrimeIdeal T → ℂ), (∀ i, ‖u i‖ ≤ 1) → (∀ w ∈ s, ‖v w‖ ≤ 1) →
    ‖∑ i, ∑ w ∈ s, u i * v w * charValue p (ψ i (φ w))‖ ≤
      K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
        (absoluteDiscriminant T * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))

def GaloisRectangleConditional : Prop :=
  B0199.Moment.Local.TameReciprocityAll → B0199.Moment.Local.TameGeneratorsExist → GaloisRectangleP

open scoped Classical in
def FrobeniusDetectionP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → CoreInputs p →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)), (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) →
  ∀ (K : IntermediateField F L), FiniteDimensional F K → IsGalois F K →
    (∀ x : L, x ^ p = 1 → x ∈ K) →
    (∀ q : PrimeIdeal F, q ∉ S → (primeAbove L q).inertia Gal(L/F) ≤ K.fixingSubgroup) →
  ∀ (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Finite U] [DistribMulAction Gal(L/F) U],
    (∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x) →
  ∀ φ : PrimeIdeal F → Gal(L/F), (∀ q, IsFrobenius L q (primeAbove L q) (φ q)) →
  ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ ∀ᶠ H : ℝ in atTop,
    let b := Real.log (Real.log H)
    let Z := Real.exp (b ^ 8)
    ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
        ((h.filter fun q => primeNorm q ≤ Z).card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
        ∃ z : Gal(L/F) → U, IsLocallyConstant z ∧ (∀ g g', z (g * g') = z g + g • z g') ∧
          (∃ g ∈ K.fixingSubgroup, z g ≠ 0) ∧
          (∀ q : PrimeIdeal F, q ∉ S → (q ∉ h ∨ Z < primeNorm q) →
            ∀ g ∈ (primeAbove L q).inertia Gal(L/F), z g = 0) ∧
          ∀ q ∈ h, Z < primeNorm q → decomposition L (.inl q) ≤ K.fixingSubgroup → z (φ q) = 0},
      supportWeight p S h ≤ C₁ * scale p F L H * Real.exp (-c * b)

def DetectionConditional : Prop :=
  B0199.Moment.Local.TameReciprocityAll → B0199.Moment.Local.TameGeneratorsExist →
      FrobeniusDetectionP

def RegularP (p : ℕ) [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] (S : Finset (PrimeIdeal F)) (Ks : List (IntermediateField F L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w H : ℝ) (χ : PChar p F L) : Prop :=
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  let s : Set (PrimeIdeal F) := supportSet p L S χ
  let large : Set (PrimeIdeal F) := {q ∈ s | Z < primeNorm q}
  let small : Set (PrimeIdeal F) := {q ∈ s | primeNorm q ≤ Z}
  let cell : PrimeIdeal F → ℤ := fun q => ⌊Real.log (primeNorm q / Z) / Real.log θ⌋
  let ll : PrimeIdeal F → ℝ := fun q =>
    if primeNorm q ≤ Z then Real.log (Real.log (primeNorm q))
    else Real.log (Real.log (Z * θ ^ cell q))
  let split : IntermediateField F L → PrimeIdeal F → Prop := fun K q =>
    ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup
  (s.ncard : ℝ) ≤ C₀ * b ∧ (small.ncard : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
  (∀ t : ℝ, ({q ∈ s | t ≤ ll q ∧ ll q ≤ t + w}.ncard : ℝ) ≤ b ^ (1 / 5 : ℝ)) ∧
  (∀ q ∈ large, ∀ q' ∈ large, q ≠ q' → cell q ≠ cell q') ∧
  (∏ᶠ q ∈ large, Z * θ ^ (cell q + 1)) * (∏ᶠ q ∈ small, primeNorm q) ≤ H ∧
  ∀ K ∈ Ks, ∀ I ∈ Is, (({q ∈ large | (I b).1 ≤ ll q ∧ ll q < (I b).2 ∧ split K q}.ncard : ℕ)
    : ℝ) ≥ ((I b).2 - (I b).1) / (8 * Module.finrank F K)

def SupportMomentsP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (S : Finset (PrimeIdeal F)),
    (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) →
  ∀ (Ks : List (IntermediateField F L)),
    (∀ K ∈ Ks, FiniteDimensional F K ∧ IsGalois F K ∧ ∀ x : L, x ^ p = 1 → x ∈ K) →
  ∀ (Is : List (ℝ → ℝ × ℝ)) (δ : ℝ), 0 < δ →
    (∀ I ∈ Is, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) →
  ∃ C₀ w : ℝ, 0 < C₀ ∧ 0 < w ∧
    (∀ M : ℕ, ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
      ({χ | χ ∈ charSample p L S H ∧ ¬ RegularP p S Ks Is C₀ w H χ}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C * scale p F L H) ∧
    ∀ h : ℕ, ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
      ∑ᶠ χ ∈ charSample p L S H, (1 + ((supportSet p L S χ).ncard : ℝ)) ^ (2 * h) ≤
        C * (1 + Real.log (Real.log H)) ^ (2 * h) * scale p F L H

open scoped Classical in
def GridDecompositionP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (S : Finset (PrimeIdeal F)),
    (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) →
  ∀ (Ks : List (IntermediateField F L)),
    (∀ K ∈ Ks, FiniteDimensional F K ∧ IsGalois F K ∧ ∀ x : L, x ^ p = 1 → x ∈ K) →
  ∀ (Is : List (ℝ → ℝ × ℝ)) (δ : ℝ), 0 < δ →
    (∀ I ∈ Is, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) →
  ∀ (C₀ w : ℝ), 0 < C₀ → 0 < w →
  ∀ (ζ : Lˣ) (τ : PrimeIdeal F → Gal(L/F)), IsPrimitiveRoot ζ p →
    (∀ q : PrimeIdeal F, q ∉ S → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] →
      IsNormalisedTame p F L ζ q (τ q)) →
  ∃ (C : ℝ) (E : ℕ), ∀ᶠ H : ℝ in atTop,
    let b := Real.log (Real.log H)
    let Z := Real.exp (b ^ 8)
    let θ := 1 + Real.exp (-b ^ 2)
    let cell : PrimeIdeal F → ℤ := fun q => ⌊Real.log (primeNorm q / Z) / Real.log θ⌋
    let ll : PrimeIdeal F → ℝ := fun q =>
      if primeNorm q ≤ Z then Real.log (Real.log (primeNorm q))
      else Real.log (Real.log (Z * θ ^ cell q))
    let split : IntermediateField F L → PrimeIdeal F → Prop := fun K q =>
      ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup
    let level : ℤ → ℝ := fun k => Real.log (Real.log (Z * θ ^ k))
    let size : ℤ → ℤ := fun k => ⌈2 * (Module.finrank ℚ F : ℝ) * Z * θ ^ (k + 1)⌉
    let cand : ℤ × (Fin Ks.length → Bool) × ZMod p → Set (PrimeIdeal F) := fun e =>
      {q | q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ Z < primeNorm q ∧ cell q = e.1 ∧
        ∀ m, (split (Ks.get m) q ↔ e.2.1 m = true)}
    let valid : (PrimeIdeal F →₀ ZMod p) × List (ℤ × (Fin Ks.length → Bool) × ZMod p) →
        Prop := fun σ =>
      σ.2.Pairwise (fun x y => x.1 < y.1) ∧ (∀ x ∈ σ.2, 0 ≤ x.1 ∧ x.2.2 ≠ 0) ∧
        ∀ q ∈ σ.1.support, q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧ primeNorm q ≤ Z
    let tuples : (PrimeIdeal F →₀ ZMod p) × List (ℤ × (Fin Ks.length → Bool) × ZMod p) →
        Set (List (PrimeIdeal F)) := fun σ =>
      {x | valid σ ∧ List.Forall₂ (fun q e => q ∈ cand e) x σ.2}
    let fibre : (PrimeIdeal F →₀ ZMod p) × List (ℤ × (Fin Ks.length → Bool) × ZMod p) →
        List (PrimeIdeal F) → Set (PChar p F L) := fun σ x =>
      {χ | χ.1 ≠ 1 ∧ supportSet p L S χ = ↑σ.1.support ∪ {q | q ∈ x} ∧
        (∀ q ∈ σ.1.support, Multiplicative.toAdd (χ.1 (τ q)) = σ.1 q) ∧
        List.Forall₂ (fun q e => Multiplicative.toAdd (χ.1 (τ q)) = e.2.2) x σ.2}
    let RegShape : (PrimeIdeal F →₀ ZMod p) × List (ℤ × (Fin Ks.length → Bool) × ZMod p) →
        Prop := fun σ =>
      valid σ ∧ ((σ.1.support.card + σ.2.length : ℕ) : ℝ) ≤ C₀ * b ∧
      (σ.1.support.card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
      (∀ t : ℝ, (((σ.1.support.filter fun q => t ≤ ll q ∧ ll q ≤ t + w).card +
          σ.2.countP (fun x => t ≤ level x.1 ∧ level x.1 ≤ t + w) : ℕ) : ℝ) ≤
        b ^ (1 / 5 : ℝ)) ∧
      (σ.2.map fun x => Z * θ ^ (x.1 + 1)).prod * setNorm σ.1.support ≤ H ∧
      ∀ m : Fin Ks.length, ∀ I ∈ Is,
        ((σ.2.countP fun x => (I b).1 ≤ level x.1 ∧ level x.1 < (I b).2 ∧ x.2.1 m = true : ℕ)
          : ℝ) ≥ ((I b).2 - (I b).1) / (8 * Module.finrank F (Ks.get m))
    (∀ σ, ∀ x ∈ tuples σ, ∀ χ ∈ fibre σ x, (RegularP p S Ks Is C₀ w H χ ↔ RegShape σ) ∧
      (RegShape σ → supportNorm p L S χ ≤ H)) ∧
    {σ | RegShape σ}.Finite ∧
    (∀ σ, RegShape σ → (tuples σ).Finite ∧ ∀ x ∈ tuples σ, (fibre σ x).Finite) ∧
    (∀ Φ : PChar p F L → ℂ,
      ∑ᶠ χ ∈ {χ | χ ∈ charSample p L S H ∧ RegularP p S Ks Is C₀ w H χ}, Φ χ =
        ∑ᶠ σ ∈ {σ | RegShape σ}, ∑ᶠ x ∈ tuples σ, ∑ᶠ χ ∈ fibre σ x, Φ χ) ∧
    (∀ σ x, (fibre σ x).encard ≤ E) ∧
    (∀ k : ℤ, (({q | q ∉ S ∧ Z < primeNorm q ∧ cell q = k} : Set (PrimeIdeal F)).ncard : ℤ) ≤
      size k) ∧
    (∑ᶠ σ ∈ {σ | RegShape σ}, (σ.2.map fun x => (size x.1 : ℝ)).prod) ≤
      H * Real.exp (C * b ^ 3) ∧
    (∀ g : PrimeIdeal F →₀ ZMod p,
      (∑ᶠ σ ∈ {σ | σ.1 = g ∧ RegShape σ},
          (2 : ℝ) ^ σ.2.length * (σ.2.map fun x => (size x.1 : ℝ)).prod) ≤
        H / setNorm g.support * Real.exp (C * b ^ 3)) ∧
    (∑ᶠ g ∈ {g : PrimeIdeal F →₀ ZMod p | ∃ σ, σ.1 = g ∧ RegShape σ}, (setNorm g.support)⁻¹) ≤
      C * b ^ (8 * kappa p F L)

def LocalCocycleFiniteness : Prop :=
  ∀ (D : Datum) (v : Place D.F) (M : Type) [AddCommGroup M] [Finite M]
    (ρ : decomposition D.L v →* AddMonoid.End M) (Z : AddMonoid.End M),
    (∃ k : ℕ, Nat.card M = D.p ^ k) → (∀ x : M, IsLocallyConstant fun g => ρ g x) →
    (∀ g, Z * ρ g = ρ g * Z) → Z ^ D.p = 1 →
  ∃ N : ℕ, ∀ ψ : decomposition D.L v →* Multiplicative (ZMod D.p), IsLocallyConstant ψ →
    {z : decomposition D.L v → M | IsLocallyConstant z ∧
      ∀ g h, z (g * h) = z g + (Z ^ (Multiplicative.toAdd (ψ g)).val * ρ g) (z h)}.encard ≤ N

def SelmerRankBound : Prop :=
  ∀ D : Datum,
    (∀ χ : PChar D.p D.F D.L,
      FiniteDimensional ℚ_[D.p] (selmerP D.p D.L D.ρ D.Z D.S D.C χ)) ∧
    ∃ C : ℝ, ∀ χ : PChar D.p D.F D.L,
      (selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) ≤
        C * (1 + ((supportSet D.p D.L D.S χ).ncard : ℝ))

end B0199.Moment.Arith
