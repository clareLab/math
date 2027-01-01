module

public import B0198.Statements.Main
public import B0198.Arithmetic.Defs
public import B0198.RamifiedCharacters.Defs
public import B0198.Moment.Defs
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Filter Topology
open scoped nonZeroDivisors

def GaloisRectangle : Prop :=
  ∀ (n : ℕ) (c : ℝ), 0 < c → ∃ K₀ : ℝ, 0 < K₀ ∧
  ∀ (T L : Type) [Field T] [NumberField T] [Field L] [Algebra T L] [IsAlgClosure T L],
    Module.finrank ℚ T ≤ n →
  ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
  ∀ (r : ℕ) (ψ : Fin r → Gal(L/T) →* ℤˣ) (Z : Fin r → Finset (PrimeIdeal T)),
    (∀ i, Continuous (ψ i)) →
    (∀ i (p : PrimeIdeal T), p ∉ Z i → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
      ∀ g ∈ P.inertia Gal(L/T), ψ i g = 1) →
    (∀ i, (Ideal.absNorm (rayModulus (Z i)) : ℝ) ≤ A ^ C₀) →
    (∀ i j, i ≠ j → ∃ g, ψ i g ≠ ψ j g) →
  ∀ (s : Finset (PrimeIdeal T)) (P : PrimeIdeal T → Ideal (𝓞 L)) (φ : PrimeIdeal T → Gal(L/T)),
    (∀ p ∈ s, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal ∧ IsFrobenius L p (P p) (φ p)) →
    (∀ p ∈ s, ∀ i, p ∉ Z i) → (∀ p ∈ s, primeNorm p ∈ Set.Icc B (2 * B)) →
    (r : ℝ) ≤ c * A → (s.card : ℝ) ≤ c * B →
  ∀ (u : Fin r → ℂ) (v : PrimeIdeal T → ℂ), (∀ i, ‖u i‖ ≤ 1) → (∀ p ∈ s, ‖v p‖ ≤ 1) →
    ‖∑ i, ∑ p ∈ s, u i * v p * ((((ψ i (φ p) : ℤˣ) : ℤ)) : ℂ)‖ ≤
      K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
        (absoluteDiscriminant T * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))

def GaloisRectangleDyadic : Prop :=
  ∀ (n : ℕ) (c : ℝ), 0 < c → ∃ K₀ : ℝ, 0 < K₀ ∧
  ∀ (T L : Type) [Field T] [NumberField T] [Field L] [Algebra T L] [IsAlgClosure T L],
    Module.finrank ℚ T ≤ n →
  ∀ (A B C₀ : ℝ), 2 ≤ A → 2 ≤ B → 1 ≤ C₀ →
  ∀ (r : ℕ) (ψ : Fin r → Gal(L/T) →* ℤˣ) (Z : Fin r → Finset (PrimeIdeal T)),
    (∀ i, Continuous (ψ i)) →
    (∀ i (p : PrimeIdeal T), (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z i) →
    (∀ i (p : PrimeIdeal T), p ∉ Z i → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
      ∀ g ∈ P.inertia Gal(L/T), ψ i g = 1) →
    (∀ i, (Ideal.absNorm (rayModulus (Z i)) : ℝ) ≤ A ^ C₀) →
    (∀ i j, i ≠ j → ∃ g, ψ i g ≠ ψ j g) →
  ∀ (s : Finset (PrimeIdeal T)) (P : PrimeIdeal T → Ideal (𝓞 L)) (φ : PrimeIdeal T → Gal(L/T)),
    (∀ p ∈ s, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal ∧ IsFrobenius L p (P p) (φ p)) →
    (∀ p ∈ s, ∀ i, p ∉ Z i) → (∀ p ∈ s, primeNorm p ∈ Set.Icc B (2 * B)) →
    (r : ℝ) ≤ c * A → (s.card : ℝ) ≤ c * B →
  ∀ (u : Fin r → ℂ) (v : PrimeIdeal T → ℂ), (∀ i, ‖u i‖ ≤ 1) → (∀ p ∈ s, ‖v p‖ ≤ 1) →
    ‖∑ i, ∑ p ∈ s, u i * v p * ((((ψ i (φ p) : ℤˣ) : ℤ)) : ℂ)‖ ≤
      K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
        (absoluteDiscriminant T * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))

def FrobeniusDetection : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)), (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) →
  ∀ (K : IntermediateField F L), FiniteDimensional F K → IsGalois F K →
  ∀ (U : Type) [AddCommGroup U] [Module (ZMod 2) U] [Finite U] [DistribMulAction Gal(L/F) U],
    (∀ x : U, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F))) →
    (∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x) →
    (∀ p : PrimeIdeal F, p ∉ S → ∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ x : U, g • x = x) →
  ∀ φ : PrimeIdeal F → Gal(L/F), (∀ p, IsFrobenius L p (primeAbove L p) (φ p)) →
  ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ ∀ᶠ X : ℕ in atTop,
    let b := Real.log (Real.log X)
    (({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
        ((({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a)) ∧ primeNorm p ≤ Real.exp (b ^ 8)}
          : Set (PrimeIdeal F)).ncard : ℕ) : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
        ∃ z : Gal(L/F) → U, IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + g • z h) ∧
          (∃ g ∈ K.fixingSubgroup, z g ≠ 0) ∧
          (∀ p : PrimeIdeal F, p ∉ S →
            (Even (ord p (Quotient.out a)) ∨ Real.exp (b ^ 8) < primeNorm p) →
            ∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0) ∧
          ∀ p : PrimeIdeal F, p ∉ S → ¬ Even (ord p (Quotient.out a)) →
            Real.exp (b ^ 8) < primeNorm p →
            (∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup) → z (φ p) = 0}
      : Set (SquareClass F)).ncard : ℝ) ≤ C₁ * X * Real.exp (-c * b)

def Regular {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)) (Ks : List (IntermediateField F L)) (Is : List (ℝ → ℝ × ℝ))
    (C₀ w : ℝ) (X : ℕ) (a : SquareClass F) : Prop :=
  let b := Real.log (Real.log X)
  let Z := Real.exp (b ^ 8)
  let ρ := 1 + Real.exp (-b)
  let s : Set (PrimeIdeal F) := {p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}
  let large : Set (PrimeIdeal F) := {p ∈ s | Z < primeNorm p}
  let small : Set (PrimeIdeal F) := {p ∈ s | primeNorm p ≤ Z}
  let cell : PrimeIdeal F → ℤ := fun p => ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋
  let ll : PrimeIdeal F → ℝ := fun p =>
    if primeNorm p ≤ Z then Real.log (Real.log (primeNorm p))
    else Real.log (Real.log (Z * ρ ^ cell p))
  let split : IntermediateField F L → PrimeIdeal F → Prop := fun K p =>
    ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup
  (s.ncard : ℝ) ≤ C₀ * b ∧ (small.ncard : ℝ) ≤ b ^ (1/10 : ℝ) ∧
  (∀ t : ℝ, ({p ∈ s | t ≤ ll p ∧ ll p ≤ t + w}.ncard : ℝ) ≤ b ^ (1/5 : ℝ)) ∧
  (∀ p ∈ large, ∀ q ∈ large, p ≠ q → cell p ≠ cell q) ∧
  (∏ᶠ p ∈ large, Z * ρ ^ (cell p + 1)) * (∏ᶠ p ∈ small, primeNorm p) *
      (localWeight S (localize S a))⁻¹ ≤ X ∧
  ∀ K ∈ Ks, ∀ I ∈ Is, (({p ∈ large | (I b).1 ≤ ll p ∧ ll p ≤ (I b).2 ∧ split K p}.ncard : ℝ) ≥
      ((I b).2 - (I b).1) / (8 * Module.finrank F K))

def SupportMoments : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)), (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) →
  ∀ (Ks : List (IntermediateField F L)), (∀ K ∈ Ks, FiniteDimensional F K ∧ IsGalois F K) →
  ∀ (Is : List (ℝ → ℝ × ℝ)) (δ : ℝ), 0 < δ →
    (∀ I ∈ Is, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) →
  ∃ C₀ w : ℝ, 0 < C₀ ∧ 0 < w ∧
    (∀ M : ℕ, ∃ D : ℝ, ∀ᶠ X : ℕ in atTop,
      mass Set.univ (fun a => ¬ Regular S Ks Is C₀ w X a) X * Real.log (Real.log X) ^ M ≤ D) ∧
    (∀ h : ℕ, ∃ D : ℝ, ∀ᶠ X : ℕ in atTop,
      average Set.univ (fun a => (1 + (({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}
        : Set (PrimeIdeal F)).ncard : ℝ)) ^ (2 * h)) X ≤ D * (1 + Real.log (Real.log X)) ^ (2 * h))

open scoped Classical in
def GridDecomposition : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)), (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) →
    Subgroup.closure {c : ClassGroup (𝓞 F) | ∃ p ∈ S, ∃ h : p.asIdeal ∈ (Ideal (𝓞 F))⁰,
      c = ClassGroup.mk0 ⟨p.asIdeal, h⟩} = ⊤ →
  ∀ (Ks : List (IntermediateField F L)), (∀ K ∈ Ks, FiniteDimensional F K ∧ IsGalois F K) →
  ∀ (Is : List (ℝ → ℝ × ℝ)) (δ : ℝ), 0 < δ →
    (∀ I ∈ Is, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) →
  ∀ (C₀ w : ℝ), 0 < C₀ → 0 < w →
  ∃ (C C' : ℝ) (X₀ : ℕ), ∀ X : ℕ, X₀ ≤ X →
    let b := Real.log (Real.log X)
    let Z := Real.exp (b ^ 8)
    let ρ := 1 + Real.exp (-b)
    let cell : PrimeIdeal F → ℤ := fun p => ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋
    let ll : PrimeIdeal F → ℝ := fun p =>
      if primeNorm p ≤ Z then Real.log (Real.log (primeNorm p))
      else Real.log (Real.log (Z * ρ ^ cell p))
    let split : IntermediateField F L → PrimeIdeal F → Prop := fun K p =>
      ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup
    let level : ℤ → ℝ := fun k => Real.log (Real.log (Z * ρ ^ k))
    let size : ℤ → ℤ := fun k => ⌈2 * (Module.finrank ℚ F : ℝ) * Z * ρ ^ (k + 1)⌉
    let cand : ℤ × (Fin Ks.length → Bool) → Set (PrimeIdeal F) := fun e =>
      {p | p ∉ S ∧ Z < primeNorm p ∧ cell p = e.1 ∧ ∀ m, (split (Ks.get m) p ↔ e.2 m = true)}
    let valid : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        Prop := fun σ =>
      σ.2.2.Pairwise (fun x y => x.1 < y.1) ∧ (∀ x ∈ σ.2.2, 0 ≤ x.1) ∧
        ∀ q ∈ σ.2.1, q ∉ S ∧ primeNorm q ≤ Z
    let tuples : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        Set (List (PrimeIdeal F)) := fun σ =>
      {p | valid σ ∧ List.Forall₂ (fun q e => q ∈ cand e) p σ.2.2}
    let fibre : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        List (PrimeIdeal F) → Set (SquareClass F) := fun σ p =>
      {a | {q | q ∉ S ∧ ¬ Even (ord q (Quotient.out a))} = ↑σ.2.1 ∪ {q | q ∈ p} ∧
        localize S a = σ.1}
    let RegShape : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        Prop := fun σ =>
      valid σ ∧ ((σ.2.1.card + σ.2.2.length : ℕ) : ℝ) ≤ C₀ * b ∧
      (σ.2.1.card : ℝ) ≤ b ^ (1/10 : ℝ) ∧
      (∀ t : ℝ, (((σ.2.1.filter fun q => t ≤ ll q ∧ ll q ≤ t + w).card +
          σ.2.2.countP (fun x => t ≤ level x.1 ∧ level x.1 ≤ t + w) : ℕ) : ℝ) ≤
        b ^ (1/5 : ℝ)) ∧
      (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod * (∏ q ∈ σ.2.1, primeNorm q) *
          (localWeight S σ.1)⁻¹ ≤ X ∧
      ∀ m : Fin Ks.length, ∀ I ∈ Is,
        ((σ.2.2.countP fun x => (I b).1 ≤ level x.1 ∧ level x.1 ≤ (I b).2 ∧ x.2 m = true : ℕ)
          : ℝ) ≥ ((I b).2 - (I b).1) / (8 * Module.finrank F (Ks.get m))
    (∀ σ, ∀ p ∈ tuples σ, ∀ a ∈ fibre σ p, (Regular S Ks Is C₀ w X a ↔ RegShape σ) ∧
      (RegShape σ → discriminantNorm a ≤ X)) ∧
    {σ | RegShape σ}.Finite ∧
    (∀ σ, RegShape σ → (tuples σ).Finite ∧ ∀ p ∈ tuples σ, (fibre σ p).Finite) ∧
    (∀ Φ : SquareClass F → ℂ,
      ∑ᶠ a ∈ {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Regular S Ks Is C₀ w X a}, Φ a =
        ∑ᶠ σ ∈ {σ | RegShape σ}, ∑ᶠ p ∈ tuples σ, ∑ᶠ a ∈ fibre σ p, Φ a) ∧
    (∀ σ p, ((fibre σ p).ncard : ℝ) ≤ C') ∧
    (∀ k : ℤ, (({p | p ∉ S ∧ Z < primeNorm p ∧ cell p = k} : Set (PrimeIdeal F)).ncard : ℤ) ≤
      size k) ∧
    (∑ᶠ σ ∈ {σ | RegShape σ}, (σ.2.2.map fun x => (size x.1 : ℝ)).prod) ≤
      X * Real.exp (C * b ^ 2) ∧
    ∀ (ξ : LocalClasses S) (t : Finset (PrimeIdeal F)),
      (∑ᶠ σ ∈ {σ | σ.1 = ξ ∧ σ.2.1 = t ∧ RegShape σ}, (2 : ℝ) ^ σ.2.2.length) ≤
        Real.exp (C * b ^ 2)

def IsEnlargedAll : Prop :=
  ∀ D : B0198.Moment.Datum, B0198.Moment.IsEnlargedSet D (B0198.Moment.enlargedSet D)

open scoped Classical in
def PrefixFieldBounds : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 7 ≤ k →
    let K₀ := B0198.Moment.residualField D d.lattice
    let S' := B0198.Moment.enlargedSet D
    let Admissible : Set Gal(D.L/D.F) → (Fin k → PrimeIdeal D.F × PrimeIdeal D.F) →
        (Fin k → Gal(D.L/D.F) → ZMod 2) →
        (Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k) → Prop := fun E P η f =>
      (∀ i, (2 : 𝓞 D.F) ∉ (P i).1.asIdeal ∧ (2 : 𝓞 D.F) ∉ (P i).2.asIdeal ∧
        (P i).1 ∉ S' ∧ (P i).2 ∉ S') ∧
      (∀ i, IsLocallyConstant (η i) ∧ ∀ g h, η i (g * h) = η i g + η i h) ∧
      (∀ i (q : PrimeIdeal D.F), q ∉ S' → (∀ j, q ≠ (P j).1 ∧ q ≠ (P j).2) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i g = 0) ∧
      B0198.Moment.PrefixProblem d E P η f
    ∃ J : ℕ,
      (∀ E P η f, Admissible E P η f →
        let K := B0198.Moment.prefixField d η f
        FiniteDimensional D.F K ∧ IsGalois D.F K ∧ K₀ ≤ K ∧
        (∃ m ≤ k + 2 ^ k * D.n, Module.finrank D.F K = 2 ^ m * Module.finrank D.F K₀) ∧
        ∀ q : PrimeIdeal D.F, q ∉ S' → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) →
          (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ K.fixingSubgroup) ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (E : ι → Set Gal(D.L/D.F))
        (P : ι → Fin k → PrimeIdeal D.F × PrimeIdeal D.F)
        (η : ι → Fin k → Gal(D.L/D.F) → ZMod 2)
        (f : ι → Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
        (R : Finset (PrimeIdeal D.F)),
        Fintype.card ι ≤ 2 ^ k → (∀ i, Admissible (E i) (P i) (η i) (f i)) →
        (∀ i j, (P i j).1 ∈ R ∧ (P i j).2 ∈ R) → R.card ≤ 3 * k →
        let T := ⨆ i, B0198.Moment.prefixField d (η i) (f i)
        let U := {ψ : Gal(D.L/T) →* ℤˣ // Continuous ψ ∧ ∀ q : PrimeIdeal D.F, q ∉ S' →
          q ∉ R → ∀ Q : Ideal (𝓞 D.L), Q.IsPrime → Q.LiesOver q.asIdeal →
            ∀ g ∈ Q.inertia Gal(D.L/T), ψ g = 1}
        (Finite U ∧ Nat.card U ≤ J) ∧
        Nat.card (ClassGroup (𝓞 T) ⧸
          (powMonoidHom 2 : ClassGroup (𝓞 T) →* ClassGroup (𝓞 T)).range) ≤ J ∧
        ∀ [NumberField K₀] [NumberField T],
          let r := (k + 2 ^ k * D.n) * 2 ^ k
          Real.log (absoluteDiscriminant T) ≤
            2 ^ r * Real.log (absoluteDiscriminant K₀) +
              r * 2 ^ (r - 1) * Module.finrank D.F K₀ *
                (3 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ S', Real.log (primeNorm p) +
                  ∑ p ∈ R, (Real.log (primeNorm p) + 1))

def PrefixFieldStructure : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ) (E : Set Gal(D.L/D.F))
    (P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k),
    (∀ i, IsLocallyConstant (η i) ∧ ∀ g h, η i (g * h) = η i g + η i h) →
    (∀ i (q : PrimeIdeal D.F), q ∉ B0198.Moment.enlargedSet D →
      (∀ j, q ≠ (P j).1 ∧ q ≠ (P j).2) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i g = 0) →
    B0198.Moment.PrefixProblem d E P η f →
    let K₀ := B0198.Moment.residualField D d.lattice
    let K := B0198.Moment.prefixField d η f
    FiniteDimensional D.F K ∧ IsGalois D.F K ∧ K₀ ≤ K ∧
      (∃ m ≤ k + 2 ^ k * D.n, Module.finrank D.F K = 2 ^ m * Module.finrank D.F K₀) ∧
      ∀ q : PrimeIdeal D.F, q ∉ B0198.Moment.enlargedSet D → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) →
        (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ K.fixingSubgroup

open scoped Classical in
def PrefixCompositumBounds : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ),
    let K₀ := B0198.Moment.residualField D d.lattice
    let S' := B0198.Moment.enlargedSet D
    ∃ J : ℕ,
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (E : ι → Set Gal(D.L/D.F))
        (P : ι → Fin k → PrimeIdeal D.F × PrimeIdeal D.F)
        (η : ι → Fin k → Gal(D.L/D.F) → ZMod 2)
        (f : ι → Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
        (R : Finset (PrimeIdeal D.F)),
        Fintype.card ι ≤ 2 ^ k →
        (∀ i j, IsLocallyConstant (η i j) ∧ ∀ g h, η i j (g * h) = η i j g + η i j h) →
        (∀ i j (q : PrimeIdeal D.F), q ∉ S' → (∀ l, q ≠ (P i l).1 ∧ q ≠ (P i l).2) →
          ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i j g = 0) →
        (∀ i, B0198.Moment.PrefixProblem d (E i) (P i) (η i) (f i)) →
        (∀ i j, (P i j).1 ∈ R ∧ (P i j).2 ∈ R) → R.card ≤ 3 * k →
        let T := ⨆ i, B0198.Moment.prefixField d (η i) (f i)
        let U := {ψ : Gal(D.L/T) →* ℤˣ // Continuous ψ ∧ ∀ q : PrimeIdeal D.F, q ∉ S' →
          q ∉ R → ∀ Q : Ideal (𝓞 D.L), Q.IsPrime → Q.LiesOver q.asIdeal →
            ∀ g ∈ Q.inertia Gal(D.L/T), ψ g = 1}
        FiniteDimensional D.F T ∧ IsGalois D.F T ∧ K₀ ≤ T ∧
        (∃ s ≤ (k + 2 ^ k * D.n) * 2 ^ k,
          Module.finrank D.F T = 2 ^ s * Module.finrank D.F K₀) ∧
        (Finite U ∧ Nat.card U ≤ J) ∧
        Nat.card (ClassGroup (𝓞 T) ⧸
          (powMonoidHom 2 : ClassGroup (𝓞 T) →* ClassGroup (𝓞 T)).range) ≤ J

def TwoPowerDiscriminantBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (K₀ T : IntermediateField F L) [NumberField K₀] [NumberField T] [IsGalois F K₀]
    [IsGalois F T], K₀ ≤ T → ∀ s : ℕ, Module.finrank F T = 2 ^ s * Module.finrank F K₀ →
    ∀ A : Finset (PrimeIdeal F), (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ A) →
    (∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup) →
    Real.log (absoluteDiscriminant T) ≤ 2 ^ s * Real.log (absoluteDiscriminant K₀) +
      s * 2 ^ (s - 1) * Module.finrank F K₀ *
        (2 * Module.finrank ℚ F * Real.log 2 + ∑ p ∈ A, Real.log (primeNorm p))

open scoped Classical in
def GridDecompositionAll : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)), (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) →
  ∀ (Ks : List (IntermediateField F L)), (∀ K ∈ Ks, FiniteDimensional F K ∧ IsGalois F K) →
  ∀ (Is : List (ℝ → ℝ × ℝ)) (δ : ℝ), 0 < δ →
    (∀ I ∈ Is, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) →
  ∀ (C₀ w : ℝ), 0 < C₀ → 0 < w →
  ∃ (C C' : ℝ) (X₀ : ℕ), ∀ X : ℕ, X₀ ≤ X →
    let b := Real.log (Real.log X)
    let Z := Real.exp (b ^ 8)
    let ρ := 1 + Real.exp (-b)
    let cell : PrimeIdeal F → ℤ := fun p => ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋
    let ll : PrimeIdeal F → ℝ := fun p =>
      if primeNorm p ≤ Z then Real.log (Real.log (primeNorm p))
      else Real.log (Real.log (Z * ρ ^ cell p))
    let split : IntermediateField F L → PrimeIdeal F → Prop := fun K p =>
      ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup
    let level : ℤ → ℝ := fun k => Real.log (Real.log (Z * ρ ^ k))
    let size : ℤ → ℤ := fun k => ⌈2 * (Module.finrank ℚ F : ℝ) * Z * ρ ^ (k + 1)⌉
    let cand : ℤ × (Fin Ks.length → Bool) → Set (PrimeIdeal F) := fun e =>
      {p | p ∉ S ∧ Z < primeNorm p ∧ cell p = e.1 ∧ ∀ m, (split (Ks.get m) p ↔ e.2 m = true)}
    let valid : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        Prop := fun σ =>
      σ.2.2.Pairwise (fun x y => x.1 < y.1) ∧ (∀ x ∈ σ.2.2, 0 ≤ x.1) ∧
        ∀ q ∈ σ.2.1, q ∉ S ∧ primeNorm q ≤ Z
    let tuples : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        Set (List (PrimeIdeal F)) := fun σ =>
      {p | valid σ ∧ List.Forall₂ (fun q e => q ∈ cand e) p σ.2.2}
    let fibre : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        List (PrimeIdeal F) → Set (SquareClass F) := fun σ p =>
      {a | {q | q ∉ S ∧ ¬ Even (ord q (Quotient.out a))} = ↑σ.2.1 ∪ {q | q ∈ p} ∧
        localize S a = σ.1}
    let RegShape : LocalClasses S × Finset (PrimeIdeal F) × List (ℤ × (Fin Ks.length → Bool)) →
        Prop := fun σ =>
      valid σ ∧ ((σ.2.1.card + σ.2.2.length : ℕ) : ℝ) ≤ C₀ * b ∧
      (σ.2.1.card : ℝ) ≤ b ^ (1/10 : ℝ) ∧
      (∀ t : ℝ, (((σ.2.1.filter fun q => t ≤ ll q ∧ ll q ≤ t + w).card +
          σ.2.2.countP (fun x => t ≤ level x.1 ∧ level x.1 ≤ t + w) : ℕ) : ℝ) ≤
        b ^ (1/5 : ℝ)) ∧
      (σ.2.2.map fun x => Z * ρ ^ (x.1 + 1)).prod * (∏ q ∈ σ.2.1, primeNorm q) *
          (localWeight S σ.1)⁻¹ ≤ X ∧
      ∀ m : Fin Ks.length, ∀ I ∈ Is,
        ((σ.2.2.countP fun x => (I b).1 ≤ level x.1 ∧ level x.1 ≤ (I b).2 ∧ x.2 m = true : ℕ)
          : ℝ) ≥ ((I b).2 - (I b).1) / (8 * Module.finrank F (Ks.get m))
    (∀ σ, ∀ p ∈ tuples σ, ∀ a ∈ fibre σ p, (Regular S Ks Is C₀ w X a ↔ RegShape σ) ∧
      (RegShape σ → discriminantNorm a ≤ X)) ∧
    {σ | RegShape σ}.Finite ∧
    (∀ σ, RegShape σ → (tuples σ).Finite ∧ ∀ p ∈ tuples σ, (fibre σ p).Finite) ∧
    (∀ Φ : SquareClass F → ℂ,
      ∑ᶠ a ∈ {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Regular S Ks Is C₀ w X a}, Φ a =
        ∑ᶠ σ ∈ {σ | RegShape σ}, ∑ᶠ p ∈ tuples σ, ∑ᶠ a ∈ fibre σ p, Φ a) ∧
    (∀ σ p, ((fibre σ p).ncard : ℝ) ≤ C') ∧
    (∀ k : ℤ, (({p | p ∉ S ∧ Z < primeNorm p ∧ cell p = k} : Set (PrimeIdeal F)).ncard : ℤ) ≤
      size k) ∧
    (∑ᶠ σ ∈ {σ | RegShape σ}, (σ.2.2.map fun x => (size x.1 : ℝ)).prod) ≤
      X * Real.exp (C * b ^ 2) ∧
    ∀ (ξ : LocalClasses S) (t : Finset (PrimeIdeal F)),
      (∑ᶠ σ ∈ {σ | σ.1 = ξ ∧ σ.2.1 = t ∧ RegShape σ}, (2 : ℝ) ^ σ.2.2.length) ≤
        Real.exp (C * b ^ 2)

def SampleDensity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * X ≤ Nat.card (sample (Set.univ : Set (SquareClass F)) X)

def SampleDensityBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    c * X ≤ Nat.card (sample (Set.univ : Set (SquareClass F)) X) ∧
      (Nat.card (sample (Set.univ : Set (SquareClass F)) X) : ℝ) ≤ C * X

def InteriorEndpointMass : Prop :=
  ∀ (D : B0198.Moment.Datum) (k : ℕ), 7 ≤ k →
    Tendsto (fun X : ℕ => mass Set.univ (fun a : SquareClass D.F =>
      ∃ p ∈ B0198.Moment.largePrimes D X a, ∃ i : ℕ, 0 < i ∧ i < k ∧
        Real.log (Real.log (Real.exp (B0198.Moment.bOf X ^ 8) *
          (1 + Real.exp (-B0198.Moment.bOf X)) ^
            ⌊Real.log (primeNorm p / Real.exp (B0198.Moment.bOf X ^ 8)) /
              Real.log (1 + Real.exp (-B0198.Moment.bOf X))⌋)) =
        B0198.Moment.bOf X ^ (0.35 : ℝ) +
          i * (B0198.Moment.bOf X ^ (0.45 : ℝ) - B0198.Moment.bOf X ^ (0.35 : ℝ)) / k) X)
      atTop (𝓝 0)

def LocalClassFromCharacters : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (a a' : SquareClass F),
    (∀ p : PrimeIdeal F, (∀ g ∈ decomposition L (.inl p),
      quadraticCharacter L a g = quadraticCharacter L a' g) →
        localClass (p.adicCompletion F) a = localClass (p.adicCompletion F) a') ∧
    ∀ v : InfinitePlace F, (∀ g ∈ decomposition L (.inr v),
      quadraticCharacter L a g = quadraticCharacter L a' g) →
        localClass v.Completion a = localClass v.Completion a'

end B0198.Moment.Arith
