module

public import B0198.Moment.Arith.Conditions

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

def RegularSupport {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (S : Finset (PrimeIdeal F)) (Ks : List (IntermediateField F L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ) (X : ℕ) (ξ : LocalClasses S)
    (s : Set (PrimeIdeal F)) : Prop :=
  let b := Real.log (Real.log X)
  let Z := Real.exp (b ^ 8)
  let ρ := 1 + Real.exp (-b)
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
      (localWeight S ξ)⁻¹ ≤ X ∧
  ∀ K ∈ Ks, ∀ I ∈ Is, (({p ∈ large | (I b).1 ≤ ll p ∧ ll p ≤ (I b).2 ∧ split K p}.ncard : ℝ) ≥
      ((I b).2 - (I b).1) / (8 * Module.finrank F K))

theorem regular_iff_regularSupport {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (S : Finset (PrimeIdeal F))
    (Ks : List (IntermediateField F L)) (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ) (X : ℕ)
    (a : SquareClass F) :
    Arith.Regular S Ks Is C₀ w X a ↔
      RegularSupport S Ks Is C₀ w X (localize S a) (oddSupport S a) :=
  Iff.rfl

end B0198.Moment
