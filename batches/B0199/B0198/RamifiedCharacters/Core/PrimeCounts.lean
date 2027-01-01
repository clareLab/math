module

public import B0198.RamifiedCharacters.Core.SupportSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter

variable {F : Type} [Field F] [NumberField F]

theorem ncard_primes_le_supports (Y : ℝ) {X : ℕ} (hY : Y ≤ X) :
    ({p : PrimeIdeal F | primeNorm p ≤ Y} : Set _).ncard ≤
      ({U : Finset (PrimeIdeal F) | ∏ q ∈ U, primeNorm q ≤ X} : Set _).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun p => {p}) (fun p hp => ?_)
    (fun p _ p' _ e => Finset.singleton_injective e) (finite_supports (X : ℝ))
  change ∏ q ∈ {p}, primeNorm q ≤ X
  rw [Finset.prod_singleton]
  exact le_trans hp hY

theorem exists_card_primes_le : ∃ c : ℝ, 0 < c ∧ ∀ Y : ℝ, 1 ≤ Y →
    (({p : PrimeIdeal F | primeNorm p ≤ Y} : Set _).ncard : ℝ) ≤ c * Y := by
  obtain ⟨C, hC⟩ := exists_card_supports_le (F := F)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hC
  refine ⟨|C| * (X₀ + 2) + 1, by positivity, fun Y hY => ?_⟩
  set X := max X₀ ⌈Y⌉₊
  have hYX : Y ≤ X := (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right X₀ ⌈Y⌉₊)
  have hX : (X : ℝ) ≤ (X₀ + 2) * Y := by
    have h1 : (X : ℝ) ≤ X₀ + ⌈Y⌉₊ := by
      have := max_le_add_of_nonneg (Nat.zero_le X₀) (Nat.zero_le ⌈Y⌉₊)
      exact_mod_cast this
    have h2 : (⌈Y⌉₊ : ℝ) ≤ Y + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h3 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
    nlinarith
  have hc := hX₀ X (le_max_left _ _)
  calc (({p : PrimeIdeal F | primeNorm p ≤ Y} : Set _).ncard : ℝ)
      ≤ (({U : Finset (PrimeIdeal F) | ∏ q ∈ U, primeNorm q ≤ X} : Set _).ncard : ℝ) := by
        exact_mod_cast ncard_primes_le_supports Y hYX
    _ ≤ C * X := hc
    _ ≤ |C| * X := mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)
    _ ≤ |C| * ((X₀ + 2) * Y) := mul_le_mul_of_nonneg_left hX (abs_nonneg C)
    _ ≤ (|C| * (X₀ + 2) + 1) * Y := by nlinarith [abs_nonneg C]

end B0198.Moment
