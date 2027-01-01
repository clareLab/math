module

public import B0198.Densities.Averages

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic Filter Topology Finset
open scoped Classical

theorem indicator_of_true {p : Prop} (hp : p) : B0198.Sums.indicator p = 1 := by
  unfold B0198.Sums.indicator
  simp [hp]

theorem indicator_of_false {p : Prop} (hp : ¬p) : B0198.Sums.indicator p = 0 := by
  unfold B0198.Sums.indicator
  simp [hp]

theorem indicator_nonneg (p : Prop) : 0 ≤ B0198.Sums.indicator p := by
  rcases Classical.em p with hp | hp
  · rw [indicator_of_true hp]
    exact zero_le_one
  · rw [indicator_of_false hp]

theorem indicator_le_one (p : Prop) : B0198.Sums.indicator p ≤ 1 := by
  rcases Classical.em p with hp | hp
  · rw [indicator_of_true hp]
  · rw [indicator_of_false hp]
    exact zero_le_one

theorem indicator_mono {p q : Prop} (h : p → q) :
    B0198.Sums.indicator p ≤ B0198.Sums.indicator q := by
  rcases Classical.em p with hp | hp
  · rw [indicator_of_true hp, indicator_of_true (h hp)]
  · rw [indicator_of_false hp]
    exact indicator_nonneg q

theorem indicator_le_add {p q s : Prop} (h : p → q ∨ s) :
    B0198.Sums.indicator p ≤ B0198.Sums.indicator q + B0198.Sums.indicator s := by
  rcases Classical.em p with hp | hp
  · rw [indicator_of_true hp]
    rcases h hp with hq | hs
    · rw [indicator_of_true hq]
      linarith [indicator_nonneg s]
    · rw [indicator_of_true hs]
      linarith [indicator_nonneg q]
  · rw [indicator_of_false hp]
    linarith [indicator_nonneg q, indicator_nonneg s]

theorem indicator_or {q s : Prop} (h : ¬(q ∧ s)) :
    B0198.Sums.indicator (q ∨ s) = B0198.Sums.indicator q + B0198.Sums.indicator s := by
  rcases Classical.em q with hq | hq
  · have hs : ¬s := fun hs => h ⟨hq, hs⟩
    rw [indicator_of_true (Or.inl hq), indicator_of_true hq, indicator_of_false hs, add_zero]
  · rcases Classical.em s with hs | hs
    · rw [indicator_of_true (Or.inr hs), indicator_of_false hq, indicator_of_true hs, zero_add]
    · rw [indicator_of_false (by tauto), indicator_of_false hq, indicator_of_false hs, add_zero]

variable {F : Type} [Field F] [NumberField F]

theorem mass_nonneg (U : Set (SquareClass F)) (P : SquareClass F → Prop) (X : ℕ) :
    0 ≤ mass U P X :=
  average_nonneg (fun _ => indicator_nonneg _) X

theorem mass_le_one (U : Set (SquareClass F)) (P : SquareClass F → Prop) (X : ℕ) :
    mass U P X ≤ 1 := by
  rw [mass_eq]
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

theorem mass_mono {U : Set (SquareClass F)} {P Q : SquareClass F → Prop} (h : ∀ a, P a → Q a)
    (X : ℕ) : mass U P X ≤ mass U Q X :=
  average_mono (fun a => indicator_mono (h a)) X

theorem mass_le_add {U : Set (SquareClass F)} {P Q R : SquareClass F → Prop}
    (h : ∀ a, P a → Q a ∨ R a) (X : ℕ) : mass U P X ≤ mass U Q X + mass U R X := by
  rw [mass, mass, mass, ← average_add]
  exact average_mono (fun a => indicator_le_add (h a)) X

theorem mass_or {U : Set (SquareClass F)} {Q R : SquareClass F → Prop}
    (h : ∀ a, ¬(Q a ∧ R a)) (X : ℕ) :
    mass U (fun a => Q a ∨ R a) X = mass U Q X + mass U R X := by
  rw [mass, mass, mass, ← average_add]
  congr 1
  funext a
  exact indicator_or (h a)

theorem mass_congr {U : Set (SquareClass F)} {P Q : SquareClass F → Prop}
    (h : ∀ a, P a ↔ Q a) : mass U P = mass U Q := by
  have : P = Q := funext fun a => propext (h a)
  rw [this]

theorem tendsto_mass_of_le_add {U : Set (SquareClass F)} {P Q R : SquareClass F → Prop}
    {ρ : ℝ} (h1 : ∀ a, P a → Q a ∨ R a) (h2 : ∀ a, Q a → P a ∨ R a)
    (hQ : Tendsto (mass U Q) atTop (𝓝 ρ)) (hR : Tendsto (mass U R) atTop (𝓝 0)) :
    Tendsto (mass U P) atTop (𝓝 ρ) := by
  have hu : Tendsto (fun X => mass U Q X + mass U R X) atTop (𝓝 ρ) := by
    simpa using hQ.add hR
  have hl : Tendsto (fun X => mass U Q X - mass U R X) atTop (𝓝 ρ) := by
    simpa using hQ.sub hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun X => ?_) (fun X => mass_le_add h1 X)
  have := mass_le_add (U := U) h2 X
  change mass U Q X - mass U R X ≤ mass U P X
  linarith

end B0198.Twists
