module

public import B0155.Chain.Distance

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n : ℕ}

theorem coe_trans_swap {k : ℕ} (x : Fin k ↪ Fin n) (a b : Fin n) :
    ((x.trans (Equiv.swap a b).toEmbedding : Fin k ↪ Fin n) : Fin k → Fin n) =
      Equiv.swap a b ∘ x :=
  rfl

theorem interchangeRates_symm {k : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (x y : Fin k ↪ Fin n) :
    interchangeRates k w x y = interchangeRates k w y x := by
  unfold interchangeRates
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : ((y : Fin k → Fin n) = Equiv.swap a b ∘ x) ↔
      ((x : Fin k → Fin n) = Equiv.swap a b ∘ y) := by
    constructor <;> intro h <;> rw [h] <;> funext i <;> simp
  exact if_congr (and_congr_right' (and_congr h ne_comm)) rfl rfl

theorem interchangeRates_nonneg {k : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (x y : Fin k ↪ Fin n) : 0 ≤ interchangeRates k w x y := by
  unfold interchangeRates
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact hw a b
  · exact le_rfl

theorem isReversibleRates_interchangeRates {k : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) : IsReversibleRates (interchangeRates k w) :=
  ⟨interchangeRates_symm w, interchangeRates_nonneg hw⟩

theorem generator_interchangeRates_mulVec {k : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin k ↪ Fin n) → ℝ) (x : Fin k ↪ Fin n) :
    (generator (interchangeRates k w) *ᵥ f) x = ∑ a, ∑ b,
      if a < b then w a b * (f x - f (x.trans (Equiv.swap a b).toEmbedding)) else 0 := by
  rw [generator_mulVec_apply]
  unfold interchangeRates
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · rw [ite_eq_left hab]
    rw [Finset.sum_eq_single (x.trans (Equiv.swap a b).toEmbedding)]
    · by_cases hx : x.trans (Equiv.swap a b).toEmbedding = x
      · rw [hx]
        simp
      · rw [ite_eq_left ⟨hab, coe_trans_swap x a b, hx⟩]
    · intro y _ hy
      have : ¬ (y : Fin k → Fin n) = Equiv.swap a b ∘ x := fun h =>
        hy (DFunLike.coe_injective (h.trans (coe_trans_swap x a b).symm))
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hab]

theorem independentWalksRates_symm {k : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm)
    (x y : Fin k → Fin n) : independentWalksRates k w x y = independentWalksRates k w y x := by
  unfold independentWalksRates
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact if_congr ⟨fun h μ hμ => (h μ hμ).symm, fun h μ hμ => (h μ hμ).symm⟩ (hw.apply _ _).symm rfl

theorem independentWalksRates_nonneg {k : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (x y : Fin k → Fin n) : 0 ≤ independentWalksRates k w x y := by
  unfold independentWalksRates
  refine Finset.sum_nonneg fun ν _ => ?_
  split_ifs
  · exact hw _ _
  · exact le_rfl

theorem isReversibleRates_independentWalksRates {k : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hs : w.IsSymm) (hw : ∀ i j, 0 ≤ w i j) : IsReversibleRates (independentWalksRates k w) :=
  ⟨independentWalksRates_symm hs, independentWalksRates_nonneg hw⟩

theorem generator_independentWalksRates_mulVec {k : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin k → Fin n) → ℝ) (x : Fin k → Fin n) :
    (generator (independentWalksRates k w) *ᵥ f) x =
      ∑ ν, ∑ z, w (x ν) z * (f x - f (Function.update x ν z)) := by
  rw [generator_mulVec_apply]
  unfold independentWalksRates
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have himage : (Finset.univ.filter fun y : Fin k → Fin n => ∀ μ, μ ≠ ν → x μ = y μ) =
      Finset.univ.image (Function.update x ν) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨y ν, funext fun μ => ?_⟩
      by_cases hμ : μ = ν
      · subst hμ
        simp
      · rw [Function.update_of_ne hμ, h μ hμ]
    · rintro ⟨z, rfl⟩ μ hμ
      rw [Function.update_of_ne hμ]
  have h1 : ∀ y : Fin k → Fin n,
      (if ∀ μ, μ ≠ ν → x μ = y μ then w (x ν) (y ν) else 0) * (f x - f y) =
        if ∀ μ, μ ≠ ν → x μ = y μ then w (x ν) (y ν) * (f x - f y) else 0 := fun y => by
    split_ifs <;> simp
  simp only [h1]
  rw [← Finset.sum_filter, himage, Finset.sum_image fun z _ z' _ h =>
    Function.update_injective x ν h]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

end

end B0155
