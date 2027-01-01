module

public import B0198.Moment.Means.BoxAssembly

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset Filter Topology

variable {D : Datum}

theorem card_specSet_le (d : LowDatum D) (k X R : ℕ)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (x : FrameData D k) :
    ((specSet d k X R hfin x).card : ℝ) ≤
      ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) *
        (columnSet_finite d k X hfin x).toFinset.card *
          (labelSet_finite d k X hfin x).toFinset.card *
            (1 + ((liftSetOf d k X R x).card : ℝ)) ^ (liftExponent d k X R x + 1) := by
  classical
  have h1 : (specSet d k X R hfin x).card = (tableSet_finite d k X hfin R x).toFinset.card *
      ((columnSet_finite d k X hfin x).toFinset.card *
        ((labelSet_finite d k X hfin x).toFinset.card *
          ∑ s ∈ (range (liftExponent d k X R x + 1)).powerset.erase ∅,
            (liftSetOf d k X R x).card ^ s.card)) := by
    simp only [specSet, Finset.card_product, Finset.card_sigma, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 := sum_powerset_pow (range (liftExponent d k X R x + 1))
    ((liftSetOf d k X R x).card : ℝ)
  rw [Finset.card_range] at h3
  have h2 : (∑ s ∈ (range (liftExponent d k X R x + 1)).powerset.erase ∅,
      ((liftSetOf d k X R x).card : ℝ) ^ s.card) ≤
        (1 + ((liftSetOf d k X R x).card : ℝ)) ^ (liftExponent d k X R x + 1) := by
    rw [← h3]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => by positivity
  rw [h1]
  push_cast
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity :
    (0 : ℝ) ≤ ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) *
      (columnSet_finite d k X hfin x).toFinset.card *
        (labelSet_finite d k X hfin x).toFinset.card)
  calc _ = ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) *
        (columnSet_finite d k X hfin x).toFinset.card *
          (labelSet_finite d k X hfin x).toFinset.card *
            ∑ s ∈ (range (liftExponent d k X R x + 1)).powerset.erase ∅,
              ((liftSetOf d k X R x).card : ℝ) ^ s.card := by ring
    _ ≤ _ := h4

theorem specificationWeight_of
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (d : LowDatum D) (R k : ℕ)
    (htab : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) *
        (columnSet_finite d k X hfin x).toFinset.card *
          (labelSet_finite d k X hfin x).toFinset.card ≤ Real.exp (C * (1 + bOf X) ^ 3))
    (hlift : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      (1 + ((liftSetOf d k X R x).card : ℝ)) ^ (liftExponent d k X R x + 1) ≤
        Real.exp (C * (1 + bOf X) ^ 3))
    (hbox : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∑ x ∈ (frameSet_finite d k X hfin).toFinset,
      (boxCount (mkFrame d k X x) : ℝ) ≤ X * Real.exp (C * (1 + bOf X) ^ 3)) :
    ∃ Cc : ℝ, ∀ᶠ X : ℕ in atTop, ∑ x ∈ (frameSet_finite d k X hfin).toFinset,
      ((specSet d k X R hfin x).card : ℝ) * (boxCount (mkFrame d k X x) : ℝ) ≤
        X * Real.exp (Cc * (1 + bOf X) ^ 3) := by
  obtain ⟨C₁, h₁⟩ := htab
  obtain ⟨C₂, h₂⟩ := hlift
  obtain ⟨C₃, h₃⟩ := hbox
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [h₁, h₂, h₃] with X hX₁ hX₂ hX₃
  set u := (1 + bOf X) ^ 3
  have hterm : ∀ x ∈ (frameSet_finite d k X hfin).toFinset,
      ((specSet d k X R hfin x).card : ℝ) * (boxCount (mkFrame d k X x) : ℝ) ≤
        Real.exp ((C₁ + C₂) * u) * (boxCount (mkFrame d k X x) : ℝ) := by
    intro x hx
    have hx' : x ∈ frameSet d k X := (Set.Finite.mem_toFinset _).mp hx
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (card_specSet_le d k X R hfin x).trans ?_
    rw [add_mul, Real.exp_add]
    exact mul_le_mul (hX₁ x hx') (hX₂ x hx') (by positivity) (Real.exp_pos _).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  calc Real.exp ((C₁ + C₂) * u) * ∑ x ∈ (frameSet_finite d k X hfin).toFinset,
        (boxCount (mkFrame d k X x) : ℝ)
      ≤ Real.exp ((C₁ + C₂) * u) * (X * Real.exp (C₃ * u)) :=
        mul_le_mul_of_nonneg_left hX₃ (Real.exp_pos _).le
    _ = X * Real.exp ((C₁ + C₂ + C₃) * u) := by
        rw [add_mul (C₁ + C₂), Real.exp_add]
        ring

end B0198.Moment.Means
