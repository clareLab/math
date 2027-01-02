module

public import B0209.Statements.Main
public import B0209.TraceInequality

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare

instance (s t : SquareOutcome) : Decidable (squareConfusable s t) :=
  inferInstanceAs (Decidable (s = t ∨ (s.1 ≠ t.1 ∧
    ¬ (s.1.val < 3 ∧ 3 ≤ t.1.val ∧ squareSign s (t.1.val - 3) ≠ squareSign t s.1.val) ∧
    ¬ (t.1.val < 3 ∧ 3 ≤ s.1.val ∧ squareSign t (s.1.val - 3) ≠ squareSign s t.1.val))))

abbrev orthogonalPair (s t : SquareOutcome) : Prop :=
  sixteenOutcome s ∧ sixteenOutcome t ∧ ¬ (s.1.val = 0 ∧ t.1.val = 0) ∧ ¬ squareConfusable s t

abbrev projectionOutcome (s : SquareOutcome) : Prop := sixteenOutcome s ∧ s.1.val ≠ 0

variable {A : Type} [CStarAlgebra A]

def rowSum (p : SquareOutcome → A) (r : Fin 6) : A :=
  p (r, false, false) + p (r, false, true) + p (r, true, false) + p (r, true, true)

def firstSignedSum (p : SquareOutcome → A) (r : Fin 6) : A :=
  p (r, false, false) + p (r, false, true) - p (r, true, false) - p (r, true, true)

def secondSignedSum (p : SquareOutcome → A) (r : Fin 6) : A :=
  p (r, false, false) - p (r, false, true) + p (r, true, false) - p (r, true, true)

def thirdSignedSum (p : SquareOutcome → A) (r : Fin 6) : A :=
  p (r, false, false) - p (r, false, true) - p (r, true, false) + p (r, true, true)

def columnSum (p : SquareOutcome → A) (c : Fin 6) : A := p (c, false, false) + p (c, false, true)

def columnDifference (p : SquareOutcome → A) (c : Fin 6) : A :=
  p (c, false, false) - p (c, false, true)

theorem trace_filter_sum (f : SquareOutcome → ℂ) :
    ∑ s with sixteenOutcome s, f s = f (3, false, false) + f (3, false, true) +
      (f (4, false, false) + f (4, false, true)) + (f (5, false, false) + f (5, false, true)) +
      f (0, false, true) + f (0, true, false) +
      (f (1, false, false) + f (1, false, true) + f (1, true, false) + f (1, true, true)) +
      (f (2, false, false) + f (2, false, true) + f (2, true, false) + f (2, true, true)) := by
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fintype.sum_bool]
  simp (disch := decide) only [ite_eq_left, ite_eq_right]
  abel

theorem squareTraceInequality (A : Type) (_ : CStarAlgebra A) (τ : TracialState A)
    (p : SquareOutcome → A)
    (hpos : ∀ s, sixteenOutcome s → s.1.val = 0 → ∃ b : A, p s = star b * b ∧ ‖b‖ ≤ 1)
    (hproj : ∀ s, sixteenOutcome s → s.1.val ≠ 0 → IsStarProjection (p s))
    (horth : ∀ s t, sixteenOutcome s → sixteenOutcome t → ¬ (s.1.val = 0 ∧ t.1.val = 0) →
      ¬ squareConfusable s t → p s * p t = 0) :
    (∑ s with sixteenOutcome s, τ.toLinearMap (p s)).re ≤ 4 := by
  have hz : ∀ s t, orthogonalPair s t → p s * p t = 0 :=
    fun s t h => horth s t h.1 h.2.1 h.2.2.1 h.2.2.2
  have hi : ∀ s, projectionOutcome s → p s * p s = p s :=
    fun s h => (hproj s h.1 h.2).isIdempotentElem.eq
  have hP : ∀ s, projectionOutcome s → IsStarProjection (p s) := fun s h => hproj s h.1 h.2
  have hsa : ∀ s, projectionOutcome s → IsSelfAdjoint (p s) := fun s h => (hP s h).isSelfAdjoint
  have hR : ∀ s, sixteenOutcome s → s.1.val = 0 → Positive (p s) ∧ ‖p s‖ ≤ 1 := by
    intro s hs h0
    obtain ⟨b, hb, hbn⟩ := hpos s hs h0
    rw [hb]
    refine ⟨star_mul_self_mem_hermitianSquares b, ?_⟩
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg b]
  have hS₁ : IsStarProjection (rowSum p 1) := by
    unfold rowSum
    refine (((hP _ (by decide)).add (hP _ (by decide)) ?_).add (hP _ (by decide)) ?_).add
      (hP _ (by decide)) ?_ <;> simp (disch := decide) only [add_mul, hz, add_zero]
  have hS₂ : IsStarProjection (rowSum p 2) := by
    unfold rowSum
    refine (((hP _ (by decide)).add (hP _ (by decide)) ?_).add (hP _ (by decide)) ?_).add
      (hP _ (by decide)) ?_ <;> simp (disch := decide) only [add_mul, hz, add_zero]
  have hcol : ∀ c : Fin 6, 3 ≤ c.val → IsStarProjection (columnSum p c) := by
    intro c hc
    have h1 : ∀ b, projectionOutcome (c, false, b) := fun b =>
      ⟨Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩)), by show c.val ≠ 0; omega⟩
    refine (hP _ (h1 false)).add (hP _ (h1 true)) (hz _ _ ⟨(h1 false).1, (h1 true).1,
      fun h => (h1 false).2 h.1, ?_⟩)
    rintro (h | ⟨h, -⟩)
    · simp at h
    · exact h rfl
  have hcsa : ∀ c : Fin 6, 3 ≤ c.val → IsSelfAdjoint (columnDifference p c) := by
    intro c hc
    have h1 : ∀ b, projectionOutcome (c, false, b) := fun b =>
      ⟨Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩)), by show c.val ≠ 0; omega⟩
    exact (hsa _ (h1 false)).sub (hsa _ (h1 true))
  have hR₀ := hR (0, false, true) (by decide) rfl
  have hR₁ := hR (0, true, false) (by decide) rfl
  have core := trace_inequality_core τ (S₁ := rowSum p 1) (S₂ := rowSum p 2)
    (C₀ := columnSum p 3) (C₁ := columnSum p 4) (C₂ := columnSum p 5)
    (V₀ := columnDifference p 3) (V₁ := columnDifference p 4) (V₂ := columnDifference p 5)
    (Y₀ := firstSignedSum p 1) (Y₁ := secondSignedSum p 1)
    (Z₀ := firstSignedSum p 2) (Z₁ := secondSignedSum p 2)
    (R₀ := p (0, false, true)) (R₁ := p (0, true, false))
    hS₁ hS₂ (hcol 3 le_rfl) (hcol 4 (by decide))
    (hcol 5 (by decide)) (hcsa 3 le_rfl) (hcsa 4 (by decide)) (hcsa 5 (by decide))
    (by
      unfold columnDifference columnSum
      simp (disch := decide) only [sub_mul, mul_sub, hz, hi]
      abel)
    (by
      unfold columnDifference columnSum
      simp (disch := decide) only [sub_mul, mul_sub, hz, hi]
      abel)
    (by
      unfold columnDifference columnSum
      simp (disch := decide) only [sub_mul, mul_sub, hz, hi]
      abel)
    (by
      unfold columnDifference columnSum
      simp (disch := decide) only [add_mul, mul_sub, hz, hi]
      abel)
    (by
      unfold columnDifference columnSum
      simp (disch := decide) only [sub_mul, mul_add, hz, hi]
      abel)
    (by
      unfold firstSignedSum
      exact (((hsa _ (by decide)).add (hsa _ (by decide))).sub (hsa _ (by decide))).sub
        (hsa _ (by decide)))
    (by
      unfold secondSignedSum
      exact (((hsa _ (by decide)).sub (hsa _ (by decide))).add (hsa _ (by decide))).sub
        (hsa _ (by decide)))
    (by
      unfold firstSignedSum rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz, hi]
      abel)
    (by
      unfold secondSignedSum rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz, hi]
      abel)
    (by
      unfold firstSignedSum rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, hz, hi]
      abel)
    (by
      unfold firstSignedSum
      exact (((hsa _ (by decide)).add (hsa _ (by decide))).sub (hsa _ (by decide))).sub
        (hsa _ (by decide)))
    (by
      unfold secondSignedSum
      exact (((hsa _ (by decide)).sub (hsa _ (by decide))).add (hsa _ (by decide))).sub
        (hsa _ (by decide)))
    (by
      unfold firstSignedSum rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz, hi]
      abel)
    (by
      unfold secondSignedSum rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz, hi]
      abel)
    (by
      unfold firstSignedSum rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, hz, hi]
      abel)
    (by
      unfold firstSignedSum columnSum columnDifference rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz]
      abel)
    (by
      unfold secondSignedSum columnSum columnDifference rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz]
      abel)
    (by
      have h : firstSignedSum p 1 * secondSignedSum p 1 = thirdSignedSum p 1 := by
        unfold firstSignedSum secondSignedSum thirdSignedSum
        simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz, hi]
        abel
      rw [h]
      unfold thirdSignedSum columnSum columnDifference rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz]
      abel)
    (by
      unfold firstSignedSum columnSum columnDifference rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz]
      abel)
    (by
      unfold secondSignedSum columnSum columnDifference rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz]
      abel)
    (by
      have h : firstSignedSum p 2 * secondSignedSum p 2 = thirdSignedSum p 2 := by
        unfold firstSignedSum secondSignedSum thirdSignedSum
        simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz, hi]
        abel
      rw [h]
      unfold thirdSignedSum columnSum columnDifference rowSum
      simp (disch := decide) only [add_mul, sub_mul, mul_add, mul_sub, hz]
      abel)
    hR₀.1 hR₁.1 hR₀.2 hR₁.2
    (by
      unfold columnSum
      simp (disch := decide) only [mul_add, hz, add_zero])
    (by
      unfold columnSum
      simp (disch := decide) only [add_mul, hz, add_zero])
    (by
      unfold columnSum
      simp (disch := decide) only [add_mul, hz, add_zero])
    (by
      unfold columnSum
      simp (disch := decide) only [mul_add, hz, add_zero])
    (by
      unfold columnSum
      simp (disch := decide) only [add_mul, hz, add_zero])
    (by
      unfold columnSum
      simp (disch := decide) only [mul_add, hz, add_zero])
  rw [trace_filter_sum]
  simp only [columnSum, rowSum, map_add, Complex.add_re] at core ⊢
  linarith

end B0209
