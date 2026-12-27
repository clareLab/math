module

public import B0171.Magnus.UnitGroup
public import B0171.Magnus.Factorisation
public import B0096.ArtinGroup.TruncatedAlgebra

@[expose] public section

namespace B0171

open B0096

noncomputable section

namespace LargeMonoidAlgebra

variable {R M : Type*} [Ring R] [Monoid M] [HasFiniteFactorisations M]

open Classical in
def single (a : M) (r : R) : LargeMonoidAlgebra R M :=
  ofCoeff fun m => if m = a then r else 0

omit [Monoid M] [HasFiniteFactorisations M] in
open Classical in
theorem coeff_single (a : M) (r : R) (m : M) :
    (single a r).coeff m = if m = a then r else 0 := rfl

theorem single_mul_single (a b : M) (r s : R) :
    single a r * single b s = single (a * b) (r * s) := by
  classical
  ext m
  rw [coeff_mul, coeff_single]
  by_cases hm : a * b = m
  · rw [Finset.sum_eq_single (a, b)]
    · simp [coeff_single, hm]
    · rintro ⟨c, d⟩ - hne
      by_cases hc : c = a
      · have hd : d ≠ b := fun hd => hne (by rw [hc, hd])
        simp [coeff_single, hd]
      · simp [coeff_single, hc]
    · intro h
      exact absurd (mem_factorisations.mpr hm) h
  · simp only [show m ≠ a * b from Ne.symm hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 * p.2 = m := mem_factorisations.mp hp
    by_cases h1 : p.1 = a
    · by_cases h2 : p.2 = b
      · exact absurd (by rw [← h1, ← h2, hp']) hm
      · simp [coeff_single, h2]
    · simp [coeff_single, h1]

end LargeMonoidAlgebra

open LargeMonoidAlgebra

variable {W : Type*} [DecidableEq W] [Fintype W] (Gr : SimpleGraph W)

abbrev MagnusAlgebra : Type _ := LargeMonoidAlgebra ℤ (ProjectionMonoid Gr)

theorem totalDegree_mul' (a b : ProjectionMonoid Gr) :
    totalDegree Gr (a * b) = totalDegree Gr a + totalDegree Gr b :=
  totalDegree_mul Gr a b

theorem hasOrderAtLeast_single_projectionLetter (w : W) :
    HasOrderAtLeast (totalDegree Gr)
      (single (projectionLetter Gr w) 1 : MagnusAlgebra Gr) 1 := by
  classical
  intro m hm
  rw [coeff_single]
  split_ifs with h
  · subst h
    have := one_le_totalDegree_projectionLetter Gr w
    omega
  · rfl

def magnusUnit (w : W) : (MagnusAlgebra Gr)ˣ :=
  unitOfHasOrderAtLeast (totalDegree_mul' Gr) _ (hasOrderAtLeast_single_projectionLetter Gr w)

theorem val_magnusUnit (w : W) :
    (magnusUnit Gr w : MagnusAlgebra Gr) = 1 + single (projectionLetter Gr w) 1 := rfl

theorem magnusUnit_commute {u v : W} (h : Gr.Adj u v) :
    Commute (magnusUnit Gr u) (magnusUnit Gr v) := by
  have hab : Commute (single (projectionLetter Gr u) (1 : ℤ) : MagnusAlgebra Gr)
      (single (projectionLetter Gr v) 1) := by
    show _ * _ = _ * _
    rw [single_mul_single, single_mul_single, (projectionLetter_commute Gr h).eq]
  have hc : Commute (magnusUnit Gr u : MagnusAlgebra Gr) (magnusUnit Gr v) := by
    rw [val_magnusUnit, val_magnusUnit]
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right hab)
  show magnusUnit Gr u * magnusUnit Gr v = magnusUnit Gr v * magnusUnit Gr u
  exact Units.ext (by simp only [Units.val_mul]; exact hc.eq)

def magnusMap : RightAngledArtinGroup Gr →* (MagnusAlgebra Gr)ˣ :=
  RightAngledArtinGroup.lift (magnusUnit Gr) fun _ _ h => magnusUnit_commute Gr h

theorem magnusMap_of (w : W) : magnusMap Gr (PresentedGroup.of w) = magnusUnit Gr w :=
  RightAngledArtinGroup.lift_of _ _ w

end

end B0171
