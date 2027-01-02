module

public import B0189.MagicSquare.ApproximateSquare

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

variable {A : Type} [CStarAlgebra A] {x : A}

def Positive (x : A) := x ∈ hermitianSquares A

theorem Positive.add {y : A} (h : Positive x) (g : Positive y) : Positive (x + y) :=
  (hermitianSquares A).add_mem h g

theorem Positive.sum {ι : Type} (s : Finset ι) (f : ι → A) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∑ i ∈ s, f i) := (hermitianSquares A).sum_mem h

theorem Positive.selfAdjoint (h : Positive x) : star x = x := by
  unfold Positive at h
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [star_mul, star_star]
  | zero => simp
  | add x y _ _ ih ik => rw [star_add, ih, ik]

theorem Positive.scale (h : Positive x) {c : ℝ} (hc : 0 ≤ c) : Positive ((c : ℂ) • x) := by
  have he := conj_mem_hermitianSquares h ((Real.sqrt c : ℂ) • (1 : A))
  rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc] at he
  exact he

theorem Positive.complement (h : Positive x) (hx : ‖x‖ ≤ 1) : Positive (1 - x) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hn : 0 ≤ x := StarOrderedRing.nonneg_iff.mpr h
  exact StarOrderedRing.nonneg_iff.mp
    (sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg x hn).mp hx))

theorem Positive.norm_le (h : Positive x) (hx : Positive (1 - x)) : ‖x‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hn : 0 ≤ x := StarOrderedRing.nonneg_iff.mpr h
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg x hn).mpr
    (sub_nonneg.mp (StarOrderedRing.nonneg_iff.mpr hx))

theorem Positive.reflection (h : Positive x) (hx : Positive (1 - x)) :
    ‖1 - 2 * x‖ ≤ 1 := by
  have e : Positive (x - x * x) := by
    have ha := conj_mem_hermitianSquares hx x
    have hb := conj_mem_hermitianSquares h (1 - x)
    rw [h.selfAdjoint] at ha
    rw [hx.selfAdjoint] at hb
    unfold Positive
    convert (hermitianSquares A).add_mem ha hb using 1
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
    abel
  have f : Positive (1 - star (1 - 2 * x) * (1 - 2 * x)) := by
    convert (e.add e).add (e.add e) using 1
    simp only [two_mul, star_sub, star_one, star_add, h.selfAdjoint, mul_sub, sub_mul, mul_one,
      one_mul, mul_add, add_mul]
    abel
  have g : Positive (star (1 - 2 * x) * (1 - 2 * x)) := star_mul_self_mem_hermitianSquares _
  have ht := g.norm_le f
  rw [CStarRing.norm_star_mul_self] at ht
  nlinarith

theorem Positive.close (h : Positive x) (τ : TracialState A) :
    Close τ x 0 (τ.toLinearMap x).re := by
  intro W hw
  rw [sub_zero]
  exact trace_bound_positive τ W x hw h

theorem positive_projection (h : IsStarProjection x) : Positive x := by
  have he := star_mul_self_mem_hermitianSquares x
  rwa [h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq] at he

end B0189.MagicSquare

end
