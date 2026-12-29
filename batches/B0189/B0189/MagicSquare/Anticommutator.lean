module

public import B0189.MagicSquare.TraceDistance

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

variable {A : Type} [CStarAlgebra A] {τ : TracialState A} {r s : ℝ} {a b c d : A}

theorem close_cancel_left (h : Close τ (a * b) (-(a * c)) r)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (he : Close τ (a * a) 1 s) :
    Close τ b (-c) (s + r + s) := by
  have x := he.right hb
  have y := he.right hc
  have z := h.left ha
  rw [one_mul, mul_assoc] at x y
  rw [mul_neg] at z
  exact (x.symm.trans z).trans y.neg

theorem close_cancel_right (h : Close τ (b * a) (-(c * a)) r)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (he : Close τ (a * a) 1 s) :
    Close τ b (-c) (s + r + s) := by
  have x := he.left hb
  have y := he.left hc
  have z := h.right ha
  rw [mul_one, ← mul_assoc] at x y
  rw [neg_mul] at z
  exact (x.symm.trans z).trans y.neg

theorem anticommutator (h : Close τ (a * b * (c * d)) (-(a * c * (b * d))) r)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (ea : Close τ (a * a) 1 s) (ed : Close τ (d * d) 1 s) :
    Close τ (b * c) (-(c * b)) (r + 4 * s) := by
  rw [← mul_assoc, ← mul_assoc (a * c)] at h
  have k := close_cancel_right h hd (contraction_mul (contraction_mul ha hb) hc)
    (contraction_mul (contraction_mul ha hc) hb) ed
  rw [mul_assoc, mul_assoc a c] at k
  exact (close_cancel_left k ha (contraction_mul hb hc) (contraction_mul hc hb) ea).mono
    (by linarith)

theorem trace_of_anticommutator (h : Close τ (a * b) (-(b * a)) r)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (he : Close τ (b * b) 1 s) :
    2 * (τ.toLinearMap a).re ≤ r + s * 2 := by
  have h₁ := (h.right hb).trace
  have h₂ := (he.left ha).trace
  rw [neg_mul, map_neg, Complex.neg_re, mul_assoc a, mul_assoc b,
    τ.map_mul_comm b (a * b), mul_assoc a] at h₁
  rw [mul_one] at h₂
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

theorem trace_product (h : Close τ (b * c) (-(c * b)) r)
    (g : Close τ (a * c) (c * a) s)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    {t : ℝ} (he : Close τ (c * c) 1 t) :
    2 * (τ.toLinearMap (a * b)).re ≤ r + s + t * 2 := by
  have z := h.left ha
  rw [mul_neg, ← mul_assoc, ← mul_assoc a c] at z
  have x := z.trans (g.right hb).neg
  rw [mul_assoc c] at x
  exact trace_of_anticommutator x (contraction_mul ha hb) hc he

end B0189.MagicSquare

end
