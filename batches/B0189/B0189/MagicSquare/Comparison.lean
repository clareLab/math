module

public import B0189.MagicSquare.Packing

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

variable {A : Type} [CStarAlgebra A] {τ : TracialState A} {r s : ℝ} {a b : A}

theorem Close.sum_zero (h : Close τ a 0 r) (g : Close τ b 0 s) :
    Close τ (a + b) 0 (r + s) := by
  intro W hw
  have x := h W hw
  have y := g W hw
  rw [sub_zero] at x y
  rw [sub_zero, mul_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add x y)

theorem Close.difference (h : Close τ a 0 r) (g : Close τ b 0 s) :
    Close τ (a - b) 0 (r + s) := by
  rw [sub_eq_add_neg]
  exact h.sum_zero (by simpa using g.neg)

theorem close_zero_of_norm (τ : TracialState A) (h : ‖a‖ ≤ r) : Close τ a 0 r :=
  close_of_norm τ (by simpa using h)

theorem double_close (h : Close τ (a - b) 0 r) : Close τ (1 - 2 * a) (1 - 2 * b) (2 * r) := by
  intro W hw
  have k := (h.sum_zero h).neg W hw
  rw [neg_zero, sub_zero, ← two_mul] at k
  rw [show 1 - 2 * a - (1 - 2 * b) = -(2 * (a - b)) by rw [mul_sub]; abel, two_mul r]
  exact k

variable {e u : ℝ} (p : Packing τ e u) (i j : Fin 6) (f g : Outcome → Bool)

namespace Packing

theorem complement (x : Fin 6) (b : Outcome → Bool) :
    1 - p.effect x b = p.effect x (fun y => !(b y)) + (1 - p.total x) := by
  rw [← p.partition x b]
  abel

theorem equal_sign
    (hl : ‖p.effect i f * p.effect j (fun y => !(g y))‖ ≤ 57600 * e)
    (hr : ‖p.effect i (fun x => !(f x)) * p.effect j g‖ ≤ 57600 * e) :
    Close τ (1 - 2 * p.effect i f) (1 - 2 * p.effect j g)
      (4 * deficit e u + 4 * (57600 * e)) := by
  have h₁ := (p.defect j).left (p.contraction i f)
  have h₂ := (p.defect i).right (p.contraction j g)
  rw [mul_zero] at h₁
  rw [zero_mul] at h₂
  have h := ((close_zero_of_norm τ hl).sum_zero h₁).difference
    ((close_zero_of_norm τ hr).sum_zero h₂)
  rw [← mul_add, ← p.complement, ← add_mul, ← p.complement, mul_sub, sub_mul, mul_one, one_mul,
    sub_sub_sub_cancel_right] at h
  exact (double_close h).mono (by linarith)

theorem opposite_sign
    (hl : ‖p.effect i f * p.effect j g‖ ≤ 57600 * e)
    (hr : ‖p.effect i (fun x => !(f x)) * p.effect j (fun y => !(g y))‖ ≤ 57600 * e) :
    Close τ (1 - 2 * p.effect i f) (-(1 - 2 * p.effect j g))
      (4 * deficit e u + 4 * (57600 * e)) := by
  have hc : ‖1 - p.effect j g‖ ≤ 1 :=
    ((p.positive _ _).complement (p.contraction _ _)).norm_le
      (by rw [sub_sub_cancel]; exact p.positive _ _)
  have h₁ := (p.defect j).left (p.contraction i (fun x => !(f x)))
  have h₂ := (p.defect i).right hc
  rw [mul_zero] at h₁
  rw [zero_mul] at h₂
  have h := ((close_zero_of_norm τ hr).sum_zero h₁).sum_zero h₂
  rw [← mul_add, ← p.complement, ← add_mul, ← p.complement] at h
  have k := (close_zero_of_norm τ hl).difference h
  have he (x y : A) : x * y - (1 - x) * (1 - y) = x - (1 - y) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [he] at k
  have g' := double_close k
  rw [show 1 - 2 * (1 - p.effect j g) = -(1 - 2 * p.effect j g) by
    rw [mul_sub, two_mul, two_mul]; abel] at g'
  exact g'.mono (by linarith)

end Packing

end B0189.MagicSquare

end
