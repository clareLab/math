module

public import B0189.MagicSquare.Comparison

@[expose] public section

noncomputable section

namespace B0189.MagicSquare.Packing

open Statements

variable {A : Type} [CStarAlgebra A] {τ : TracialState A} {e u : ℝ} (p : Packing τ e u)

def signOp (i : Fin 6) (f : Outcome → Bool) := 1 - 2 * p.effect i f

theorem signOp_norm (i : Fin 6) (f : Outcome → Bool) : ‖p.signOp i f‖ ≤ 1 :=
  (p.positive _ _).reflection ((p.positive _ _).complement (p.contraction _ _))

theorem signOp_product (i : Fin 6) (f g : Outcome → Bool) :
    Close τ (p.signOp i f * p.signOp i g)
      (p.signOp i (fun x => Bool.xor (f x) (g x))) (8 * (57600 * e)) := by
  apply close_of_norm
  have he (x y z : A) : (1 - 2 * x) * (1 - 2 * y) - (1 - 2 * (x + y - 2 * z)) =
      (x * y - z) + (x * y - z) + ((x * y - z) + (x * y - z)) := by
    simp only [two_mul, mul_sub, sub_mul, add_mul, mul_add, mul_one, one_mul]
    abel
  rw [signOp, signOp, signOp, p.xor, he]
  have h := p.product_error i f g
  have k := (norm_add_le _ _).trans (add_le_add h h)
  exact (norm_add_le _ _).trans ((add_le_add k k).trans (by linarith))

theorem signOp_square (i : Fin 6) (f : Outcome → Bool) :
    Close τ (p.signOp i f * p.signOp i f) 1 (8 * (57600 * e)) := by
  have h := p.signOp_product i f f
  have he : p.signOp i (fun _ => false) = 1 := by
    simp [signOp, effect, scaled, sum, copies]
  simpa only [Bool.xor_self, he] using h

theorem signOp_cell (i j : Fin 3) :
    Close τ (p.signOp (rowNumber i) (rowBit j))
      (signed i j (p.signOp (colNumber j) (rowBit i)))
      (4 * deficit e u + 4 * (57600 * e)) := by
  have ha (f g : Outcome → Bool) (h : ∀ x y, f x → g y → rowBit j x ≠ columnBit i j y) :
      ‖p.effect (rowNumber i) f * p.effect (colNumber j) g‖ ≤ 57600 * e := by
    apply p.incompatible
    intro x hx y hy
    obtain ⟨hl, hm⟩ := (mem_copies _ _ _).mp hx
    obtain ⟨hr, hn⟩ := (mem_copies _ _ _).mp hy
    exact cross_conflict hl hr (h _ _ hm hn)
  unfold signed signOp
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    apply p.opposite_sign <;> apply ha <;> decide +kernel
  · rename_i h
    have hc : columnBit i j = rowBit i := ite_eq_right h
    apply p.equal_sign
    · apply ha
      intro x y hx hy
      simpa [hc, hx] using hy
    · apply ha
      intro x y hx hy
      simpa [hc, hy] using hx

theorem approximateSquare :
    ApproximateSquare τ (fun i j => p.signOp (rowNumber i) (rowBit j))
      (fun i j => p.signOp (colNumber j) (rowBit i))
      (4 * deficit e u + 4 * (57600 * e)) (8 * (57600 * e)) := by
  refine ⟨fun _ _ => p.signOp_norm _ _, fun _ _ => p.signOp_norm _ _,
    fun _ _ => p.signOp_square _ _, fun _ => p.signOp_product _ Prod.fst Prod.snd,
    fun _ => p.signOp_product _ Prod.fst Prod.snd, ?_, p.signOp_cell⟩
  intro j
  have h := p.signOp_product (colNumber j) Prod.snd Prod.fst
  have he : (fun x : Outcome => Bool.xor x.2 x.1) = parity := by
    funext x
    exact Bool.xor_comm _ _
  rw [he] at h
  exact h

end B0189.MagicSquare.Packing

end
