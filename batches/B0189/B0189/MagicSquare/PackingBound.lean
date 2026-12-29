module

public import B0189.MagicSquare.PackingSquare

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

variable {A : Type} [CStarAlgebra A] {τ : TracialState A} {e u : ℝ} (p : Packing τ e u)

theorem negative_count (j : Fin 3) : (copies (rowNumber 0) (rowBit j)).card = 118 := by
  rw [copies_card, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  fin_cases j <;> decide

theorem Packing.first_trace (j : Fin 3) :
    (τ.toLinearMap (p.signOp (rowNumber 0) (rowBit j))).re = 1 - 236 * (factor e * u) := by
  rw [signOp, two_mul, map_sub, τ.map_one, map_add, Complex.sub_re, Complex.add_re,
    Complex.one_re, p.trace_effect, negative_count]
  push_cast
  ring

include p in
theorem Packing.bound : 14172 * u ≤ (59 + 222 * (57600 * e)) * (1 + 57600 * e) := by
  have he := p.approximateSquare.trace_bound
  simp only [p.first_trace, deficit] at he
  have hm : 14172 * (factor e * u) ≤ 59 + 222 * (57600 * e) := by linarith
  have h := p.nonnegative
  rw [factor, ← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hm
  exact hm

include p in
theorem Packing.bound_of_small (he : e ≤ 1 / 18000000000000) :
    14172 * u ≤ 59 + 1 / 1000000 := by
  apply p.bound.trans
  have h := p.nonnegative
  calc
    _ ≤ (59 + 222 * (57600 * (1 / 18000000000000 : ℝ))) *
        (1 + 57600 * (1 / 18000000000000 : ℝ)) := by gcongr
    _ ≤ _ := by norm_num

def packingOf {d : ℝ} (P : Fin graph.n → A)
    (hp : ∀ i, IsStarProjection (P i) ∧ τ.toLinearMap (P i) = (d : ℂ))
    (he : 0 ≤ e) (h : ∀ i j, ¬ graph.rel i j → ‖P i * P j‖ ≤ e) : Packing τ e d where
  P x := P (Fintype.equivFin SquareCopy x)
  projection _ := (hp _).1
  trace _ := (hp _).2
  nonnegative := he
  overlap x y hxy := h _ _ (by
    let f := Fintype.equivFin SquareCopy
    change ¬ compatible (f.symm (f x)) (f.symm (f y))
    rwa [f.symm_apply_apply, f.symm_apply_apply])

theorem graph_tracial : 14172 / 59 ≤ complementTracialRank graph := by
  rw [complementTracialRank_eq]
  apply le_csInf (tracialValues_nonempty graph)
  rintro c ⟨hc, B, inst, σ, P, hp, ho⟩
  have q : Packing σ 0 c⁻¹ :=
    packingOf P hp le_rfl (fun i j h => by rw [ho i j h, norm_zero])
  have he := q.bound
  norm_num at he
  rw [← div_eq_mul_inv, div_le_iff₀ hc] at he
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 59)]
  linarith

end B0189.MagicSquare

end
