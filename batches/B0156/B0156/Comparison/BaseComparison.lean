module

public import B0156.Comparison.PartialTrace
public import B0156.Comparison.SubsetAverage

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

section Energy

variable {α β : Type*} [Fintype α] [Fintype β]

lemma sum_mul_sum_sq_le {E : Type*} [Fintype E] {c c' : Fin n → Fin n → ℝ}
    (h : ∀ f, energy c f ≤ energy c' f) (g : E → Fin n → ℝ) :
    ∑ x, ∑ y, c x y * ∑ e, (g e x - g e y) ^ 2 ≤ ∑ x, ∑ y, c' x y * ∑ e, (g e x - g e y) ^ 2 := by
  have key : ∀ c : Fin n → Fin n → ℝ,
      ∑ x, ∑ y, c x y * ∑ e, (g e x - g e y) ^ 2 = ∑ e, energy c (g e) := by
    intro c
    simp only [energy, mul_sum]
    calc ∑ x, ∑ y, ∑ e, c x y * (g e x - g e y) ^ 2 =
          ∑ x, ∑ e, ∑ y, c x y * (g e x - g e y) ^ 2 := sum_congr rfl fun x _ => sum_comm
      _ = _ := sum_comm
  rw [key, key]
  exact sum_le_sum fun e _ => h (g e)

def matrixPart (e : (α × β) × Bool) (M : Matrix α β ℂ) : ℝ :=
  cond e.2 (M e.1.1 e.1.2).re (M e.1.1 e.1.2).im

lemma frobeniusSq_sub_eq_sum (A B : Matrix α β ℂ) :
    frobeniusSq (A - B) = ∑ e, (matrixPart e A - matrixPart e B) ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  unfold frobeniusSq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [matrixPart, Bool.cond_true, Bool.cond_false, Matrix.sub_apply, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

lemma sum_mul_frobeniusSq_le {c c' : Fin n → Fin n → ℝ} (h : ∀ f, energy c f ≤ energy c' f)
    (F : Fin n → Matrix α β ℂ) :
    ∑ x, ∑ y, c x y * frobeniusSq (F x - F y) ≤ ∑ x, ∑ y, c' x y * frobeniusSq (F x - F y) := by
  simp only [frobeniusSq_sub_eq_sum]
  exact sum_mul_sum_sq_le h fun e x => matrixPart e (F x)

end Energy

section Reduction

lemma kronReduction_eq_zero_of_row_col {w : Fin n → Fin n → ℝ} {x : Fin n}
    (hrow : ∀ y, w x y = 0) (hcol : ∀ y, w y x = 0) (L : List (Fin n)) :
    (∀ y, kronReduction w L x y = 0) ∧ ∀ y, kronReduction w L y x = 0 := by
  induction L generalizing w with
  | nil => exact ⟨hrow, hcol⟩
  | cons k L ih =>
    rw [kronReduction_cons]
    refine ih (fun y => ?_) (fun y => ?_)
    · unfold kronStep
      split_ifs
      · rfl
      · rw [hrow, hrow, zero_mul, zero_div, add_zero]
    · unfold kronStep
      split_ifs
      · rfl
      · rw [hcol, hcol, mul_zero, zero_div, add_zero]

lemma kronReduction_eq_zero {w : Fin n → Fin n → ℝ} (L : List (Fin n)) {x y : Fin n}
    (h : x ∈ L ∨ y ∈ L) : kronReduction w L x y = 0 := by
  induction L generalizing w with
  | nil => simp at h
  | cons k L ih =>
    rw [kronReduction_cons]
    by_cases hL : x ∈ L ∨ y ∈ L
    · exact ih hL
    have hk : x = k ∨ y = k := by
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl h
        · exact absurd (Or.inl h) hL
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr h
        · exact absurd (Or.inr h) hL
    have hz := kronReduction_eq_zero_of_row_col (w := kronStep w k) (x := k)
      (fun y => by unfold kronStep; rw [ite_eq_left (Or.inl rfl)])
      (fun y => by unfold kronStep; rw [ite_eq_left (Or.inr (Or.inl rfl))]) L
    rcases hk with rfl | rfl
    · exact hz.1 y
    · exact hz.2 x

lemma kronReductionTo_eq_zero {w : Fin n → Fin n → ℝ} {B : Finset (Fin n)} {x y : Fin n}
    (h : x ∉ B ∨ y ∉ B) : kronReductionTo w B x y = 0 := by
  unfold kronReductionTo
  refine kronReduction_eq_zero _ ?_
  simpa only [mem_toList, mem_compl] using h

end Reduction

lemma expectation_transpositionForm (w : Fin n → Fin n → ℝ) (ψ : Config n → ℂ) :
    expectation (transpositionForm w) ψ = ∑ x, ∑ y, w x y * transpositionEnergy ψ x y := by
  unfold transpositionForm
  rw [expectation_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [expectation_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [expectation_smul]
  rfl

theorem expectation_transpositionForm_le {v w : Fin n → Fin n → ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (hE : ∀ f, energy v f ≤ energy w f) (ψ : Config n → ℂ) :
    expectation (transpositionForm v) ψ ≤ 146 * expectation (transpositionForm w) ψ := by
  rw [expectation_transpositionForm, expectation_transpositionForm]
  refine sum_mul_le_of_distance_bounds (d := transpositionEnergy ψ)
    (r := transpositionDistance ψ)
    (Φ := fun S x y => frobeniusSq (reducedDensitySqrt ψ S x - reducedDensitySqrt ψ S y))
    (W := fun S => kronReductionTo w Sᶜ) hv hw (transpositionEnergy_nonneg ψ)
    (transpositionDistance_nonneg ψ) (transpositionDistance_sq ψ)
    (transpositionDistance_le ψ) (fun S x y => frobeniusSq_nonneg _)
    (fun S x y z hx hy hz => sq_sub_transpositionDistance_le ψ hx hy hz)
    (fun S x y hx hy => frobeniusSq_reducedDensitySqrt_sub_le hx hy)
    (fun S x y => (isWeight_kronReduction hw _).2.1 x y) (fun S x y hxy => ?_)
    (fun S => sum_mul_frobeniusSq_le
      (fun f => energy_restrictWeight_le_kronReductionTo hv hw hE Sᶜ f) _)
    (fun S => ?_) (degree_le_of_energy_le hv hw hE)
  · refine kronReductionTo_eq_zero ?_
    simpa only [mem_compl, not_not] using hxy
  · have h' := expectation_mono (transpositionForm_kronReductionTo_le hw Sᶜ) ψ
    rwa [expectation_transpositionForm, expectation_transpositionForm] at h'

end B0156
