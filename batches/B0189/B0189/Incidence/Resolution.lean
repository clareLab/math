module

public import B0189.MagicSquare.Dimension
public import B0189.Incidence.Pairing

@[expose] public section

noncomputable section

namespace B0189.Incidence

open Matrix Length

variable {R : Type} [Ring R] (d : IdempotentDimension R) {K E : R}

theorem resolution {ι : Type} [Fintype ι] [DecidableEq ι] (w q : ι → R)
    (hw : ∀ i, w i * K = w i) (hq : ∀ i j, q i * w j = if i = j then K else 0)
    (he : E * E = E) (hl : ∀ i, E * w i = 0) (hr : ∀ i, q i * E = 0)
    (hd : d.dim 1 = Fintype.card ι * d.dim K + d.dim E) :
    (∑ i, w i * q i) + E = 1 := by
  have hc (i) : w i * q i * w i = w i := by rw [mul_assoc, hq, ite_eq_left rfl, hw]
  have hp (i) : w i * q i * (w i * q i) = w i * q i := by rw [← mul_assoc, hc]
  have hz (i j) (h : i ≠ j) : w i * q i * (w j * q j) = 0 := by
    rw [← mul_assoc, mul_assoc (w i), hq, ite_eq_right h, mul_zero, zero_mul]
  have hx : (∑ i, w i * q i) * E = 0 := by simp [Finset.sum_mul, mul_assoc, hr]
  have hy : E * (∑ i, w i * q i) = 0 := by simp [Finset.mul_sum, ← mul_assoc, hl]
  obtain ⟨hs, ht⟩ := d.sum Finset.univ (fun i => w i * q i) hp hz
  have hdim (i) : d.dim (w i * q i) = d.dim K := by
    rw [d.cyclic (hc i), hq, ite_eq_left rfl]
  apply d.eq_one
  · rw [add_mul, mul_add, mul_add, hs, hx, hy, he, add_zero, zero_add]
  · rw [d.add hs he hx hy, ht, hd]
    simp [hdim]

variable [Algebra ℂ R]

theorem gram_resolution (w r : Fin 4 → R)
    (hw : ∀ i, w i * K = w i)
    (h : ∀ i j, r i * w j = constantOffDiagonal (20 : ℂ) (-12) i j • K)
    (he : E * E = E) (hl : ∀ i, E * w i = 0) (hr : ∀ i, r i * E = 0)
    (hd : d.dim 1 = 4 * d.dim K + d.dim E) :
    (∑ i, w i * ∑ j, inverseGram i j • r j) + E = 1 := by
  refine resolution d w _ hw ?_ he hl ?_ (by simpa using hd)
  · intro i j
    simp only [Finset.sum_mul, smul_mul_assoc, h, smul_smul, ← Finset.sum_smul,
      ← Matrix.mul_apply, inverseGram_mul, Matrix.one_apply]
    split <;> simp
  · intro i
    simp [Finset.sum_mul, hr]

end B0189.Incidence

end
