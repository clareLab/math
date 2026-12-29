module

public import B0184.Ratios.Hypercontractivity

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



theorem cubic_majorant {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    81 * (r + t) ^ 6 ≤ 512 * (r ^ 3 + 2 * t ^ 3) * (r + t / 2) ^ 3 := by
  rcases le_total r t with h | h
  · obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le h
    rw [← sub_nonneg]
    ring_nf
    positivity
  · obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le h
    rw [← sub_nonneg]
    ring_nf
    positivity

theorem scalar_majorant {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t ^ 3) ^ 3 * (512 / 81 * (1 + 2 * t ^ 3)) ≤ (2 * (1 - t ^ 4)) ^ 3 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    norm_num
  have hx : 0 ≤ 1 / t - 1 := sub_nonneg.mpr ((one_le_div h).mpr h1)
  generalize he : 1 / t - 1 = u at hx
  have e : t = 1 / (1 + u) := by
    rw [← he]
    field_simp
    ring
  rw [e]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

def curvature (r t : ℝ) := (r - t) ^ 2 * (r + t / 2)

def quotient (r t : ℝ) := (r + t) ^ 2 / (r + t / 2)

theorem scalar_bound {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    quotient r t ^ 3 ≤ 512 / 81 * (r ^ 3 + 2 * t ^ 3) := by
  unfold quotient
  rcases (show 0 ≤ r + t / 2 by positivity).eq_or_lt with h | h
  · rw [← h, div_zero, zero_pow (by decide : 3 ≠ 0)]
    positivity
  rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity)]
  linarith only [cubic_majorant hr ht]

theorem scalar_identity {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (r ^ 2 - t ^ 2) ^ 2 = curvature r t * quotient r t := by
  unfold curvature quotient
  rcases (show 0 ≤ r + t / 2 by positivity).eq_or_lt with h | h
  · rw [show r = 0 by linarith, show t = 0 by linarith]
    norm_num
  rw [mul_assoc, mul_div_cancel₀ _ h.ne']
  ring

end Ratios

end B0184
