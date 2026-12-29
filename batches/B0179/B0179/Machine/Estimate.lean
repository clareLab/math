module

public import B0179.Machine.Basic
public import B0179.Transport.Ratio

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

theorem growth_bound {T : ℕ} (x y w E : ℕ → ℝ) (l : ℕ → Label)
    (he : ∀ i, 0 ≤ E i) (hg : ∀ i, E (i + 1) ≤ 4 * E i)
    (hw : w 0 = 0) (hy : 0 ≤ y 0)
    (hstep : ∀ j < T, w (j + 1) =
      (l j).factor 32 * w j + (l j).increment * 32 ^ (j + 1))
    (hx : ∀ j < T, 32 * x j ≤ x (j + 1) + E j)
    (hz : ∀ j < T, (l j).factor 32 * y j + (l j).increment * 32 * x j ≤
      y (j + 1) + E j) :
    w T * (x 0 - E 0) + E T ≤ y T + 32 ^ T * E 0 := by
  suffices ∀ j ≤ T, 32 ^ j * (x 0 - E 0) + E j ≤ x j ∧
      w j * (x 0 - E 0) + E j ≤ y j + 32 ^ j * E 0 from (this T le_rfl).2
  intro j hj
  induction j with
  | zero => simp only [hw, pow_zero]; constructor <;> linarith
  | succ j ih =>
    have hj' : j < T := hj
    obtain ⟨h₁, h₂⟩ := ih hj'.le
    have h₃ : E j ≤ 32 ^ j * E 0 := by
      clear h₁ h₂ hj hj' ih
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        linarith [he j, hg j]
    constructor
    · rw [pow_succ]
      linarith [he j, hg j, hx j hj']
    · have h₄ := hz j hj'
      rw [hstep j hj', pow_succ]
      have h₅ := hg j
      have h₆ := he j
      cases hl : l j <;> rw [hl] at h₄ <;>
        simp only [Label.factor, Label.increment] at h₄ ⊢ <;> linarith

theorem contraction_bound {T : ℕ} (y E : ℕ → ℝ) (he : ∀ i, 0 ≤ E i)
    (hg : ∀ i, E (i + 1) ≤ 4 * E i)
    (hy : ∀ j < T, y (j + 1) / 32 ≤ y j + E (j + 1)) :
    y T + 8 * E T ≤ 32 ^ T * (y 0 + 8 * E 0) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h := ih (fun j hj => hy j (by omega))
    rw [pow_succ]
    linarith [hy T (by omega), hg T, he T]

theorem output_bound {T : ℕ} (x y w E z : ℕ → ℝ) (l : ℕ → Label)
    (he : ∀ i, 0 ≤ E i) (hg : ∀ i, E (i + 1) ≤ 4 * E i)
    (hw : w 0 = 0) (hy : 0 ≤ y 0)
    (hstep : ∀ j < T, w (j + 1) =
      (l j).factor 32 * w j + (l j).increment * 32 ^ (j + 1))
    (hx : ∀ j < T, 32 * x j ≤ x (j + 1) + E j)
    (hz : ∀ j < T, (l j).factor 32 * y j + (l j).increment * 32 * x j ≤
      y (j + 1) + E j) (hend : z T = y T)
    (hc : ∀ j < T, z (j + 1) / 32 ≤ z j + E (j + 1))
    {β Y : ℝ} (hb : β ≤ 1) (hout : w T = 32 ^ T * β) (hY : 32 * z 0 ≤ Y + E 0) :
    β * x 0 ≤ Y / 32 + 11 * E 0 := by
  have h₁ := growth_bound x y w E l he hg hw hy hstep hx hz
  have h₂ := contraction_bound z E he hg hc
  rw [hend] at h₂
  rw [hout] at h₁
  have h₃ : β * (x 0 - E 0) ≤ z 0 + 9 * E 0 := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 32 ^ T by positivity)).mp
    linarith [he T]
  linarith [mul_le_mul_of_nonneg_right hb (he 0), he 0]

end B0179.Machine
