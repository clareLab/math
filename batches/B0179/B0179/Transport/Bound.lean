module

public import B0179.Transport.Period

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix

universe u

namespace PPFormula

open B0177.PPFormula

variable {R : Type u} [Ring R] {n : ℕ} (r : SylvesterRank R) (U Y : RM R n n)

theorem dim_periodic_initial (P : RM R n n) (J L : Fin 4 → RM R n n) (h : ℕ)
    {δ : ℝ} (hl : r.rank (1 - ∑ i, L i * J i) ≤ δ)
    (ht : ∀ i, r.rank ((1 - P) * J i) ≤ 2 * δ)
    (hu : ∀ i, r.rank (U * J i - J i * U) ≤ δ)
    (hy : ∀ i, r.rank ((Y - 1) * J i) ≤ 3 * δ) :
    (ker (U ^ h - 1)).dim r ≤ 4 * (periodic U Y P h 0).dim r + (4 * h + 21) * δ := by
  let V := ker (U ^ h - 1)
  have hb (i : Fin 4) :
      imageDim r V (J i) ≤ (periodic U Y P h 0).dim r + (h + 5) * δ := by
    have h₁ := imageDim_period_le r U V (J i) h (implies_refl _)
    have h₂ := imageDim_le_rank r V ((Y - 1) * J i)
    have h₃ := imageDim_le_rank r V ((1 - P) * J i)
    have h₄ := imageDim_le_of_constraints r V (J i) (U ^ h - 1) (1 - P) (Y - 1)
    rw [periodic, pow_zero]
    linarith [ht i, hy i, mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg h)]
  have he := dim_le_of_inverse r V J L
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change V.dim r ≤ _
  push_cast at hs
  linarith

theorem recurrence_bound (f : ℕ → ℝ) (h : ℕ) {D δ : ℝ} (hh : f h ≤ δ)
    (hs : ∀ i, i < h → f i ≤ 2 * f (i + 1) + D) :
    f 0 + D ≤ 2 ^ h * (δ + D) := by
  suffices ∀ k j : ℕ, j + k = h → f j + D ≤ 2 ^ k * (δ + D) from this h 0 (zero_add _)
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    rw [hj, pow_zero, one_mul]
    exact add_le_add hh le_rfl
  | succ k ih =>
    intro j hj
    rw [pow_succ]
    linarith [ih (j + 1) (by omega), hs j (by omega)]

theorem dim_ker_pow_sub_one (P T Q L : RM R n n) (J₀ L₀ : Fin 4 → RM R n n)
    (J L' : Fin 2 → RM R n n) {δ : ℝ} (hd : 0 ≤ δ)
    (hl₀ : r.rank (1 - ∑ i, L₀ i * J₀ i) ≤ δ)
    (ht₀ : ∀ i, r.rank ((1 - P) * J₀ i) ≤ 2 * δ)
    (hu₀ : ∀ i, r.rank (U * J₀ i - J₀ i * U) ≤ δ)
    (hy₀ : ∀ i, r.rank ((Y - 1) * J₀ i) ≤ 3 * δ)
    (hp : r.rank (P - Q * P) ≤ δ) (hp' : r.rank (T - Q * T) ≤ δ)
    (hl : r.rank (Q - ∑ i, L' i * J i) ≤ δ)
    (ht : ∀ i, r.rank ((1 - T) * J i) ≤ 2 * δ)
    (hu : ∀ i, r.rank (U * J i - J i * U) ≤ δ)
    (hy : ∀ i, r.rank (Y * J i - J i * U * Y) ≤ δ)
    (hne : r.rank (T - L * (Y - 1) * T) ≤ δ)
    (h : ℕ) (hh : 0 < h) :
    (ker (U ^ h - 1)).dim r ≤ 4 * 2 ^ h * (4 * h + 9) * δ := by
  let f (i : ℕ) := (periodic U Y (if i = 0 then P else T) h i).dim r
  have h0 := dim_periodic_initial r U Y P J₀ L₀ h hl₀ ht₀ hu₀ hy₀
  have h1 : f h ≤ δ := by
    simpa [f, hh.ne'] using (dim_periodic_last r U Y T L h).trans hne
  have hs (i : ℕ) (hi : i < h) : f i ≤ 2 * f (i + 1) + (4 * h + 8) * δ := by
    have hq : r.rank ((if i = 0 then P else T) - Q * (if i = 0 then P else T)) ≤ δ := by
      split <;> assumption
    simpa only [f, Nat.succ_ne_zero, ↓reduceIte] using
      dim_periodic_step r U Y _ Q T J L' h i hi hq hl ht hu hy
  have he := recurrence_bound f h h1 hs
  simp only [f, ↓reduceIte] at he
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hd]

end PPFormula

end B0179
