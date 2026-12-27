module

public import B0165.Spectral.Biadjacency
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

namespace B0165

open Finset Module LinearMap InnerProductSpace Classical

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}

def centered (E : L → R → Prop) (d₂ : ℕ) (x : L) (y : R) : ℝ :=
  biadjacency E x y - d₂ / Fintype.card L

theorem centered_sum_eq (hb : IsBiregular E d₁ d₂) (u : L → ℝ) (y : R) :
    ∑ x, centered E d₂ x y * u x =
      ∑ x, biadjacency E x y * (u x - (∑ x', u x') / Fintype.card L) := by
  simp only [centered, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  rw [← sum_mul, sum_biadjacency_left, hb.2 y, ← mul_sum]
  ring

theorem sum_sq_sub_mean_le (u : L → ℝ) :
    ∑ x, (u x - (∑ x', u x') / Fintype.card L) ^ 2 ≤ ∑ x, u x ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card L) with h0 | hpos
  · have : IsEmpty L := Fintype.card_eq_zero_iff.1 h0
    simp
  · have hm : (0 : ℝ) < Fintype.card L := by exact_mod_cast hpos
    set a := (∑ x', u x') / Fintype.card L with ha
    have e : ∑ x, (u x - a) ^ 2 = ∑ x, u x ^ 2 - Fintype.card L * a ^ 2 := by
      have h1 : ∑ x, u x = Fintype.card L * a := by
        rw [ha]
        field_simp
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← sum_mul, ← mul_sum, h1]
      ring
    rw [e]
    nlinarith [sq_nonneg a]

theorem centered_sq_le (hb : IsBiregular E d₁ d₂) (u : L → ℝ) :
    ∑ y, (∑ x, centered E d₂ x y * u x) ^ 2 ≤ singularValue E 1 ^ 2 * ∑ x, u x ^ 2 := by
  simp only [centered_sum_eq hb]
  set w : L → ℝ := fun x => u x - (∑ x', u x') / Fintype.card L with hw
  have hw' : ∀ x, u x - (∑ x', u x') / Fintype.card L = w x := fun _ => rfl
  simp only [hw']
  have hle := sum_sq_sub_mean_le u
  simp only [hw'] at hle
  rcases Nat.lt_or_ge 1 (Fintype.card L) with hL | hL
  · have hsum : ∑ x, w x = 0 := by
      have hm : (0 : ℝ) < Fintype.card L := by
        have : 0 < Fintype.card L := by omega
        exact_mod_cast this
      simp only [hw, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    have h := norm_sq_gramMap_le_of_sum_eq_zero hb hL (WithLp.toLp 2 w) (by simpa using hsum)
    rw [norm_sq_euclidean, norm_sq_euclidean] at h
    simp only [gramMap_apply] at h
    calc ∑ y, (∑ x, biadjacency E x y * w x) ^ 2 ≤ singularValue E 1 ^ 2 * ∑ x, w x ^ 2 := by
          simpa using h
      _ ≤ singularValue E 1 ^ 2 * ∑ x, u x ^ 2 :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  · have hw0 : ∀ x, w x = 0 := by
      intro x
      have hsub : Subsingleton L := Fintype.card_le_one_iff_subsingleton.1 hL
      have : Nonempty L := ⟨x⟩
      have h1 : Fintype.card L = 1 := le_antisymm hL Fintype.card_pos
      simp only [hw]
      rw [h1, Fintype.sum_subsingleton _ x]
      simp
    calc ∑ y, (∑ x, biadjacency E x y * w x) ^ 2 = 0 := by simp [hw0]
      _ ≤ _ := by positivity

theorem norm_centered_bilinear_le (hb : IsBiregular E d₁ d₂) (a : L → ℂ) (b : R → ℂ) :
    ‖∑ x, ∑ y, (centered E d₂ x y : ℂ) * a x * b y‖ ≤
      singularValue E 1 * √(∑ x, ‖a x‖ ^ 2) * √(∑ y, ‖b y‖ ^ 2) := by
  set h : R → ℂ := fun y => ∑ x, (centered E d₂ x y : ℂ) * a x with hh
  have e : ∑ x, ∑ y, (centered E d₂ x y : ℂ) * a x * b y = ∑ y, h y * b y := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [hh, sum_mul]
  rw [e]
  have hre : ∀ y, (h y).re = ∑ x, centered E d₂ x y * (a x).re := by
    intro y
    simp [hh, Complex.re_sum]
  have him : ∀ y, (h y).im = ∑ x, centered E d₂ x y * (a x).im := by
    intro y
    simp [hh, Complex.im_sum]
  have hnorm : ∑ y, ‖h y‖ ^ 2 ≤ singularValue E 1 ^ 2 * ∑ x, ‖a x‖ ^ 2 := by
    have e1 : ∀ y, ‖h y‖ ^ 2 = (∑ x, centered E d₂ x y * (a x).re) ^ 2 +
        (∑ x, centered E d₂ x y * (a x).im) ^ 2 := by
      intro y
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      ring
    have e2 : ∀ x, ‖a x‖ ^ 2 = (a x).re ^ 2 + (a x).im ^ 2 := by
      intro x
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [e1, e2, sum_add_distrib, mul_add]
    exact add_le_add (centered_sq_le hb _) (centered_sq_le hb _)
  have hσ : 0 ≤ singularValue E 1 := (gramMap E).singularValues_nonneg 1
  calc ‖∑ y, h y * b y‖ ≤ ∑ y, ‖h y‖ * ‖b y‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ √(∑ y, ‖h y‖ ^ 2) * √(∑ y, ‖b y‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ singularValue E 1 * √(∑ x, ‖a x‖ ^ 2) * √(∑ y, ‖b y‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        calc √(∑ y, ‖h y‖ ^ 2) ≤ √(singularValue E 1 ^ 2 * ∑ x, ‖a x‖ ^ 2) :=
              Real.sqrt_le_sqrt hnorm
          _ = singularValue E 1 * √(∑ x, ‖a x‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ]

omit [Fintype R] in
theorem abs_centered_le (x : L) (y : R) (hd : (d₂ : ℝ) ≤ Fintype.card L) :
    |centered E d₂ x y| ≤ 1 := by
  have h0 : 0 ≤ (d₂ : ℝ) / Fintype.card L := by positivity
  have h1 : (d₂ : ℝ) / Fintype.card L ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card L) with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]
      exact hd
  unfold centered
  rw [biadjacency_apply]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem degree_le_card (hb : IsBiregular E d₁ d₂) (y : R) : (d₂ : ℝ) ≤ Fintype.card L := by
  rw [← hb.2 y]
  exact_mod_cast card_le_univ _

end

end B0165
