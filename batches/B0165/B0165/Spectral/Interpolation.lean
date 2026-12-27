module

public import B0165.Spectral.Centered
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0165

open Finset Complex Classical

noncomputable section

def complexPower (a : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else Complex.exp ((1 - z / 2) * (Real.log a : ℂ))

theorem differentiable_complexPower (a : ℝ) : Differentiable ℂ (complexPower a) := by
  unfold complexPower
  split_ifs
  · exact differentiable_const 0
  · fun_prop

theorem norm_complexPower {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖complexPower a z‖ = Real.exp ((1 - z.re / 2) * Real.log a) := by
  rw [complexPower, ite_eq_right ha.ne', Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.sub_re]

theorem norm_complexPower_le_one {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {z : ℂ}
    (hz : z.re ≤ 1) : ‖complexPower a z‖ ≤ 1 := by
  rcases ha.eq_or_lt with h | h
  · rw [complexPower, ite_eq_left h.symm, norm_zero]
    exact zero_le_one
  · rw [norm_complexPower h, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos ha ha1)

theorem norm_complexPower_re_zero {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z.re = 0) :
    ‖complexPower a z‖ = a := by
  rcases ha.eq_or_lt with h | h
  · rw [complexPower, ite_eq_left h.symm, norm_zero, ← h]
  · rw [norm_complexPower h, hz]
    simp [Real.exp_log h]

theorem sq_norm_complexPower_re_one {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z.re = 1) :
    ‖complexPower a z‖ ^ 2 = a := by
  rcases ha.eq_or_lt with h | h
  · rw [complexPower, ite_eq_left h.symm, norm_zero, ← h]
    norm_num
  · rw [norm_complexPower h, hz, ← Real.exp_nat_mul]
    norm_num
    rw [show 2 * (1 / 2 * Real.log a) = Real.log a by ring, Real.exp_log h]

theorem complexPower_two_thirds {a : ℝ} (ha : 0 ≤ a) :
    complexPower a (2 / 3) = ((a ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
  rcases ha.eq_or_lt with h | h
  · rw [complexPower, ite_eq_left h.symm, ← h, Real.zero_rpow (by norm_num)]
    simp
  · rw [complexPower, ite_eq_right h.ne', Real.rpow_def_of_pos h, Complex.ofReal_exp]
    congr 1
    push_cast
    ring

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}

def interpolant (E : L → R → Prop) (d₂ : ℕ) (s : L → ℝ) (t : R → ℝ) (z : ℂ) : ℂ :=
  ∑ x, ∑ y, (centered E d₂ x y : ℂ) * complexPower (s x) z * complexPower (t y) z

theorem abs_centered_rpow_le (hb : IsBiregular E d₁ d₂) (s : L → ℝ) (t : R → ℝ)
    (hs : ∀ x, 0 ≤ s x) (hs1 : ∑ x, s x = 1) (ht : ∀ y, 0 ≤ t y) (ht1 : ∑ y, t y = 1) :
    |∑ x, ∑ y, centered E d₂ x y * s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ)| ≤
      singularValue E 1 ^ (2 / 3 : ℝ) := by
  have hsle : ∀ x, s x ≤ 1 := fun x => by
    rw [← hs1]
    exact single_le_sum (fun i _ => hs i) (mem_univ x)
  have htle : ∀ y, t y ≤ 1 := fun y => by
    rw [← ht1]
    exact single_le_sum (fun i _ => ht i) (mem_univ y)
  have hc : ∀ x y, |centered E d₂ x y| ≤ 1 := fun x y =>
    abs_centered_le x y (degree_le_card hb y)
  have hd : Differentiable ℂ (interpolant E d₂ s t) := by
    unfold interpolant
    have := fun x => differentiable_complexPower (s x)
    have := fun y => differentiable_complexPower (t y)
    fun_prop
  have hmain := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    (interpolant E d₂ s t) (z := (2 / 3 : ℂ)) (a := 1) (b := singularValue E 1)
    (by simp [Complex.HadamardThreeLines.verticalClosedStrip]; norm_num)
    hd.diffContOnCl ?_ ?_ ?_
  · have e : interpolant E d₂ s t (2 / 3) =
        ((∑ x, ∑ y, centered E d₂ x y * s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
      unfold interpolant
      have h1 : ∀ x, complexPower (s x) (2 / 3) = ((s x ^ (2 / 3 : ℝ) : ℝ) : ℂ) :=
        fun x => complexPower_two_thirds (hs x)
      have h2 : ∀ y, complexPower (t y) (2 / 3) = ((t y ^ (2 / 3 : ℝ) : ℝ) : ℂ) :=
        fun y => complexPower_two_thirds (ht y)
      simp only [h1, h2]
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hmain
    have hre : (2 / 3 : ℂ).re = 2 / 3 := by norm_num
    rw [hre, Real.one_rpow, one_mul] at hmain
    exact hmain
  · refine ⟨∑ x : L, ∑ y : R, (1 : ℝ), ?_⟩
    rintro r ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
      Set.mem_Icc] at hz
    simp only [Function.comp_apply, interpolant]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (sum_le_sum fun y _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |centered E d₂ x y| * ‖complexPower (s x) z‖ * ‖complexPower (t y) z‖
        ≤ 1 * 1 * 1 := by
          gcongr
          · exact hc x y
          · exact norm_complexPower_le_one (hs x) (hsle x) hz.2
          · exact norm_complexPower_le_one (ht y) (htle y) hz.2
      _ = 1 := by norm_num
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    unfold interpolant
    calc ‖∑ x, ∑ y, (centered E d₂ x y : ℂ) * complexPower (s x) z * complexPower (t y) z‖
        ≤ ∑ x, ∑ y, ‖(centered E d₂ x y : ℂ) * complexPower (s x) z *
            complexPower (t y) z‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun x _ => norm_sum_le _ _)
      _ ≤ ∑ x, ∑ y, s x * t y := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_complexPower_re_zero (hs x) hz, norm_complexPower_re_zero (ht y) hz]
          calc |centered E d₂ x y| * s x * t y ≤ 1 * s x * t y := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc x y) (hs x))
                  (ht y)
            _ = s x * t y := by ring
      _ = 1 := by rw [← sum_mul_sum, hs1, ht1, one_mul]
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have h := norm_centered_bilinear_le hb (fun x => complexPower (s x) z)
      (fun y => complexPower (t y) z)
    have h1 : ∀ x, ‖complexPower (s x) z‖ ^ 2 = s x := fun x =>
      sq_norm_complexPower_re_one (hs x) hz
    have h2 : ∀ y, ‖complexPower (t y) z‖ ^ 2 = t y := fun y =>
      sq_norm_complexPower_re_one (ht y) hz
    simp only [h1, h2,
      hs1, ht1, Real.sqrt_one, mul_one] at h
    exact h

end

end B0165
