module

public import B0182.Statements.Main
public import B0182.Stability.Separation
public import B0057.Gowers.Cube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace B0182

open Finset B0057 B0057.Statements Real
open scoped BigOperators ComplexConjugate

theorem norm_toCircle_coe_sub_one (t : ℝ) :
    ‖(AddCircle.toCircle (t : UnitAddCircle) : ℂ) - 1‖ = 2 * |Real.sin (π * t)| := by
  rw [coe_toCircle_coe, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two,
    Real.norm_eq_abs]
  congr 3
  ring

theorem norm_toCircle_coe_sub_one_le (t : ℝ) :
    ‖(AddCircle.toCircle (t : UnitAddCircle) : ℂ) - 1‖ ≤ 2 * π * |t| := by
  rw [norm_toCircle_coe_sub_one]
  have h := Real.abs_sin_le_abs (x := π * t)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

theorem exists_lift (θ : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = θ ∧ |r| ≤ 1 / 2 ∧
      4 * |r| ≤ ‖(AddCircle.toCircle θ : ℂ) - 1‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨x - round x, ?_, abs_sub_round x, ?_⟩
  · rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  · have hx : ((x : ℝ) : UnitAddCircle) = ((x - round x : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, eq_comm, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨round x, by simp⟩
    change 4 * |x - round x| ≤ ‖(AddCircle.toCircle ((x : ℝ) : UnitAddCircle) : ℂ) - 1‖
    rw [hx, norm_toCircle_coe_sub_one]
    set r := x - round x
    have hr : |r| ≤ 1 / 2 := abs_sub_round x
    have h1 : 0 ≤ π * |r| := mul_nonneg Real.pi_pos.le (abs_nonneg r)
    have h2 : π * |r| ≤ π / 2 := by nlinarith [Real.pi_pos]
    have h3 := Real.mul_le_sin h1 h2
    have hs : 0 ≤ Real.sin (π * |r|) := le_trans (by positivity) h3
    have h4 : |Real.sin (π * r)| = Real.sin (π * |r|) := by
      rcases le_total 0 r with h | h
      · have e : π * |r| = π * r := by rw [abs_of_nonneg h]
        rw [e] at hs ⊢
        exact abs_of_nonneg hs
      · have e : π * |r| = -(π * r) := by rw [abs_of_nonpos h]; ring
        rw [e, Real.sin_neg] at hs ⊢
        exact abs_of_nonpos (by linarith)
    rw [h4]
    have h5 : 2 / π * (π * |r|) = 2 * |r| := by field_simp
    linarith

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem expect_norm_sub_sq_le {g : V → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) {c : ℂ} (hc : ‖c‖ = 1) :
    𝔼 x, ‖g x - c‖ ^ 2 ≤ 2 - 2 * (𝔼 x, g x * conj c).re := by
  have hpt : ∀ x, ‖g x - c‖ ^ 2 ≤ 2 - 2 * (g x * conj c).re := fun x => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hc]
    have := hg x
    nlinarith [norm_nonneg (g x)]
  calc 𝔼 x, ‖g x - c‖ ^ 2 ≤ 𝔼 x, (2 - 2 * (g x * conj c).re) := expect_le_expect fun x _ => hpt x
    _ = 2 - 2 * (𝔼 x, g x * conj c).re := by
      rw [expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect, Complex.re_expect]

theorem exists_expect_norm_sub_toCircle_le {g : V → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ θ : UnitAddCircle, 𝔼 x, ‖g x - (AddCircle.toCircle θ : ℂ)‖ ≤
      2 * Real.sqrt (1 - ‖𝔼 x, g x‖) := by
  set c := 𝔼 x, g x with hcdef
  have hc1 : ‖c‖ ≤ 1 := norm_expect_le_one g hg
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    rw [hc, norm_zero, sub_zero, Real.sqrt_one, mul_one]
    calc 𝔼 x, ‖g x - (AddCircle.toCircle (0 : UnitAddCircle) : ℂ)‖ ≤ 𝔼 _x : V, (2 : ℝ) :=
          expect_le_expect fun x _ => by
            rw [coe_toCircle_zero]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one]
            linarith [hg x]
      _ = 2 := Fintype.expect_const _
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hu : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos, div_self hcpos.ne']
  obtain ⟨θ, hθ⟩ := exists_toCircle_eq_of_norm_eq_one hu
  refine ⟨θ, ?_⟩
  rw [hθ]
  have hsq := expect_norm_sub_sq_le hg hu
  have hre : (𝔼 x, g x * conj (c / (‖c‖ : ℂ))).re = ‖c‖ := by
    rw [← Finset.expect_mul, ← hcdef, map_div₀, Complex.conj_ofReal, mul_div_assoc',
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show ((‖c‖ ^ 2 : ℝ) : ℂ) / (‖c‖ : ℂ) = ((‖c‖ : ℝ) : ℂ) by
      rw [Complex.ofReal_pow, pow_two, mul_div_assoc, div_self (by exact_mod_cast hcpos.ne'),
        mul_one]]
    exact Complex.ofReal_re _
  rw [hre] at hsq
  have hJ := sq_expect_le_expect_sq fun x => ‖g x - c / (‖c‖ : ℂ)‖
  have h0 : 0 ≤ 𝔼 x, ‖g x - c / (‖c‖ : ℂ)‖ := expect_nonneg fun x _ => norm_nonneg _
  rw [show 2 * Real.sqrt (1 - ‖c‖) = Real.sqrt (4 * (1 - ‖c‖)) by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem exists_isNonclassicalPoly_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, δ = B0182.Statements.stabilityThreshold 0 ε ∧ 0 < δ ∧
      ∀ (W : Type) [AddCommGroup W] [Fintype W] (u : W → ℂ),
      (∀ x, ‖u x‖ ≤ 1) → 1 - δ ≤ (gowersAvg 1 u).re →
        ∃ P : W → UnitAddCircle, IsNonclassicalPoly 0 P ∧
          𝔼 x, ‖u x - (AddCircle.toCircle (P x) : ℂ)‖ ≤ ε := by
  refine ⟨ε ^ 2 / 4, rfl, by positivity, fun W _ _ u hu hA => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_expect_norm_sub_toCircle_le hu
  refine ⟨fun _ => θ, isNonclassicalPoly_const 0 θ, hθ.trans ?_⟩
  rw [gowersAvg_one, Complex.ofReal_re] at hA
  have h1 : ‖𝔼 x, u x‖ ≤ 1 := norm_expect_le_one u hu
  have h2 : 1 - ε ^ 2 / 4 ≤ ‖𝔼 x, u x‖ := by nlinarith [norm_nonneg (𝔼 x, u x)]
  have h3 : Real.sqrt (1 - ‖𝔼 x, u x‖) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  linarith

end B0182
