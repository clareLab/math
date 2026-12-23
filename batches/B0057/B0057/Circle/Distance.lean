module

public import B0057.Gowers.Average
public import B0057.Circle.Fractions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace B0057

open Finset
open scoped BigOperators ComplexConjugate Real

theorem norm_toCircle (θ : UnitAddCircle) : ‖(AddCircle.toCircle θ : ℂ)‖ = 1 :=
  Circle.norm_coe _

theorem coe_toCircle_add (θ θ' : UnitAddCircle) :
    (AddCircle.toCircle (θ + θ') : ℂ) = AddCircle.toCircle θ * AddCircle.toCircle θ' := by
  rw [AddCircle.toCircle_add, Circle.coe_mul]

theorem coe_toCircle_neg (θ : UnitAddCircle) :
    (AddCircle.toCircle (-θ) : ℂ) = conj (AddCircle.toCircle θ : ℂ) := by
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem coe_toCircle_zero : (AddCircle.toCircle (0 : UnitAddCircle) : ℂ) = 1 := by
  rw [AddCircle.toCircle_zero, Circle.coe_one]

theorem coe_toCircle_sub (θ θ' : UnitAddCircle) :
    (AddCircle.toCircle (θ - θ') : ℂ) =
      AddCircle.toCircle θ * conj (AddCircle.toCircle θ' : ℂ) := by
  rw [sub_eq_add_neg, coe_toCircle_add, coe_toCircle_neg]

theorem mul_conj_toCircle (θ : UnitAddCircle) :
    (AddCircle.toCircle θ : ℂ) * conj (AddCircle.toCircle θ : ℂ) = 1 := by
  rw [← coe_toCircle_neg, ← coe_toCircle_add, add_neg_cancel, coe_toCircle_zero]

theorem norm_sub_eq_norm_mul_conj_sub_one {u v : ℂ} (hv : ‖v‖ = 1) :
    ‖u - v‖ = ‖u * conj v - 1‖ := by
  have hv' : v * conj v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    norm_num
  calc ‖u - v‖ = ‖(u - v) * conj v‖ := by rw [norm_mul, Complex.norm_conj, hv, mul_one]
    _ = ‖u * conj v - 1‖ := by rw [sub_mul, hv']

theorem norm_toCircle_sub (θ θ' : UnitAddCircle) :
    ‖(AddCircle.toCircle θ : ℂ) - AddCircle.toCircle θ'‖ =
      ‖(AddCircle.toCircle (θ - θ') : ℂ) - 1‖ := by
  rw [norm_sub_eq_norm_mul_conj_sub_one (norm_toCircle θ'), coe_toCircle_sub]

theorem norm_toCircle_add_sub_one_le (θ θ' : UnitAddCircle) :
    ‖(AddCircle.toCircle (θ + θ') : ℂ) - 1‖ ≤
      ‖(AddCircle.toCircle θ : ℂ) - 1‖ + ‖(AddCircle.toCircle θ' : ℂ) - 1‖ := by
  rw [coe_toCircle_add]
  set a : ℂ := (AddCircle.toCircle θ : ℂ)
  set b : ℂ := (AddCircle.toCircle θ' : ℂ)
  calc ‖a * b - 1‖ = ‖a * (b - 1) + (a - 1)‖ := by ring_nf
    _ ≤ ‖a * (b - 1)‖ + ‖a - 1‖ := norm_add_le _ _
    _ = ‖a - 1‖ + ‖b - 1‖ := by rw [norm_mul, norm_toCircle, one_mul, add_comm]

theorem norm_toCircle_neg_sub_one (θ : UnitAddCircle) :
    ‖(AddCircle.toCircle (-θ) : ℂ) - 1‖ = ‖(AddCircle.toCircle θ : ℂ) - 1‖ := by
  have h : ∀ a : ℂ, conj a - 1 = conj (a - 1) := fun a => by simp
  rw [coe_toCircle_neg, h, Complex.norm_conj]

theorem norm_toCircle_sub_sub_one_le (θ θ' : UnitAddCircle) :
    ‖(AddCircle.toCircle (θ - θ') : ℂ) - 1‖ ≤
      ‖(AddCircle.toCircle θ : ℂ) - 1‖ + ‖(AddCircle.toCircle θ' : ℂ) - 1‖ := by
  have := norm_toCircle_add_sub_one_le θ (-θ')
  rwa [← sub_eq_add_neg, norm_toCircle_neg_sub_one] at this

theorem norm_toCircle_nsmul_sub_one_le (θ : UnitAddCircle) (n : ℕ) :
    ‖(AddCircle.toCircle (n • θ) : ℂ) - 1‖ ≤ n * ‖(AddCircle.toCircle θ : ℂ) - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (norm_toCircle_add_sub_one_le _ _).trans ?_
    push_cast
    linarith

theorem norm_toCircle_zsmul_sub_one_le (θ : UnitAddCircle) (n : ℤ) :
    ‖(AddCircle.toCircle (n • θ) : ℂ) - 1‖ ≤ n.natAbs * ‖(AddCircle.toCircle θ : ℂ) - 1‖ := by
  rcases Int.natAbs_eq n with h | h
  · rw [h, natCast_zsmul, Int.natAbs_natCast]
    exact norm_toCircle_nsmul_sub_one_le θ _
  · rw [h, neg_smul, natCast_zsmul, norm_toCircle_neg_sub_one, Int.natAbs_neg,
      Int.natAbs_natCast]
    exact norm_toCircle_nsmul_sub_one_le θ _

theorem norm_toCircle_sum_sub_one_le {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (θ : ι → UnitAddCircle) :
    ‖(AddCircle.toCircle (∑ i ∈ s, n i • θ i) : ℂ) - 1‖ ≤
      ∑ i ∈ s, (n i).natAbs * ‖(AddCircle.toCircle (θ i) : ℂ) - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (norm_toCircle_add_sub_one_le _ _).trans
      (add_le_add (norm_toCircle_zsmul_sub_one_le _ _) ih)

theorem norm_toCircle_sum_sign_sub_one_le {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (θ : ι → UnitAddCircle) :
    ‖(AddCircle.toCircle (∑ i ∈ s, ((-1 : ℤ) ^ n i) • θ i) : ℂ) - 1‖ ≤
      ∑ i ∈ s, ‖(AddCircle.toCircle (θ i) : ℂ) - 1‖ := by
  refine (norm_toCircle_sum_sub_one_le s _ θ).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, Nat.cast_one, one_mul]

theorem norm_toCircle_sub_one_le_two (θ : UnitAddCircle) :
    ‖(AddCircle.toCircle θ : ℂ) - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_toCircle, norm_one]
  norm_num

theorem coe_toCircle_coe (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ) = Complex.exp (Complex.I * (2 * π * x : ℝ)) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, mul_comm]
  congr 2
  push_cast
  ring

theorem four_div_le_norm_toCircle_sub_one {p : ℕ} (hp : 2 ≤ p) :
    4 / (p : ℝ) ≤ ‖(AddCircle.toCircle (((1 : ℝ) / p : ℝ) : UnitAddCircle) : ℂ) - 1‖ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  rw [coe_toCircle_coe, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hx : 2 * π * (1 / (p : ℝ)) / 2 = π / p := by ring
  rw [hx, norm_mul, Real.norm_two]
  have h1 : 0 ≤ π / p := div_nonneg Real.pi_pos.le hp0.le
  have h2 : π / p ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hp'
  have h3 := Real.mul_le_sin h1 h2
  have h4 : 2 / π * (π / p) = 2 / p := by field_simp
  rw [h4] at h3
  have h5 : 0 ≤ Real.sin (π / p) := le_trans (by positivity) h3
  rw [Real.norm_eq_abs, abs_of_nonneg h5]
  have : 4 / (p : ℝ) = 2 * (2 / p) := by ring
  rw [this]
  linarith

theorem exists_toCircle_eq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ θ : UnitAddCircle, (AddCircle.toCircle θ : ℂ) = u := by
  refine ⟨((Complex.arg u / (2 * π) : ℝ) : UnitAddCircle), ?_⟩
  rw [coe_toCircle_coe]
  have h : (2 * π * (Complex.arg u / (2 * π)) : ℝ) = Complex.arg u := by
    field_simp
  rw [h, mul_comm]
  have := Complex.norm_mul_exp_arg_mul_I u
  rwa [hu, Complex.ofReal_one, one_mul] at this

theorem exists_toCircle_near (z : ℂ) : ∃ θ : UnitAddCircle, ∀ u : ℂ, ‖u‖ = 1 →
    ‖u - AddCircle.toCircle θ‖ ≤ 2 * ‖u - z‖ := by
  by_cases hz : z = 0
  · refine ⟨0, fun u hu => ?_⟩
    rw [hz, coe_toCircle_zero, sub_zero, hu]
    calc ‖u - 1‖ ≤ ‖u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 * 1 := by rw [hu, norm_one]; norm_num
  · have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hn : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz', div_self hz'.ne']
    obtain ⟨θ, hθ⟩ := exists_toCircle_eq_of_norm_eq_one hn
    refine ⟨θ, fun u hu => ?_⟩
    rw [hθ]
    have h1 : ‖z - z / (‖z‖ : ℂ)‖ = |‖z‖ - 1| := by
      have : z - z / (‖z‖ : ℂ) = (z / (‖z‖ : ℂ)) * ((‖z‖ - 1 : ℝ) : ℂ) := by
        have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
        field_simp
        push_cast
        ring
      rw [this, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |‖z‖ - 1| ≤ ‖u - z‖ := by
      rw [← hu]
      calc |‖z‖ - ‖u‖| = |‖u‖ - ‖z‖| := abs_sub_comm _ _
        _ ≤ ‖u - z‖ := abs_norm_sub_norm_le u z
    calc ‖u - z / (‖z‖ : ℂ)‖ = ‖(u - z) + (z - z / (‖z‖ : ℂ))‖ := by ring_nf
      _ ≤ ‖u - z‖ + ‖z - z / (‖z‖ : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ‖u - z‖ := by rw [h1]; linarith

noncomputable def deviation {X : Type*} [Fintype X] (L : X → UnitAddCircle) : ℝ :=
  𝔼 w, ‖(AddCircle.toCircle (L w) : ℂ) - 1‖

section Deviation

variable {X : Type*} [Fintype X]

theorem deviation_nonneg (L : X → UnitAddCircle) : 0 ≤ deviation L :=
  Finset.expect_nonneg fun _ _ => norm_nonneg _

theorem deviation_add_le (L L' : X → UnitAddCircle) :
    deviation (fun w => L w + L' w) ≤ deviation L + deviation L' := by
  rw [deviation, deviation, deviation, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun w _ => norm_toCircle_add_sub_one_le _ _

theorem deviation_sub_le (L L' : X → UnitAddCircle) :
    deviation (fun w => L w - L' w) ≤ deviation L + deviation L' := by
  rw [deviation, deviation, deviation, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun w _ => norm_toCircle_sub_sub_one_le _ _

theorem deviation_neg (L : X → UnitAddCircle) : deviation (fun w => -L w) = deviation L := by
  simp only [deviation, norm_toCircle_neg_sub_one]

theorem deviation_nsmul_le (L : X → UnitAddCircle) (n : ℕ) :
    deviation (fun w => n • L w) ≤ n * deviation L := by
  rw [deviation, deviation, Finset.mul_expect]
  exact Finset.expect_le_expect fun w _ => norm_toCircle_nsmul_sub_one_le _ _

theorem deviation_comp_bijective (L : X → UnitAddCircle) {C : X → X} (hC : Function.Bijective C) :
    deviation (fun w => L (C w)) = deviation L :=
  Fintype.expect_bijective C hC _ _ fun _ => rfl

theorem deviation_sum_le {ι : Type*} (s : Finset ι) (L : ι → X → UnitAddCircle) :
    deviation (fun w => ∑ i ∈ s, L i w) ≤ ∑ i ∈ s, deviation (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deviation]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (deviation_add_le _ _).trans (add_le_add le_rfl ih)

end Deviation

end B0057
