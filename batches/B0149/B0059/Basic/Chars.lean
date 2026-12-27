module

public import B0059.Basic.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0059

open Matrix

noncomputable section

theorem sum_stdAddChar_mul (n : ℕ) [NeZero n] (c : ZMod n) :
    ∑ b : ZMod n, ZMod.stdAddChar (b * c) = if c = 0 then (n : ℂ) else 0 := by
  rw [AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  by_cases h : c = 0 <;> simp [h]

theorem norm_stdAddChar {n : ℕ} [NeZero n] (a : ZMod n) : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem star_stdAddChar {n : ℕ} [NeZero n] (a : ZMod n) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdAddChar a)]
  rfl

theorem stdAddChar_sum {n : ℕ} [NeZero n] {Q : Type} (s : Finset Q) (f : Q → ZMod n) :
    ZMod.stdAddChar (∑ q ∈ s, f q) = ∏ q ∈ s, ZMod.stdAddChar (f q) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem stdAddChar_neg_mul {n : ℕ} [NeZero n] (a : ZMod n) :
    ZMod.stdAddChar (-a) * ZMod.stdAddChar a = 1 := by
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

theorem star_ofReal' (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

theorem star_scale_mul (s : ℝ) {n : ℕ} [NeZero n] (a b : ZMod n) :
    star ((s : ℂ) * ZMod.stdAddChar a) * ((s : ℂ) * ZMod.stdAddChar b) =
      ((s * s : ℝ) : ℂ) * ZMod.stdAddChar (b - a) := by
  rw [star_mul', star_stdAddChar, star_ofReal', sub_eq_add_neg, AddChar.map_add_eq_mul,
    Complex.ofReal_mul]
  ring

theorem I_pow_val (a : ZMod 4) : Complex.I ^ a.val = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  conv_lhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem stdAddChar_one_four : (ZMod.stdAddChar (1 : ZMod 4) : ℂ) = Complex.I := by
  have h : (1 : ZMod 4).val = 1 := rfl
  rw [← I_pow_val, h, pow_one]

def bellAmp (d : ℕ) [NeZero d] (x : ZMod d × ZMod d) (p t : ZMod d) : ℂ :=
  if p = t + x.1 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-(x.2 * t)) else 0

theorem bell_term (d : ℕ) [NeZero d] (x : ZMod d × ZMod d) (p t p' t' : ZMod d) :
    star (bellAmp d x p t) * bellAmp d x p' t' =
      if p = t + x.1 ∧ p' = t' + x.1 then
        (((d : ℝ)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (x.2 * (t - t')) else 0 := by
  unfold bellAmp
  by_cases h1 : p = t + x.1
  · by_cases h2 : p' = t' + x.1
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, star_scale_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg d),
        show -(x.2 * t') - -(x.2 * t) = x.2 * (t - t') by ring]
    · rw [ite_eq_right h2,
        ite_eq_right (show ¬(p = t + x.1 ∧ p' = t' + x.1) from fun h => h2 h.2), mul_zero]
  · rw [ite_eq_right h1,
      ite_eq_right (show ¬(p = t + x.1 ∧ p' = t' + x.1) from fun h => h1 h.1), star_zero,
      zero_mul]

theorem bell_complete (d : ℕ) [NeZero d] (p t p' t' : ZMod d) :
    ∑ x, star (bellAmp d x p t) * bellAmp d x p' t' = if p = p' ∧ t = t' then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  have inner : ∀ a : ZMod d,
      ∑ b : ZMod d, star (bellAmp d (a, b) p t) * bellAmp d (a, b) p' t' =
        if p = t + a ∧ p' = t' + a ∧ t = t' then 1 else 0 := by
    intro a
    simp only [bell_term]
    by_cases hc : p = t + a ∧ p' = t' + a
    · simp only [ite_eq_left hc]
      rw [← Finset.mul_sum, sum_stdAddChar_mul]
      by_cases ht : t = t'
      · rw [ite_eq_left (sub_eq_zero.mpr ht), ite_eq_left ⟨hc.1, hc.2, ht⟩, Complex.ofReal_inv]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))
      · rw [ite_eq_right (sub_ne_zero.mpr ht),
          ite_eq_right (show ¬(p = t + a ∧ p' = t' + a ∧ t = t') from fun h => ht h.2.2),
          mul_zero]
    · simp only [ite_eq_right hc, Finset.sum_const_zero]
      rw [ite_eq_right (show ¬(p = t + a ∧ p' = t' + a ∧ t = t') from
        fun h => hc ⟨h.1, h.2.1⟩)]
  rw [Finset.sum_congr rfl fun a _ => inner a, Finset.sum_eq_single (p - t)]
  · have e1 : t + (p - t) = p := by ring
    by_cases ht : t = t'
    · subst ht
      rw [e1]
      by_cases hp : p = p'
      · simp [hp]
      · simp [hp, Ne.symm hp]
    · simp [ht]
  · intro a _ ha
    rw [ite_eq_right]
    rintro ⟨h1, -, -⟩
    exact ha (by rw [h1]; ring)
  · simp

def hadAmp (c f : ZMod 2) : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (c * f)

theorem hadamard_complete (f f' : ZMod 2) :
    ∑ c, star (hadAmp c f) * hadAmp c f' = if f = f' then 1 else 0 := by
  simp only [hadAmp, star_scale_mul]
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have e : ∀ c : ZMod 2, c * f' - c * f = c * (f' - f) := fun c => by ring
  simp only [hs, e]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases h : f = f'
  · rw [ite_eq_left (sub_eq_zero.mpr h.symm), ite_eq_left h]
    push_cast
    norm_num
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm h)), ite_eq_right h, mul_zero]

def fourierAmp (s t : ZMod 4) : ℂ := ((1 / 2 : ℝ) : ℂ) * ZMod.stdAddChar (-(s * t))

theorem fourier_complete (t t' : ZMod 4) :
    ∑ s, star (fourierAmp s t) * fourierAmp s t' = if t = t' then 1 else 0 := by
  simp only [fourierAmp, star_scale_mul]
  have e : ∀ s : ZMod 4, -(s * t') - -(s * t) = s * (t - t') := fun s => by ring
  simp only [e]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases h : t = t'
  · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h]
    push_cast
    norm_num
  · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h, mul_zero]

end

end B0059
