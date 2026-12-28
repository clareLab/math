module

public import B0174.Gap.Fourier
public import B0174.Rational.HilbertSchmidt
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

section Character

variable {s : ℕ} [NeZero s]

theorem norm_stdAddChar (x : ZMod s) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem stdAddChar_mul_star (x : ZMod s) :
    ZMod.stdAddChar x * (starRingEnd ℂ) (ZMod.stdAddChar x) = 1 := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

theorem stdAddChar_ne_zero (x : ZMod s) : ZMod.stdAddChar x ≠ 0 := by
  intro h
  have := norm_stdAddChar x
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem sum_stdAddChar_mul (c : ZMod s) :
    ∑ x : ZMod s, ZMod.stdAddChar (x * c) = if c = 0 then (s : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar s), ZMod.card]
  split_ifs <;> simp

theorem stdAddChar_natCast_mul (n : ℕ) (c : ZMod s) :
    ZMod.stdAddChar ((n : ZMod s) * c) = ZMod.stdAddChar c ^ n := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

theorem stdAddChar_pow_card (c : ZMod s) : ZMod.stdAddChar c ^ s = 1 := by
  rw [← stdAddChar_natCast_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]

theorem stdAddChar_eq_one_iff (c : ZMod s) : ZMod.stdAddChar c = 1 ↔ c = 0 := by
  constructor
  · intro h
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := s))] at h
    exact ZMod.injective_stdAddChar h
  · rintro rfl
    exact AddChar.map_zero_eq_one _

theorem norm_geom_sum_le (w : ℂ) (hw : ‖w‖ = 1) (r : ℕ) : ‖∑ j ∈ range r, w ^ j‖ ≤ r := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hw]

theorem norm_geom_sum_stdAddChar_le (c : ZMod s) (hc : c ≠ 0) (m : ℕ) :
    ‖∑ j ∈ range m, ZMod.stdAddChar c ^ j‖ ≤ s := by
  set w := ZMod.stdAddChar c with hw
  have hw1 : w - 1 ≠ 0 := fun h => hc ((stdAddChar_eq_one_iff c).mp (sub_eq_zero.mp h))
  have hm : w ^ m = w ^ (m % s) := by
    conv_lhs => rw [← Nat.div_add_mod m s, pow_add, pow_mul, stdAddChar_pow_card, one_pow,
      one_mul]
  have e : ∑ j ∈ range m, w ^ j = ∑ j ∈ range (m % s), w ^ j := by
    have h1 := geom_sum_mul w m
    have h2 := geom_sum_mul w (m % s)
    rw [hm, ← h2] at h1
    exact mul_right_cancel₀ hw1 h1
  rw [e]
  refine (norm_geom_sum_le w (norm_stdAddChar c) _).trans ?_
  exact_mod_cast (Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne s))).le

theorem norm_one_sub_sq (z : ℂ) (hz : ‖z‖ = 1) : ‖1 - z‖ ^ 2 = 2 - 2 * z.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

theorem sum_norm_one_sub_pow_sq (c : ZMod s) (hc : c ≠ 0) (m : ℕ) (hm : 2 * s ≤ m) :
    (m : ℝ) ≤ ∑ j ∈ range m, ‖1 - ZMod.stdAddChar c ^ j‖ ^ 2 := by
  have hw := norm_stdAddChar c
  have e : ∀ j ∈ range m, ‖1 - ZMod.stdAddChar c ^ j‖ ^ 2 =
      2 - 2 * (ZMod.stdAddChar c ^ j).re := fun j _ =>
    norm_one_sub_sq _ (by rw [norm_pow, hw, one_pow])
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hre : (∑ j ∈ range m, (ZMod.stdAddChar c ^ j).re) ≤ s := by
    rw [← Complex.re_sum]
    exact (Complex.re_le_norm _).trans (norm_geom_sum_stdAddChar_le c hc m)
  have hmR : (2 * s : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end Character

section Frequency

def freq (h i : ℕ) : ℕ := if i < h then 2 * i else 2 * (i - h) + 1

theorem freq_lt {h i : ℕ} (hi : i < 2 * h) : freq h i < 2 * h := by
  unfold freq
  split_ifs <;> omega

theorem freq_injective {h i i' : ℕ} (_hi : i < 2 * h) (_hi' : i' < 2 * h)
    (e : freq h i = freq h i') : i = i' := by
  unfold freq at e
  split_ifs at e <;> omega

variable {s h : ℕ} [NeZero s]

omit [NeZero s] in
theorem freq_cast_injective (hs : s = 2 * h) {i i' : Fin s}
    (e : ((freq h i : ℕ) : ZMod s) = ((freq h i' : ℕ) : ZMod s)) : i = i' := by
  have h1 := freq_lt (h := h) (i := i) (by omega)
  have h2 := freq_lt (h := h) (i := i') (by omega)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact Fin.ext (freq_injective (by omega) (by omega) e)

theorem stdAddChar_half (hs : s = 2 * h) :
    ZMod.stdAddChar ((h : ℕ) : ZMod s) = -1 := by
  have e : ((h : ℕ) : ZMod s) = (((h : ℤ)) : ZMod s) := by simp
  rw [e, ZMod.stdAddChar_coe]
  have hh : (h : ℂ) ≠ 0 := by
    have : h ≠ 0 := by
      intro h0
      have := NeZero.ne s
      omega
    exact_mod_cast this
  have : 2 * (Real.pi : ℂ) * Complex.I * ((h : ℤ) : ℂ) / (s : ℂ) = Real.pi * Complex.I := by
    rw [hs]
    push_cast
    field_simp
  rw [this, Complex.exp_pi_mul_I]

omit [NeZero s] in
theorem cross_odd (hs : s = 2 * h) {i i' : Fin s} (hcross : ¬ ((i : ℕ) < h ↔ (i' : ℕ) < h)) :
    ∃ n : ℕ, n % 2 = 1 ∧ ((freq h i' : ℕ) : ZMod s) - ((freq h i : ℕ) : ZMod s) = (n : ZMod s) := by
  have hfi := freq_lt (h := h) (i := i) (by omega)
  refine ⟨freq h i' + s - freq h i, ?_, ?_⟩
  · unfold freq
    split_ifs <;> omega
  · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

theorem stdAddChar_cross_pow (hs : s = 2 * h) {i i' : Fin s}
    (hcross : ¬ ((i : ℕ) < h ↔ (i' : ℕ) < h)) :
    ZMod.stdAddChar (((freq h i' : ℕ) : ZMod s) - ((freq h i : ℕ) : ZMod s)) ^ h = -1 := by
  obtain ⟨n, hn, e⟩ := cross_odd hs hcross
  rw [e, ← stdAddChar_natCast_mul, mul_comm, stdAddChar_natCast_mul, stdAddChar_half hs]
  exact Odd.neg_one_pow (Nat.odd_iff.mpr hn)

end Frequency

section Transform

variable (s h m : ℕ) [NeZero s]

def finCast (s : ℕ) [NeZero s] : Fin s ≃+* ZMod s := ZMod.finEquiv s

def dft : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun a i => ((Real.sqrt s : ℝ) : ℂ)⁻¹ *
    ZMod.stdAddChar (finCast s a * ((freq h i : ℕ) : ZMod s))

variable {s h m}

omit [NeZero s] in
theorem sqrt_inv_sq : (((Real.sqrt s : ℝ) : ℂ)⁻¹) * (((Real.sqrt s : ℝ) : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg s)]
  push_cast
  rfl

theorem sum_finCast {M : Type*} [AddCommMonoid M] (g : ZMod s → M) :
    ∑ a : Fin s, g (finCast s a) = ∑ x, g x :=
  Equiv.sum_comp (finCast s).toEquiv g

theorem dft_conjTranspose_mul (hs : s = 2 * h) : (dft s h)ᴴ * dft s h = 1 := by
  ext i i'
  rw [Matrix.mul_apply]
  simp only [dft, conjTranspose_apply, of_apply, star_mul', Complex.star_def, map_inv₀,
    Complex.conj_ofReal]
  have e : ∀ a : Fin s, (((Real.sqrt s : ℝ) : ℂ)⁻¹ *
      (starRingEnd ℂ) (ZMod.stdAddChar (finCast s a * ((freq h i : ℕ) : ZMod s)))) *
      (((Real.sqrt s : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (finCast s a * ((freq h i' : ℕ) : ZMod s))) =
      (s : ℂ)⁻¹ * ZMod.stdAddChar (finCast s a *
        (((freq h i' : ℕ) : ZMod s) - ((freq h i : ℕ) : ZMod s))) := by
    intro a
    have e1 : ZMod.stdAddChar (finCast s a *
        (((freq h i' : ℕ) : ZMod s) - ((freq h i : ℕ) : ZMod s))) =
        ZMod.stdAddChar (-(finCast s a * ((freq h i : ℕ) : ZMod s))) *
          ZMod.stdAddChar (finCast s a * ((freq h i' : ℕ) : ZMod s)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [star_stdAddChar, e1, ← sqrt_inv_sq]
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum,
    sum_finCast (fun x => ZMod.stdAddChar (x * (((freq h i' : ℕ) : ZMod s) -
      ((freq h i : ℕ) : ZMod s)))), sum_stdAddChar_mul, Matrix.one_apply]
  by_cases hii : i = i'
  · subst hii
    simp [NeZero.ne s]
  · have hne : ((freq h i' : ℕ) : ZMod s) - ((freq h i : ℕ) : ZMod s) ≠ 0 := by
      intro h0
      exact hii (freq_cast_injective hs (sub_eq_zero.mp h0).symm)
    simp [hii, hne]

theorem dft_mul_conjTranspose (hs : s = 2 * h) : dft s h * (dft s h)ᴴ = 1 :=
  mul_eq_one_comm.mp (dft_conjTranspose_mul hs)

omit [NeZero s] in
theorem scalarTensor_mul (c d : Matrix (Fin s) (Fin s) ℂ) :
    scalarTensor (n := m) c * scalarTensor d = scalarTensor (c * d) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [scalarTensor, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, mul_ite,
    mul_zero, ite_mul, zero_mul]
  by_cases hkl : k = l
  · subst hkl
    simp
  · simp [hkl]

omit [NeZero s] in
theorem conjTranspose_scalarTensor (c : Matrix (Fin s) (Fin s) ℂ) :
    (scalarTensor (n := m) c)ᴴ = scalarTensor cᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l
  · subst hkl
    simp [scalarTensor]
  · simp [scalarTensor, hkl, Ne.symm hkl]

omit [NeZero s] in
theorem scalarTensor_one : scalarTensor (n := m) (1 : Matrix (Fin s) (Fin s) ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l <;> by_cases hij : i = j <;> simp [scalarTensor, Matrix.one_apply, hkl, hij]

variable (s h m) in
def fourierChange : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ := scalarTensor (dft s h)

theorem fourierChange_unitary (hs : s = 2 * h) :
    fourierChange s h m * (fourierChange s h m)ᴴ = 1 := by
  rw [fourierChange, conjTranspose_scalarTensor, scalarTensor_mul, dft_mul_conjTranspose hs,
    scalarTensor_one]

theorem fourierChange_unitary' (hs : s = 2 * h) :
    (fourierChange s h m)ᴴ * fourierChange s h m = 1 := by
  rw [fourierChange, conjTranspose_scalarTensor, scalarTensor_mul, dft_conjTranspose_mul hs,
    scalarTensor_one]

variable (s h m) in
def fourierPhase (i : Fin s) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal fun j => ZMod.stdAddChar (-(((j : ℕ) : ZMod s) * ((freq h i : ℕ) : ZMod s)))

variable (s h m) in
def fourierDiag : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ := blockDiag (fourierPhase s h m)

theorem fourierPhase_unitary (i : Fin s) :
    fourierPhase s h m i * (fourierPhase s h m i)ᴴ = 1 := by
  rw [fourierPhase, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact stdAddChar_mul_star _

theorem fourierPhase_unitary' (i : Fin s) :
    (fourierPhase s h m i)ᴴ * fourierPhase s h m i = 1 :=
  mul_eq_one_comm.mp (fourierPhase_unitary i)

theorem fourierDiag_unitary : fourierDiag s h m * (fourierDiag s h m)ᴴ = 1 :=
  blockDiag_unitary _ fourierPhase_unitary

theorem fourierDiag_unitary' : (fourierDiag s h m)ᴴ * fourierDiag s h m = 1 :=
  blockDiag_unitary' _ fourierPhase_unitary'

theorem hsSq_fourierPhase_sub (hs : s = 2 * h) (hm : 2 * s ≤ m) {k l : Fin s} (hkl : k ≠ l) :
    (m : ℝ) ≤ hsSq (fourierPhase s h m k - fourierPhase s h m l) := by
  set c : ZMod s := ((freq h l : ℕ) : ZMod s) - ((freq h k : ℕ) : ZMod s) with hc
  have hc0 : c ≠ 0 := fun h0 => hkl (freq_cast_injective hs (sub_eq_zero.mp h0)).symm
  have key := sum_norm_one_sub_pow_sq c hc0 m hm
  have e : hsSq (fourierPhase s h m k - fourierPhase s h m l) =
      ∑ j ∈ range m, ‖1 - ZMod.stdAddChar c ^ j‖ ^ 2 := by
    rw [hsSq, ← Fin.sum_univ_eq_sum_range (fun j => ‖1 - ZMod.stdAddChar c ^ j‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [fourierPhase, Matrix.sub_apply, diagonal_apply_eq]
      have hu := norm_stdAddChar (-(((j : ℕ) : ZMod s) * ((freq h l : ℕ) : ZMod s)))
      have e3 : ZMod.stdAddChar (-(((j : ℕ) : ZMod s) * ((freq h k : ℕ) : ZMod s))) =
          ZMod.stdAddChar (-(((j : ℕ) : ZMod s) * ((freq h l : ℕ) : ZMod s))) *
            ZMod.stdAddChar c ^ (j : ℕ) := by
        rw [← stdAddChar_natCast_mul, ← AddChar.map_add_eq_mul]
        congr 1
        rw [hc]
        ring
      rw [e3]
      have e4 : ∀ B w : ℂ, B * w - B = B * -(1 - w) := fun B w => by ring
      rw [e4, norm_mul, hu, one_mul, norm_neg]
    · intro l' _ hl'
      simp [fourierPhase, diagonal_apply_ne _ (Ne.symm hl')]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [e]
  exact key

end Transform

end

end B0174
