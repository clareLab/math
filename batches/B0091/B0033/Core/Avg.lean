module

public import B0033.Analysis.Cubic

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n N : ℕ} [NeZero N]

def avg (Y : ZMod N → Mat n) : Mat n := ((N : ℂ))⁻¹ • ∑ x, Y x

def avgR (y : ZMod N → ℝ) : ℝ := ((N : ℝ))⁻¹ * ∑ x, y x

def avg₂ (y : ZMod N → ZMod N → ℝ) : ℝ := ((N : ℝ))⁻¹ ^ 2 * ∑ x, ∑ x', y x x'

theorem natCast_pos_real : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))

theorem natCast_ne_zero_complex : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

theorem card_zmod : (Finset.univ : Finset (ZMod N)).card = N := by
  rw [Finset.card_univ, ZMod.card]

omit [NeZero N] in
theorem inv_natCast_complex : ((N : ℂ))⁻¹ = (((N : ℝ))⁻¹ : ℝ) := by
  push_cast
  rfl

theorem avg_add (Y Z : ZMod N → Mat n) : avg (fun x => Y x + Z x) = avg Y + avg Z := by
  simp only [avg]
  rw [Finset.sum_add_distrib, smul_add]

theorem avg_sub (Y Z : ZMod N → Mat n) : avg (fun x => Y x - Z x) = avg Y - avg Z := by
  simp only [avg]
  rw [Finset.sum_sub_distrib, smul_sub]

theorem avg_const (Y : Mat n) : avg (fun _ : ZMod N => Y) = Y := by
  simp only [avg]
  rw [Finset.sum_const, card_zmod, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ natCast_ne_zero_complex, one_smul]

theorem avg_shift (Y : ZMod N → Mat n) (a : ZMod N) : avg (fun x => Y (x + a)) = avg Y := by
  simp only [avg]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem avgR_sub (y z : ZMod N → ℝ) : avgR (fun x => y x - z x) = avgR y - avgR z := by
  simp only [avgR]
  rw [Finset.sum_sub_distrib, mul_sub]

theorem avgR_mul (c : ℝ) (y : ZMod N → ℝ) : avgR (fun x => c * y x) = c * avgR y := by
  simp only [avgR]
  rw [← Finset.mul_sum]
  ring

theorem avgR_div (c : ℝ) (y : ZMod N → ℝ) : avgR (fun x => y x / c) = avgR y / c := by
  simp only [avgR]
  rw [← Finset.sum_div]
  ring

theorem avgR_const (c : ℝ) : avgR (fun _ : ZMod N => c) = c := by
  simp only [avgR]
  rw [Finset.sum_const, card_zmod, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ natCast_pos_real.ne',
    one_mul]

theorem avgR_le {y z : ZMod N → ℝ} (h : ∀ x, y x ≤ z x) : avgR y ≤ avgR z := by
  simp only [avgR]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.mpr natCast_pos_real.le)

theorem avgR_le_const {y : ZMod N → ℝ} {c : ℝ} (h : ∀ x, y x ≤ c) : avgR y ≤ c :=
  (avgR_le h).trans (avgR_const c).le

theorem abs_avgR_le (y : ZMod N → ℝ) : |avgR y| ≤ avgR (fun x => |y x|) := by
  simp only [avgR]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr natCast_pos_real.le)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr natCast_pos_real.le)

omit [NeZero N] in
theorem coprime_two (hN : Odd N) : Nat.Coprime 2 N := Nat.coprime_two_left.mpr hN

theorem sum_two_mul {M : Type*} [AddCommMonoid M] (hN : Odd N) (y : ZMod N → M) :
    ∑ x, y (2 * x) = ∑ x, y x :=
  Fintype.sum_equiv (Units.mulLeft (ZMod.unitOfCoprime 2 (coprime_two hN))) _ y
    (fun x => by simp [ZMod.coe_unitOfCoprime])

theorem avgR_two_mul (hN : Odd N) (y : ZMod N → ℝ) : avgR (fun x => y (2 * x)) = avgR y := by
  simp only [avgR]
  rw [sum_two_mul hN y]

theorem trace_avg (Y : ZMod N → Mat n) :
    (trace (avg Y)).re = avgR (fun x => (trace (Y x)).re) := by
  simp only [avg, avgR]
  rw [trace_smul, trace_sum, smul_eq_mul, inv_natCast_complex, Complex.re_ofReal_mul,
    Complex.re_sum]

theorem ntr_avg (Y : ZMod N → Mat n) : ntr (avg Y) = avgR (fun x => ntr (Y x)) := by
  unfold ntr
  rw [trace_avg, avgR_div]

theorem abs_re_trace_avg_le (Y : ZMod N → Mat n) {c : ℝ} (h : ∀ x, |(trace (Y x)).re| ≤ c) :
    |(trace (avg Y)).re| ≤ c := by
  rw [trace_avg]
  exact (abs_avgR_le _).trans (avgR_le_const h)

theorem re_trace_avg_sq_le (Y : ZMod N → Mat n) :
    (trace ((avg Y)ᴴ * avg Y)).re ≤ avgR (fun x => (trace ((Y x)ᴴ * Y x)).re) := by
  have hN := natCast_pos_real (N := N)
  have e : (avg Y)ᴴ * avg Y = ((((N : ℝ))⁻¹ ^ 2 : ℝ) : ℂ) • ((∑ x, Y x)ᴴ * ∑ x, Y x) := by
    unfold avg
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_natCast_complex,
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  have hj := trace_sq_avg_le Y
  rw [ZMod.card] at hj
  rw [e, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [avgR]
  calc ((N : ℝ))⁻¹ ^ 2 * (trace ((∑ x, Y x)ᴴ * ∑ x, Y x)).re
      ≤ ((N : ℝ))⁻¹ ^ 2 * (N * ∑ x, (trace ((Y x)ᴴ * Y x)).re) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
    _ = ((N : ℝ))⁻¹ * ∑ x, (trace ((Y x)ᴴ * Y x)).re := by
        field_simp

theorem hs_eq (X : Mat n) : hs X = (trace (Xᴴ * X)).re / n := rfl

theorem hs_avg_le_avgR (Y : ZMod N → Mat n) : hs (avg Y) ≤ avgR (fun x => hs (Y x)) := by
  simp only [hs_eq]
  rw [avgR_div]
  exact div_le_div_of_nonneg_right (re_trace_avg_sq_le Y) (Nat.cast_nonneg n)

theorem hs_avg_le (Y : ZMod N → Mat n) {c : ℝ} (h : ∀ x, hs (Y x) ≤ c) : hs (avg Y) ≤ c :=
  (hs_avg_le_avgR Y).trans (avgR_le_const h)

omit [NeZero N] in
theorem hs_add_le (X Y : Mat n) : hs (X + Y) ≤ 2 * hs X + 2 * hs Y := by
  simp only [hs_eq]
  calc (trace ((X + Y)ᴴ * (X + Y))).re / n
      ≤ (2 * (trace (Xᴴ * X)).re + 2 * (trace (Yᴴ * Y)).re) / n :=
        div_le_div_of_nonneg_right (trace_sq_add_le X Y) (Nat.cast_nonneg n)
    _ = _ := by ring

omit [NeZero N] in
theorem hs_smul_real (c : ℝ) (X : Mat n) : hs ((c : ℂ) • X) = c ^ 2 * hs X := by
  simp only [hs_eq]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

omit [NeZero N] in
theorem hs_neg (X : Mat n) : hs (-X) = hs X := by
  simp only [hs_eq, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

omit [NeZero N] in
theorem ntr_smul_real (c : ℝ) (X : Mat n) : ntr ((c : ℂ) • X) = c * ntr X := by
  unfold ntr
  rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]

omit [NeZero N] in
theorem ntr_add (X Y : Mat n) : ntr (X + Y) = ntr X + ntr Y := by
  unfold ntr
  rw [trace_add, Complex.add_re, add_div]

omit [NeZero N] in
theorem ntr_sub (X Y : Mat n) : ntr (X - Y) = ntr X - ntr Y := by
  unfold ntr
  rw [trace_sub, Complex.sub_re, sub_div]

omit [NeZero N] in
theorem ntr_one (hn : 0 < n) : ntr (1 : Mat n) = 1 := by
  unfold ntr
  rw [trace_one, Fintype.card_fin]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [this]

omit [NeZero N] in
theorem ntr_le_of_le {X Y : Mat n} (h : X ≤ Y) : ntr X ≤ ntr Y := by
  unfold ntr
  have h0 := trace_re_nonneg (sub_nonneg.mpr h)
  rw [trace_sub, Complex.sub_re] at h0
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

end

end B0033
