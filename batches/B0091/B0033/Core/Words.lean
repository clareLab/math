module

public import B0033.Analysis.Cubic

@[expose] public section

namespace B0033

open Matrix

noncomputable section

variable {m : Type*} [Fintype m] [DecidableEq m]

def pairQ (a b c : Matrix m m ℂ) : Matrix m m ℂ := a * b + a * c + b * a + b * c + c * a + c * b

def pairP (a b c : Matrix m m ℂ) : ℂ := trace (a * b) + trace (a * c) + trace (b * c)

def tripT (a b c : Matrix m m ℂ) : ℂ := trace (a * b * c) + trace (a * c * b)

omit [DecidableEq m] in
theorem sq_sum3 {a b c : Matrix m m ℂ} (ha : a * a = a) (hb : b * b = b) (hc : c * c = c) :
    (a + b + c) * (a + b + c) = a + b + c + pairQ a b c := by
  unfold pairQ
  simp only [Matrix.add_mul, Matrix.mul_add, ha, hb, hc]
  abel

omit [DecidableEq m] in
theorem trace_pairQ (a b c : Matrix m m ℂ) : trace (pairQ a b c) = 2 * pairP a b c := by
  unfold pairQ pairP
  simp only [trace_add]
  rw [trace_mul_comm b a, trace_mul_comm c a, trace_mul_comm c b]
  ring

omit [DecidableEq m] in
theorem trace_sum3_mul_pairQ {a b c : Matrix m m ℂ} (ha : a * a = a) (hb : b * b = b)
    (hc : c * c = c) :
    trace ((a + b + c) * pairQ a b c) = 4 * pairP a b c + 3 * tripT a b c := by
  unfold pairQ pairP tripT
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add]
  have t1 : trace (a * (a * b)) = trace (a * b) := by rw [← Matrix.mul_assoc, ha]
  have t2 : trace (a * (a * c)) = trace (a * c) := by rw [← Matrix.mul_assoc, ha]
  have t3 : trace (a * (b * a)) = trace (a * b) := by
    rw [trace_mul_comm, Matrix.mul_assoc, ha, trace_mul_comm]
  have t4 : trace (a * (b * c)) = trace (a * b * c) := by rw [Matrix.mul_assoc]
  have t5 : trace (a * (c * a)) = trace (a * c) := by
    rw [trace_mul_comm, Matrix.mul_assoc, ha, trace_mul_comm]
  have t6 : trace (a * (c * b)) = trace (a * c * b) := by rw [Matrix.mul_assoc]
  have t7 : trace (b * (a * b)) = trace (a * b) := by
    rw [trace_mul_comm, Matrix.mul_assoc, hb]
  have t8 : trace (b * (a * c)) = trace (a * c * b) := by rw [trace_mul_comm]
  have t9 : trace (b * (b * a)) = trace (a * b) := by
    rw [← Matrix.mul_assoc, hb, trace_mul_comm]
  have t10 : trace (b * (b * c)) = trace (b * c) := by rw [← Matrix.mul_assoc, hb]
  have t11 : trace (b * (c * a)) = trace (a * b * c) := by
    rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
  have t12 : trace (b * (c * b)) = trace (b * c) := by
    rw [trace_mul_comm, Matrix.mul_assoc, hb, trace_mul_comm]
  have t13 : trace (c * (a * b)) = trace (a * b * c) := by rw [trace_mul_comm]
  have t14 : trace (c * (a * c)) = trace (a * c) := by
    rw [trace_mul_comm, Matrix.mul_assoc, hc]
  have t15 : trace (c * (b * a)) = trace (a * c * b) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have t16 : trace (c * (b * c)) = trace (b * c) := by
    rw [trace_mul_comm, Matrix.mul_assoc, hc]
  have t17 : trace (c * (c * a)) = trace (a * c) := by
    rw [← Matrix.mul_assoc, hc, trace_mul_comm]
  have t18 : trace (c * (c * b)) = trace (b * c) := by
    rw [← Matrix.mul_assoc, hc, trace_mul_comm]
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18]
  ring

theorem trace_sub_one_sq {a b c : Matrix m m ℂ} (ha : a * a = a) (hb : b * b = b)
    (hc : c * c = c) :
    trace ((a + b + c - 1) * (a + b + c - 1)) =
      Fintype.card m - trace (a + b + c) + 2 * pairP a b c := by
  have e : ∀ S : Matrix m m ℂ, (S - 1) * (S - 1) = S * S - S - S + 1 := fun _ => by
    noncomm_ring
  rw [e, sq_sum3 ha hb hc, trace_add, trace_sub, trace_sub, trace_add, trace_pairQ, trace_one]
  ring

theorem trace_cubic {a b c : Matrix m m ℂ} (ha : a * a = a) (hb : b * b = b) (hc : c * c = c) :
    trace ((1 + 1 + 1 - (a + b + c)) * ((a + b + c - 1) * (a + b + c - 1))) =
      3 * Fintype.card m - 3 * trace (a + b + c) + 4 * pairP a b c - 3 * tripT a b c := by
  have hS := sq_sum3 ha hb hc
  have e : ∀ S : Matrix m m ℂ, (1 + 1 + 1 - S) * ((S - 1) * (S - 1)) =
      (1 + 1 + 1) - 7 • S + 5 • (S * S) - S * (S * S) := fun _ => by noncomm_ring
  rw [e, hS, Matrix.mul_add, hS]
  simp only [trace_sub, trace_add, trace_smul, trace_one]
  rw [trace_sum3_mul_pairQ ha hb hc, trace_pairQ]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem refl_sq {a : Matrix m m ℂ} (ha : a * a = a) : (a + a - 1) * (a + a - 1) = 1 := by
  have e : (a + a - 1) * (a + a - 1) = (a * a + a * a + a * a + a * a) - (a + a + a + a) + 1 := by
    noncomm_ring
  rw [e, ha]
  abel

omit [Fintype m] in
theorem refl_conjTranspose {a : Matrix m m ℂ} (ha : aᴴ = a) : (a + a - 1)ᴴ = a + a - 1 := by
  rw [conjTranspose_sub, conjTranspose_add, conjTranspose_one, ha]

theorem trace_refl_dist {a b c : Matrix m m ℂ} (ha : a * a = a) (hb : b * b = b)
    (hc : c * c = c) (hah : aᴴ = a) (hbh : bᴴ = b) (hch : cᴴ = c) :
    trace (((a + a - 1) * (b + b - 1) - (c + c - 1))ᴴ * ((a + a - 1) * (b + b - 1) - (c + c - 1)))
      = 4 * Fintype.card m - 4 * trace (a + b + c) + 8 * pairP a b c - 8 * tripT a b c := by
  rw [conjTranspose_sub, conjTranspose_mul, refl_conjTranspose hah, refl_conjTranspose hbh,
    refl_conjTranspose hch]
  have e : ∀ Ra Rb Rc : Matrix m m ℂ, (Rb * Ra - Rc) * (Ra * Rb - Rc) =
      Rb * (Ra * Ra) * Rb - Rb * Ra * Rc - Rc * Ra * Rb + Rc * Rc := fun _ _ _ => by
    noncomm_ring
  rw [e, refl_sq ha, Matrix.mul_one, refl_sq hb, refl_sq hc]
  have e1 : (b + b - 1) * (a + a - 1) * (c + c - 1) = 8 • (b * a * c) - 4 • (b * a) -
      4 • (b * c) - 4 • (a * c) + 2 • (a + b + c) - 1 := by noncomm_ring
  have e2 : (c + c - 1) * (a + a - 1) * (b + b - 1) = 8 • (c * a * b) - 4 • (c * a) -
      4 • (c * b) - 4 • (a * b) + 2 • (a + b + c) - 1 := by noncomm_ring
  rw [e1, e2]
  have c1 : trace (b * a * c) = trace (a * c * b) := by
    rw [trace_mul_cycle, trace_mul_cycle]
  have c2 : trace (c * a * b) = trace (a * b * c) := by
    rw [trace_mul_cycle, trace_mul_cycle]
  simp only [trace_sub, trace_add, trace_smul, trace_one]
  rw [c1, c2, trace_mul_comm b a, trace_mul_comm c a, trace_mul_comm c b]
  unfold pairP tripT
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem one_sub_mul_f0_third (S : Matrix m m ℂ) :
    (1 - (3 : ℂ)⁻¹ • S) * f0 ((3 : ℂ)⁻¹ • S) =
      (12 : ℂ)⁻¹ • ((1 + 1 + 1 - S) * ((S - 1) * (S - 1))) := by
  have h3 : (3 : ℂ) • ((3 : ℂ)⁻¹ • S) = S := by
    rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have h1 : (1 : Matrix m m ℂ) - (3 : ℂ)⁻¹ • S = (3 : ℂ)⁻¹ • (1 + 1 + 1 - S) := by module
  unfold f0
  rw [h3, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  norm_num

theorem f0_third (S : Matrix m m ℂ) :
    f0 ((3 : ℂ)⁻¹ • S) = (4 : ℂ)⁻¹ • ((S - 1) * (S - 1)) := by
  have h3 : (3 : ℂ) • ((3 : ℂ)⁻¹ • S) = S := by
    rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  unfold f0
  rw [h3]

end

end B0033
