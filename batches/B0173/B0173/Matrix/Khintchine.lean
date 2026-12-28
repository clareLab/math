module

public import B0173.Matrix.SpectralTrace

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

theorem pow_mul_pow_add_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r t : ℕ) :
    x ^ r * y ^ t + x ^ t * y ^ r ≤ x ^ (r + t) + y ^ (r + t) := by
  have h1 : 0 ≤ (x ^ r - y ^ r) * (x ^ t - y ^ t) := by
    rcases le_total x y with hxy | hxy
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hx hxy r))
        (sub_nonpos.2 (pow_le_pow_left₀ hx hxy t))
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy hxy r))
        (sub_nonneg.2 (pow_le_pow_left₀ hy hxy t))
  rw [pow_add, pow_add]
  nlinarith [h1]

theorem pow_mul_pow_add_le_of_even (x y : ℝ) {r t : ℕ} (h : Even (r + t)) :
    x ^ r * y ^ t + x ^ t * y ^ r ≤ x ^ (r + t) + y ^ (r + t) := by
  have hx : x ^ r * y ^ t ≤ |x| ^ r * |y| ^ t := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]
    exact le_abs_self _
  have hy : x ^ t * y ^ r ≤ |x| ^ t * |y| ^ r := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]
    exact le_abs_self _
  have h1 := pow_mul_pow_add_le_of_nonneg (abs_nonneg x) (abs_nonneg y) r t
  rw [h.pow_abs, h.pow_abs] at h1
  linarith

theorem succ_mul_mul_pow_le {X Z : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) (p : ℕ) :
    ((p : ℝ) + 1) * X * Z ^ p ≤ X ^ (p + 1) + p * Z ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hZ
    have h2 := pow_mul_pow_add_le_of_nonneg hX hZ 1 (p + 1)
    have e1 : 1 + (p + 1) = p + 1 + 1 := by ring
    rw [e1, pow_one, pow_one] at h2
    have h1' : ((p : ℝ) + 1) * X * Z ^ (p + 1) ≤ X ^ (p + 1) * Z + p * Z ^ (p + 1 + 1) :=
      calc ((p : ℝ) + 1) * X * Z ^ (p + 1) = (↑p + 1) * X * Z ^ p * Z := by ring
        _ ≤ (X ^ (p + 1) + ↑p * Z ^ (p + 1)) * Z := h1
        _ = X ^ (p + 1) * Z + p * Z ^ (p + 1 + 1) := by ring
    push_cast
    linarith [h1', h2]

theorem mul_pow_le_young {v x : ℝ} (hv : 0 ≤ v) (q : ℕ) :
    v * x ^ (2 * q) ≤ (2 * q + 1 : ℝ) ^ q / (q + 1) * v ^ (q + 1) +
      q / ((q + 1) * (2 * q + 1)) * x ^ (2 * q + 2) := by
  have hc : (0 : ℝ) < 2 * q + 1 := by positivity
  have hq : (0 : ℝ) < q + 1 := by positivity
  have h := succ_mul_mul_pow_le (mul_nonneg hc.le hv) (sq_nonneg x) q
  have key : ((q : ℝ) + 1) * (2 * q + 1) * (v * x ^ (2 * q)) ≤
      (2 * q + 1 : ℝ) ^ (q + 1) * v ^ (q + 1) + q * x ^ (2 * q + 2) :=
    calc ((q : ℝ) + 1) * (2 * q + 1) * (v * x ^ (2 * q)) =
          ((q : ℝ) + 1) * ((2 * q + 1) * v) * (x ^ 2) ^ q := by rw [← pow_mul]; ring
      _ ≤ ((2 * q + 1) * v) ^ (q + 1) + q * (x ^ 2) ^ (q + 1) := h
      _ = (2 * q + 1 : ℝ) ^ (q + 1) * v ^ (q + 1) + q * x ^ (2 * q + 2) := by
          rw [mul_pow, ← pow_mul]
          ring
  have hD : 0 < ((q : ℝ) + 1) * (2 * q + 1) := by positivity
  have hq' : (q : ℝ) + 1 ≠ 0 := hq.ne'
  have hc' : (2 : ℝ) * q + 1 ≠ 0 := hc.ne'
  have e3 : (2 * q + 1 : ℝ) ^ q / (q + 1) * v ^ (q + 1) +
      q / ((q + 1) * (2 * q + 1)) * x ^ (2 * q + 2) =
      ((2 * q + 1 : ℝ) ^ (q + 1) * v ^ (q + 1) + q * x ^ (2 * q + 2)) /
        (((q : ℝ) + 1) * (2 * q + 1)) := by
    field_simp
    ring
  rw [e3, le_div_iff₀ hD]
  calc v * x ^ (2 * q) * (((q : ℝ) + 1) * (2 * q + 1)) =
        ((q : ℝ) + 1) * (2 * q + 1) * (v * x ^ (2 * q)) := by ring
    _ ≤ _ := key

variable {m : Type} [Fintype m] [DecidableEq m]
variable {F : Type} [Fintype F] [DecidableEq F]

def signValue (b : Bool) : ℝ := if b then 1 else -1

theorem signValue_true : signValue true = 1 := rfl

theorem signValue_false : signValue false = -1 := rfl

def signedSum (Y : F → Matrix m m ℂ) (σ : F → Bool) : Matrix m m ℂ :=
  ∑ e, ((signValue (σ e) : ℝ) : ℂ) • Y e

def flipAt (e : F) (σ : F → Bool) : F → Bool := Function.update σ e (!σ e)

omit [Fintype F] in
theorem flipAt_involutive (e : F) : Function.Involutive (flipAt e) := by
  intro σ
  funext f
  by_cases hf : f = e
  · subst hf
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne hf]

def complementSum (Y : F → Matrix m m ℂ) (e : F) (σ : F → Bool) : Matrix m m ℂ :=
  ∑ f ∈ univ.erase e, ((signValue (σ f) : ℝ) : ℂ) • Y f

omit [Fintype m] [DecidableEq m] in
theorem signedSum_eq (Y : F → Matrix m m ℂ) (e : F) (σ : F → Bool) :
    signedSum Y σ = complementSum Y e σ + ((signValue (σ e) : ℝ) : ℂ) • Y e := by
  rw [signedSum, complementSum, ← add_sum_erase univ _ (mem_univ e), add_comm]

omit [Fintype m] [DecidableEq m] in
theorem complementSum_flipAt (Y : F → Matrix m m ℂ) (e : F) (σ : F → Bool) :
    complementSum Y e (flipAt e σ) = complementSum Y e σ := by
  refine sum_congr rfl fun f hf => ?_
  rw [flipAt, Function.update_of_ne (ne_of_mem_erase hf)]

omit [Fintype m] [DecidableEq m] in
theorem signedSum_of_true (Y : F → Matrix m m ℂ) {e : F} {σ : F → Bool} (h : σ e = true) :
    signedSum Y σ = complementSum Y e σ + Y e := by
  rw [signedSum_eq Y e σ, h, signValue_true, Complex.ofReal_one, one_smul]

omit [Fintype m] [DecidableEq m] in
theorem signedSum_of_false (Y : F → Matrix m m ℂ) {e : F} {σ : F → Bool} (h : σ e = false) :
    signedSum Y σ = complementSum Y e σ - Y e := by
  rw [signedSum_eq Y e σ, h, signValue_false, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
    one_smul, ← sub_eq_add_neg]

omit [Fintype F] in
theorem flipAt_apply_self (e : F) (σ : F → Bool) : flipAt e σ e = !σ e := by
  simp [flipAt]

omit [Fintype m] [DecidableEq m] in
theorem sum_sign_mul_eq (Y : F → Matrix m m ℂ) (e : F) (G : Matrix m m ℂ → ℝ) :
    2 * ∑ σ : F → Bool, signValue (σ e) * G (signedSum Y σ) =
      ∑ σ : F → Bool, (G (complementSum Y e σ + Y e) - G (complementSum Y e σ - Y e)) := by
  set fl := (flipAt_involutive e).toPerm _
  have h1 : ∑ σ : F → Bool, signValue (σ e) * G (signedSum Y σ) =
      ∑ σ : F → Bool, signValue (fl σ e) * G (signedSum Y (fl σ)) :=
    (Equiv.sum_comp fl (fun σ => signValue (σ e) * G (signedSum Y σ))).symm
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hfl : fl σ = flipAt e σ := rfl
  rw [hfl]
  cases hσ : σ e
  · have h2 : flipAt e σ e = true := by rw [flipAt_apply_self, hσ]; rfl
    rw [signedSum_of_false Y hσ, signedSum_of_true Y h2, complementSum_flipAt, h2,
      signValue_true, signValue_false]
    ring
  · have h2 : flipAt e σ e = false := by rw [flipAt_apply_self, hσ]; rfl
    rw [signedSum_of_true Y hσ, signedSum_of_false Y h2, complementSum_flipAt, h2,
      signValue_true, signValue_false]
    ring

omit [Fintype m] [DecidableEq m] in
theorem sum_add_eq_two_mul (Y : F → Matrix m m ℂ) (e : F) (G : Matrix m m ℂ → ℝ) :
    ∑ σ : F → Bool, (G (complementSum Y e σ + Y e) + G (complementSum Y e σ - Y e)) =
      2 * ∑ σ : F → Bool, G (signedSum Y σ) := by
  set fl := (flipAt_involutive e).toPerm _
  have h1 : ∑ σ : F → Bool, G (signedSum Y σ) = ∑ σ : F → Bool, G (signedSum Y (fl σ)) :=
    (Equiv.sum_comp fl (fun σ => G (signedSum Y σ))).symm
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hfl : fl σ = flipAt e σ := rfl
  rw [hfl]
  cases hσ : σ e
  · have h2 : flipAt e σ e = true := by rw [flipAt_apply_self, hσ]; rfl
    rw [signedSum_of_false Y hσ, signedSum_of_true Y h2, complementSum_flipAt]
    ring
  · have h2 : flipAt e σ e = false := by rw [flipAt_apply_self, hσ]; rfl
    rw [signedSum_of_true Y hσ, signedSum_of_false Y h2, complementSum_flipAt]

theorem pow_sub_pow_eq_sum (A B : Matrix m m ℂ) (q : ℕ) :
    A ^ q - B ^ q = ∑ r ∈ range q, A ^ r * (A - B) * B ^ (q - 1 - r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    have h1 : ∑ r ∈ range q, A ^ r * (A - B) * B ^ (q + 1 - 1 - r) =
        (∑ r ∈ range q, A ^ r * (A - B) * B ^ (q - 1 - r)) * B := by
      rw [sum_mul]
      refine sum_congr rfl fun r hr => ?_
      have hr' : q + 1 - 1 - r = q - 1 - r + 1 := by
        have := mem_range.1 hr
        omega
      rw [hr', pow_succ]
      simp only [mul_assoc]
    rw [h1, ← ih, show q + 1 - 1 - q = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]
    noncomm_ring


omit [Fintype m] [DecidableEq m] [DecidableEq F] in
theorem isHermitian_signedSum {Y : F → Matrix m m ℂ} (hY : ∀ e, (Y e).IsHermitian)
    (σ : F → Bool) : (signedSum Y σ).IsHermitian := by
  show (signedSum Y σ)ᴴ = signedSum Y σ
  unfold signedSum
  rw [conjTranspose_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [conjTranspose_smul, (hY e).eq, Complex.star_def, Complex.conj_ofReal]

omit [Fintype m] [DecidableEq m] in
theorem isHermitian_complementSum {Y : F → Matrix m m ℂ} (hY : ∀ e, (Y e).IsHermitian)
    (e : F) (σ : F → Bool) : (complementSum Y e σ).IsHermitian := by
  show (complementSum Y e σ)ᴴ = complementSum Y e σ
  unfold complementSum
  rw [conjTranspose_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [conjTranspose_smul, (hY f).eq, Complex.star_def, Complex.conj_ofReal]

theorem sum_range_trace_le {A B Y : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hY : Y.IsHermitian) {s : ℕ} (hs : Even s) :
    2 * ∑ r ∈ range (s + 1), (trace (Y * A ^ r * Y * B ^ (s - r))).re ≤
      (s + 1) * ((trace (Y * Y * A ^ s)).re + (trace (Y * Y * B ^ s)).re) := by
  have e1 : (trace (Y * Y * A ^ s)).re = (trace (Y * A ^ s * Y * B ^ 0)).re := by
    rw [pow_zero, mul_one, trace_mul_cycle Y (A ^ s) Y]
  have e2 : (trace (Y * Y * B ^ s)).re = (trace (Y * A ^ 0 * Y * B ^ s)).re := by
    rw [pow_zero, mul_one]
  rw [e1, e2, two_mul]
  nth_rewrite 2 [← sum_range_reflect]
  rw [← sum_add_distrib]
  have h : ∀ r ∈ range (s + 1), (trace (Y * A ^ r * Y * B ^ (s - r))).re +
      (trace (Y * A ^ (s + 1 - 1 - r) * Y * B ^ (s - (s + 1 - 1 - r)))).re ≤
      (trace (Y * A ^ s * Y * B ^ 0)).re + (trace (Y * A ^ 0 * Y * B ^ s)).re := by
    intro r hr
    have hr' : r ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have e3 : s + 1 - 1 - r = s - r := by omega
    have e4 : s - (s - r) = r := by omega
    rw [e3, e4]
    simp only [trace_mul_pow_mul_pow_re hA hB hY, ← sum_add_distrib]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    have hW := spectralOverlap_nonneg hA hB Y k l
    have hsc := pow_mul_pow_add_le_of_even (hA.eigenvalues k) (hB.eigenvalues l)
      (r := r) (t := s - r) (by rw [Nat.add_sub_cancel' hr']; exact hs)
    rw [Nat.add_sub_cancel' hr'] at hsc
    rw [pow_zero, pow_zero]
    nlinarith [mul_le_mul_of_nonneg_left hsc hW]
  calc ∑ r ∈ range (s + 1), ((trace (Y * A ^ r * Y * B ^ (s - r))).re +
        (trace (Y * A ^ (s + 1 - 1 - r) * Y * B ^ (s - (s + 1 - 1 - r)))).re)
      ≤ ∑ r ∈ range (s + 1), ((trace (Y * A ^ s * Y * B ^ 0)).re +
        (trace (Y * A ^ 0 * Y * B ^ s)).re) := sum_le_sum h
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

omit [DecidableEq F] in
theorem trace_signedSum_pow_succ (Y : F → Matrix m m ℂ) (σ : F → Bool) (q : ℕ) :
    (trace (signedSum Y σ ^ (q + 1))).re =
      ∑ e, signValue (σ e) * (trace (Y e * signedSum Y σ ^ q)).re := by
  rw [pow_succ', signedSum, sum_mul, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem sum_sign_trace_le {Y : F → Matrix m m ℂ} (hY : ∀ e, (Y e).IsHermitian) (e : F)
    (q : ℕ) :
    ∑ σ : F → Bool, signValue (σ e) * (trace (Y e * signedSum Y σ ^ (2 * q + 1))).re ≤
      (2 * q + 1) * ∑ σ : F → Bool, (trace (Y e * Y e * signedSum Y σ ^ (2 * q))).re := by
  have h1 := sum_sign_mul_eq Y e fun X => (trace (Y e * X ^ (2 * q + 1))).re
  have h2 := sum_add_eq_two_mul Y e fun X => (trace (Y e * Y e * X ^ (2 * q))).re
  have h3 : ∀ σ : F → Bool,
      (trace (Y e * (complementSum Y e σ + Y e) ^ (2 * q + 1))).re -
        (trace (Y e * (complementSum Y e σ - Y e) ^ (2 * q + 1))).re ≤
      (2 * q + 1) * ((trace (Y e * Y e * (complementSum Y e σ + Y e) ^ (2 * q))).re +
        (trace (Y e * Y e * (complementSum Y e σ - Y e) ^ (2 * q))).re) := by
    intro σ
    set A := complementSum Y e σ + Y e
    set B := complementSum Y e σ - Y e
    have hA : A.IsHermitian := (isHermitian_complementSum hY e σ).add (hY e)
    have hB : B.IsHermitian := (isHermitian_complementSum hY e σ).sub (hY e)
    have hAB : A - B = (2 : ℂ) • Y e := by
      simp only [A, B]
      rw [two_smul]
      abel
    have e1 : (trace (Y e * A ^ (2 * q + 1))).re - (trace (Y e * B ^ (2 * q + 1))).re =
        2 * ∑ r ∈ range (2 * q + 1), (trace (Y e * A ^ r * Y e * B ^ (2 * q - r))).re := by
      rw [← Complex.sub_re, ← trace_sub, ← mul_sub, pow_sub_pow_eq_sum, hAB, mul_sum,
        trace_sum, Complex.re_sum, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [show 2 * q + 1 - 1 - r = 2 * q - r by omega]
      rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      simp only [mul_assoc]
    rw [e1]
    have h4 := sum_range_trace_le hA hB (hY e) (s := 2 * q) (even_two_mul q)
    push_cast at h4
    linarith
  have h5 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (F → Bool))) => h3 σ
  rw [← mul_sum, h2] at h5
  linarith

theorem trace_mul_pow_le_young {V X : Matrix m m ℂ} (hV : V.PosSemidef) (hX : X.IsHermitian)
    (q : ℕ) :
    (trace (V * X ^ (2 * q))).re ≤ (2 * q + 1 : ℝ) ^ q / (q + 1) * (trace (V ^ (q + 1))).re +
      q / ((q + 1) * (2 * q + 1)) * (trace (X ^ (2 * q + 2))).re := by
  have h1 := trace_mul_pow_mul_pow_re hV.1 hX isHermitian_one 1 (2 * q)
  have h2 := trace_mul_pow_mul_pow_re hV.1 hX isHermitian_one (q + 1) 0
  have h3 := trace_mul_pow_mul_pow_re hV.1 hX isHermitian_one 0 (2 * q + 2)
  simp only [one_mul, mul_one, pow_one, pow_zero] at h1 h2 h3
  rw [h1, h2, h3, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  have hW := spectralOverlap_nonneg hV.1 hX 1 k l
  have hsc := mul_pow_le_young (x := hX.eigenvalues l) (hV.eigenvalues_nonneg k) q
  have := mul_le_mul_of_nonneg_left hsc hW
  nlinarith [this]


theorem khintchine {Y : F → Matrix m m ℂ} (hY : ∀ e, (Y e).IsHermitian) (q : ℕ) :
    ∑ σ : F → Bool, (trace (signedSum Y σ ^ (2 * q + 2))).re ≤
      (2 * q + 1 : ℝ) ^ (q + 1) * Fintype.card (F → Bool) *
        (trace ((∑ e, Y e * Y e) ^ (q + 1))).re := by
  set V := ∑ e, Y e * Y e with hVdef
  have hV : V.PosSemidef := posSemidef_sum _ fun e _ => by
    have := posSemidef_conjTranspose_mul_self (Y e)
    rwa [(hY e).eq] at this
  have e1 : ∀ σ, (trace (signedSum Y σ ^ (2 * q + 2))).re =
      ∑ e, signValue (σ e) * (trace (Y e * signedSum Y σ ^ (2 * q + 1))).re :=
    fun σ => trace_signedSum_pow_succ Y σ (2 * q + 1)
  have e2 : ∀ σ : F → Bool, (trace (V * signedSum Y σ ^ (2 * q))).re =
      ∑ e, (trace (Y e * Y e * signedSum Y σ ^ (2 * q))).re := by
    intro σ
    rw [hVdef, sum_mul, trace_sum, Complex.re_sum]
  have hstep : ∑ σ : F → Bool, (trace (signedSum Y σ ^ (2 * q + 2))).re ≤
      (2 * q + 1) * ∑ σ : F → Bool, (trace (V * signedSum Y σ ^ (2 * q))).re :=
    calc ∑ σ : F → Bool, (trace (signedSum Y σ ^ (2 * q + 2))).re
        = ∑ σ : F → Bool, ∑ e,
            signValue (σ e) * (trace (Y e * signedSum Y σ ^ (2 * q + 1))).re :=
          sum_congr rfl fun σ _ => e1 σ
      _ = ∑ e, ∑ σ : F → Bool,
            signValue (σ e) * (trace (Y e * signedSum Y σ ^ (2 * q + 1))).re := sum_comm
      _ ≤ ∑ e, (2 * q + 1) * ∑ σ : F → Bool,
            (trace (Y e * Y e * signedSum Y σ ^ (2 * q))).re :=
          sum_le_sum fun e _ => sum_sign_trace_le hY e q
      _ = (2 * q + 1) * ∑ σ : F → Bool, (trace (V * signedSum Y σ ^ (2 * q))).re := by
          rw [← mul_sum, sum_comm]
          congr 1
          exact sum_congr rfl fun σ _ => (e2 σ).symm
  have hyoung : ∑ σ : F → Bool, (trace (V * signedSum Y σ ^ (2 * q))).re ≤
      (2 * q + 1 : ℝ) ^ q / (q + 1) * (Fintype.card (F → Bool) * (trace (V ^ (q + 1))).re) +
        q / ((q + 1) * (2 * q + 1)) *
          ∑ σ : F → Bool, (trace (signedSum Y σ ^ (2 * q + 2))).re := by
    have h := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (F → Bool))) =>
      trace_mul_pow_le_young hV (isHermitian_signedSum hY σ) q
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
    exact h
  set E := ∑ σ : F → Bool, (trace (signedSum Y σ ^ (2 * q + 2))).re with hE
  set N := (Fintype.card (F → Bool) : ℝ) with hN
  set T := (trace (V ^ (q + 1))).re with hT
  have hc : (0 : ℝ) < 2 * q + 1 := by positivity
  have hq : (0 : ℝ) < q + 1 := by positivity
  have hc' : (2 : ℝ) * q + 1 ≠ 0 := hc.ne'
  have hq' : (q : ℝ) + 1 ≠ 0 := hq.ne'
  have h3 := hstep.trans (mul_le_mul_of_nonneg_left hyoung hc.le)
  have e3 : (2 * (q : ℝ) + 1) * ((2 * q + 1 : ℝ) ^ q / (q + 1) * (N * T) +
      q / ((q + 1) * (2 * q + 1)) * E) =
      (2 * q + 1 : ℝ) ^ (q + 1) / (q + 1) * (N * T) + q / (q + 1) * E := by
    field_simp
    ring
  rw [e3] at h3
  have e4 : E / (q + 1) = E - q / (q + 1) * E := by
    field_simp
    ring
  have h4 : E / (q + 1) ≤ (2 * q + 1 : ℝ) ^ (q + 1) / (q + 1) * (N * T) := by
    rw [e4]
    linarith
  rw [div_le_iff₀ hq] at h4
  have e5 : (2 * q + 1 : ℝ) ^ (q + 1) / (q + 1) * (N * T) * (q + 1) =
      (2 * q + 1 : ℝ) ^ (q + 1) * (N * T) := by
    field_simp
  rw [e5] at h4
  linarith

end

end B0173
