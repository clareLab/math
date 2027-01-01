module

public import B0206.Banach.LpNorm
public import B0206.Defs.Banach
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace B0206.Banach

open Finset Matrix

theorem sgn_true : sgn true = 1 := by simp [sgn]

theorem sgn_false : sgn false = -1 := by simp [sgn]

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem card_signs (n : ℕ) : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp

theorem sum_sgn_mul_sgn (n : ℕ) (i j : Fin n) :
    ∑ ω : Fin n → Bool, sgn (ω i) * sgn (ω j) = if i = j then (2 : ℝ) ^ n else 0 := by
  split_ifs with h
  · subst h
    simp only [sgn_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_signs n
  · let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun ω => Function.update ω i (!ω i)
        invFun := fun ω => Function.update ω i (!ω i)
        left_inv := fun ω => by simp
        right_inv := fun ω => by simp }
    have key : ∑ ω : Fin n → Bool, sgn (ω i) * sgn (ω j) =
        -∑ ω : Fin n → Bool, sgn (ω i) * sgn (ω j) := by
      conv_lhs => rw [← e.sum_comp]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (Ne.symm h),
        sgn_not]
      ring
    linarith

theorem sum_sq_rademacher (n : ℕ) (α : Fin n → ℝ) :
    ∑ ω : Fin n → Bool, (∑ i, sgn (ω i) * α i) ^ 2 = 2 ^ n * ∑ i, α i ^ 2 := by
  calc ∑ ω : Fin n → Bool, (∑ i, sgn (ω i) * α i) ^ 2
      = ∑ ω : Fin n → Bool, ∑ i, ∑ j, α i * α j * (sgn (ω i) * sgn (ω j)) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, α i * α j * ∑ ω : Fin n → Bool, sgn (ω i) * sgn (ω j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ = 2 ^ n * ∑ i, α i ^ 2 := by
        simp only [sum_sgn_mul_sgn, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_signs_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ω, f ω = ∑ ω : Fin n → Bool, (f (Fin.cons true ω) + f (Fin.cons false ω)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

theorem sum_pow_four_rademacher_le (n : ℕ) (α : Fin n → ℝ) :
    ∑ ω : Fin n → Bool, (∑ i, sgn (ω i) * α i) ^ 4 ≤ 3 * 2 ^ n * (∑ i, α i ^ 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : ∀ (b : Bool) (ω : Fin n → Bool),
        ∑ i, sgn ((Fin.cons b ω : Fin (n + 1) → Bool) i) * α i =
          sgn b * α 0 + ∑ i, sgn (ω i) * α i.succ := by
      intro b ω
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [sum_signs_succ]
    simp only [hsum, sgn_true, sgn_false]
    have h2 := sum_sq_rademacher n (fun i => α i.succ)
    have h4 := ih (fun i => α i.succ)
    have hA : ∑ i, α i ^ 2 = α 0 ^ 2 + ∑ i : Fin n, α i.succ ^ 2 := Fin.sum_univ_succ _
    rw [hA]
    have hL : ∑ ω : Fin n → Bool, ((1 * α 0 + ∑ i, sgn (ω i) * α i.succ) ^ 4 +
        (-1 * α 0 + ∑ i, sgn (ω i) * α i.succ) ^ 4) =
        ∑ _ω : Fin n → Bool, 2 * α 0 ^ 4 +
          12 * α 0 ^ 2 * ∑ ω : Fin n → Bool, (∑ i, sgn (ω i) * α i.succ) ^ 2 +
          2 * ∑ ω : Fin n → Bool, (∑ i, sgn (ω i) * α i.succ) ^ 4 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hL, h2]
    have hc : ∑ _ω : Fin n → Bool, 2 * α 0 ^ 4 = 2 ^ n * (2 * α 0 ^ 4) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signs]
    rw [hc, pow_succ (2 : ℝ) n]
    have h0 : 0 ≤ 2 ^ n * α 0 ^ 4 := by positivity
    have e : 3 * (2 ^ n * 2) * (α 0 ^ 2 + ∑ i : Fin n, α i.succ ^ 2) ^ 2 =
        2 ^ n * (2 * α 0 ^ 4) + 12 * α 0 ^ 2 * (2 ^ n * ∑ i : Fin n, α i.succ ^ 2) +
        2 * (3 * 2 ^ n * (∑ i : Fin n, α i.succ ^ 2) ^ 2) + 4 * (2 ^ n * α 0 ^ 4) := by ring
    rw [e]
    linarith [h4, h0]

noncomputable def signEquiv (n : ℕ) : Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool) :=
  (Fintype.equivFin (Fin n → Bool)).symm

noncomputable def rademacherMatrix (n : ℕ) (q : ℝ) :
    Matrix (Fin (Fintype.card (Fin n → Bool))) (Fin n) ℝ :=
  fun k i => sgn (signEquiv n k i) / q

theorem rademacherMatrix_mulVec (n : ℕ) (q : ℝ) (α : Fin n → ℝ) (k) :
    (rademacherMatrix n q *ᵥ α) k = (∑ i, sgn (signEquiv n k i) * α i) / q := by
  simp only [Matrix.mulVec, dotProduct, rademacherMatrix, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rademacherMatrix_smul_sum {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ)
    (q : ℝ) (z : Fin n → Z) (k) :
    ∑ i, rademacherMatrix n q k i • z i = q⁻¹ • ∑ i, sgn (signEquiv n k i) • z i := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rademacherMatrix, smul_smul, div_eq_inv_mul]

theorem lpNormFin_two_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    lpNormFin 2 v = Real.sqrt (∑ i, v i ^ 2) := by
  rw [lpNormFin, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_two, sq_abs]

theorem lpNormFin_four_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    lpNormFin 4 v = (∑ i, v i ^ 4) ^ (1 / 4 : ℝ) := by
  rw [lpNormFin]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact Even.pow_abs ⟨2, rfl⟩ _

theorem sum_signEquiv_sq (n : ℕ) (α : Fin n → ℝ) (p : ℕ) :
    ∑ k, (∑ i, sgn (signEquiv n k i) * α i) ^ p =
      ∑ ω : Fin n → Bool, (∑ i, sgn (ω i) * α i) ^ p :=
  Equiv.sum_comp (signEquiv n) (fun ω => (∑ i, sgn (ω i) * α i) ^ p)

theorem matrixNormLE_rademacher_two (n : ℕ) {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    MatrixNormLE a 2 (rademacherMatrix n (Real.sqrt (2 ^ n))) 1 := by
  intro α
  have hρ : (0 : ℝ) < 2 ^ n := by positivity
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (lpNormFin_le_of_le (by linarith) ha2 α)
  rw [lpNormFin_two_eq, lpNormFin_two_eq]
  congr 1
  simp only [rademacherMatrix_mulVec, div_pow, Real.sq_sqrt hρ.le]
  rw [← Finset.sum_div, sum_signEquiv_sq, sum_sq_rademacher, mul_div_cancel_left₀ _ hρ.ne']

theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

theorem sqrt_eq_rpow_sq_quarter {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x = (x ^ 2) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

theorem matrixNormLE_rademacher_four (n : ℕ) {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    MatrixNormLE a 4 (rademacherMatrix n (Real.sqrt (Real.sqrt (2 ^ n))))
      ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
  intro α
  have hρ : (0 : ℝ) < 2 ^ n := by positivity
  have hB : 0 ≤ ∑ i, α i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [lpNormFin_four_eq]
  simp only [rademacherMatrix_mulVec, div_pow, sqrt_sqrt_pow_four hρ.le]
  rw [← Finset.sum_div, sum_signEquiv_sq]
  calc ((∑ ω : Fin n → Bool, (∑ i, sgn (ω i) * α i) ^ 4) / 2 ^ n) ^ (1 / 4 : ℝ)
      ≤ (3 * (∑ i, α i ^ 2) ^ 2) ^ (1 / 4 : ℝ) := by
        refine Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun ω _ => by positivity) hρ.le)
          ?_ (by norm_num)
        rw [div_le_iff₀ hρ]
        have := sum_pow_four_rademacher_le n α
        linarith
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (∑ i, α i ^ 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), sqrt_eq_rpow_sq_quarter hB]
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * lpNormFin 2 α := by rw [lpNormFin_two_eq]
    _ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * lpNormFin a α :=
        mul_le_mul_of_nonneg_left (lpNormFin_le_of_le (by linarith) ha2 α) (by positivity)

section Normed

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem sum_signEquiv_norm (n : ℕ) (z : Fin n → Z) (p : ℕ) :
    ∑ k, ‖∑ i, sgn (signEquiv n k i) • z i‖ ^ p =
      ∑ ω : Fin n → Bool, ‖∑ i, sgn (ω i) • z i‖ ^ p :=
  Equiv.sum_comp (signEquiv n) (fun ω => ‖∑ i, sgn (ω i) • z i‖ ^ p)

theorem sum_sgn_smul_rademacher (n : ℕ) (z : Fin n → Z) (i : Fin n) :
    ∑ ω : Fin n → Bool, sgn (ω i) • ∑ j, sgn (ω j) • z j = (2 : ℝ) ^ n • z i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_sgn_mul_sgn, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem rademacherMean_eq_rpow (n : ℕ) (z : Fin n → Z) :
    rademacherMean z =
      (∑ k, ‖∑ i, rademacherMatrix n (Real.sqrt (2 ^ n)) k i • z i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hρ : (0 : ℝ) < 2 ^ n := by positivity
  have hterm : ∀ k, ‖∑ i, rademacherMatrix n (Real.sqrt (2 ^ n)) k i • z i‖ ^ (2 : ℝ) =
      ((2 : ℝ) ^ n)⁻¹ * ‖∑ i, sgn (signEquiv n k i) • z i‖ ^ 2 := by
    intro k
    rw [rademacherMatrix_smul_sum, norm_smul, Real.rpow_two, mul_pow, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hρ.le]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, sum_signEquiv_norm,
    rademacherMean, Real.sqrt_eq_rpow, div_eq_inv_mul]

theorem typeConst_of_matrixBound_two {a K : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (h : MatrixBound Z a 2 K) : TypeConst Z a K := by
  intro n z
  have hT := h n _ (rademacherMatrix n (Real.sqrt (2 ^ n))) 1
    (matrixNormLE_rademacher_two n ha1 ha2) z
  rw [← rademacherMean_eq_rpow, mul_one] at hT
  exact hT

theorem typeConst_of_matrixBound_four {a K : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (h : MatrixBound Z a 4 K) : TypeConst Z a (3 ^ (1 / 4 : ℝ) * K) := by
  intro n z
  have hρ : (0 : ℝ) < 2 ^ n := by positivity
  have hT := h n _ (rademacherMatrix n (Real.sqrt (Real.sqrt (2 ^ n)))) _
    (matrixNormLE_rademacher_four n ha1 ha2) z
  have hterm : ∀ k,
      ‖∑ i, rademacherMatrix n (Real.sqrt (Real.sqrt (2 ^ n))) k i • z i‖ ^ (4 : ℝ) =
        ((2 : ℝ) ^ n)⁻¹ * (‖∑ i, sgn (signEquiv n k i) • z i‖ ^ 2) ^ 2 := by
    intro k
    rw [rademacherMatrix_smul_sum, norm_smul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      sqrt_sqrt_pow_four hρ.le, ← pow_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum] at hT
  have hs : ∑ k, (‖∑ i, sgn (signEquiv n k i) • z i‖ ^ 2) ^ 2 =
      ∑ ω : Fin n → Bool, (‖∑ i, sgn (ω i) • z i‖ ^ 2) ^ 2 :=
    Equiv.sum_comp (signEquiv n) (fun ω => (‖∑ i, sgn (ω i) • z i‖ ^ 2) ^ 2)
  rw [hs] at hT
  set t : (Fin n → Bool) → ℝ := fun ω => ‖∑ i, sgn (ω i) • z i‖ ^ 2 with ht
  have hA : 0 ≤ (2 ^ n)⁻¹ * ∑ ω, t ω :=
    mul_nonneg (inv_nonneg.2 hρ.le) (Finset.sum_nonneg fun ω _ => sq_nonneg _)
  have hmean : ((2 ^ n)⁻¹ * ∑ ω, t ω) ^ 2 ≤ (2 ^ n)⁻¹ * ∑ ω, t ω ^ 2 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := t)
    rw [Finset.card_univ] at hc
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := card_signs n
    rw [hcard] at hc
    rw [mul_pow, inv_pow, sq ((2 : ℝ) ^ n), mul_inv]
    have hinv : 0 ≤ ((2 : ℝ) ^ n)⁻¹ := inv_nonneg.2 hρ.le
    calc ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (∑ ω, t ω) ^ 2
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 ^ n * ∑ ω, t ω ^ 2) :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg hinv hinv)
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ ω, t ω ^ 2 := by field_simp
  have hrm : rademacherMean z = Real.sqrt ((2 ^ n)⁻¹ * ∑ ω, t ω) := by
    rw [rademacherMean, div_eq_inv_mul]
  calc rademacherMean z = Real.sqrt ((2 ^ n)⁻¹ * ∑ ω, t ω) := hrm
    _ = (((2 ^ n)⁻¹ * ∑ ω, t ω) ^ 2) ^ (1 / 4 : ℝ) := sqrt_eq_rpow_sq_quarter hA
    _ ≤ ((2 ^ n)⁻¹ * ∑ ω, t ω ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) hmean (by norm_num)
    _ ≤ K * 3 ^ (1 / 4 : ℝ) * (∑ i, ‖z i‖ ^ a) ^ (1 / a) := hT
    _ = 3 ^ (1 / 4 : ℝ) * K * (∑ i, ‖z i‖ ^ a) ^ (1 / a) := by ring

theorem eq_zero_of_matrixBound_neg {r s K : ℝ} (hr : 0 < r) (hs : 0 < s) (hK : K < 0)
    (h : MatrixBound Z r s K) (z : Z) : z = 0 := by
  have hZ : MatrixNormLE r s (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    intro α
    rw [Matrix.zero_mulVec, lpNormFin_zero hs, one_mul]
    exact lpNormFin_nonneg _ _
  have h1 := h 1 1 0 1 hZ (fun _ => z)
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Fin.sum_univ_one, mul_one,
    norm_zero] at h1
  rw [Real.zero_rpow hs.ne', Real.zero_rpow (one_div_pos.2 hs).ne',
    ← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hr.ne', Real.rpow_one] at h1
  have : ‖z‖ ≤ 0 := by nlinarith [norm_nonneg z]
  exact norm_le_zero_iff.1 this

theorem transpose_smul_sum (n : ℕ) (q : ℝ) (x : Fin (Fintype.card (Fin n → Bool)) → Z)
    (i : Fin n) :
    ∑ k, (rademacherMatrix n q)ᵀ i k • x k = q⁻¹ • ∑ k, sgn (signEquiv n k i) • x k := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.transpose_apply, rademacherMatrix, smul_smul, div_eq_inv_mul]

theorem sum_signEquiv_smul (n : ℕ) (z : Fin n → Z) (i : Fin n) :
    ∑ k, sgn (signEquiv n k i) • ∑ j, sgn (signEquiv n k j) • z j = (2 : ℝ) ^ n • z i := by
  rw [← sum_sgn_smul_rademacher n z i]
  exact Equiv.sum_comp (signEquiv n) (fun ω => sgn (ω i) • ∑ j, sgn (ω j) • z j)

theorem cotypeConst_of_matrixBound_two {b K : ℝ} (hb : 2 ≤ b) (h : MatrixBound Z 2 b K) :
    CotypeConst Z b K := by
  intro n z
  have hρ : (0 : ℝ) < 2 ^ n := by positivity
  have hq : Real.sqrt (2 ^ n) ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hM : MatrixNormLE 2 b (rademacherMatrix n (Real.sqrt (2 ^ n)))ᵀ 1 := by
    have h22 := MatrixNormLE.transpose one_lt_two one_lt_two
      (matrixNormLE_rademacher_two n one_le_two le_rfl) zero_le_one
    have hc2 : conj 2 = 2 := by norm_num [conj]
    rw [hc2] at h22
    intro α
    exact (lpNormFin_le_of_le two_pos hb _).trans (h22 α)
  let x : Fin (Fintype.card (Fin n → Bool)) → Z :=
    fun k => (Real.sqrt (2 ^ n))⁻¹ • ∑ i, sgn (signEquiv n k i) • z i
  have hT := h _ n _ 1 hM x
  have hx : ∀ i, ∑ k, (rademacherMatrix n (Real.sqrt (2 ^ n)))ᵀ i k • x k = z i := by
    intro i
    rw [transpose_smul_sum]
    have e : ∑ k, sgn (signEquiv n k i) • x k = (Real.sqrt (2 ^ n))⁻¹ •
        ∑ k, sgn (signEquiv n k i) • ∑ j, sgn (signEquiv n k j) • z j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [e, sum_signEquiv_smul, smul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hρ.le,
      inv_mul_cancel₀ hρ.ne', one_smul]
  have hxR : ∀ k, x k = ∑ i, rademacherMatrix n (Real.sqrt (2 ^ n)) k i • z i := fun k =>
    (rademacherMatrix_smul_sum n _ z k).symm
  simp only [hx, mul_one] at hT
  simp only [hxR] at hT
  rw [rademacherMean_eq_rpow]
  exact hT

theorem cotypeConst_of_matrixBound_four_thirds {b K : ℝ} (hb : 2 ≤ b)
    (h : MatrixBound Z (4 / 3) b K) : CotypeConst Z b (3 ^ (1 / 4 : ℝ) * K) := by
  intro n z
  rcases lt_or_ge K 0 with hK | hK
  · have hz : ∀ i, z i = 0 := fun i =>
      eq_zero_of_matrixBound_neg (by norm_num) (by linarith) hK h (z i)
    have h0 : (∑ i, ‖z i‖ ^ b) ^ (1 / b) = 0 := by
      simp only [hz, norm_zero]
      exact rpow_sum_rpow_eq_zero (by linarith) fun _ => rfl
    have hrm : rademacherMean z = 0 := by
      simp [rademacherMean, hz]
    rw [h0, hrm, mul_zero]
  have hρ : (0 : ℝ) < 2 ^ n := by positivity
  set q := Real.sqrt (Real.sqrt (2 ^ n)) with hqdef
  have hq : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 hρ)
  have hq4 : q ^ 4 = 2 ^ n := sqrt_sqrt_pow_four hρ.le
  have hM : MatrixNormLE (4 / 3) b (rademacherMatrix n q)ᵀ ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
    have h24 := MatrixNormLE.transpose one_lt_two (by norm_num : (1 : ℝ) < 4)
      (matrixNormLE_rademacher_four n one_le_two le_rfl) (by positivity)
    have hc4 : conj 4 = 4 / 3 := by norm_num [conj]
    have hc2 : conj 2 = 2 := by norm_num [conj]
    rw [hc4, hc2] at h24
    intro α
    exact (lpNormFin_le_of_le two_pos hb _).trans (h24 α)
  let x : Fin (Fintype.card (Fin n → Bool)) → Z :=
    fun k => (q ^ 3)⁻¹ • ∑ i, sgn (signEquiv n k i) • z i
  have hT := h _ n _ _ hM x
  have hx : ∀ i, ∑ k, (rademacherMatrix n q)ᵀ i k • x k = z i := by
    intro i
    rw [transpose_smul_sum]
    have e : ∑ k, sgn (signEquiv n k i) • x k = (q ^ 3)⁻¹ •
        ∑ k, sgn (signEquiv n k i) • ∑ j, sgn (signEquiv n k j) • z j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    have hq4' : q * q ^ 3 = 2 ^ n := by rw [← hq4]; ring
    rw [e, sum_signEquiv_smul, smul_smul, smul_smul, ← mul_inv, hq4', inv_mul_cancel₀ hρ.ne',
      one_smul]
  simp only [hx] at hT
  set u : (Fin n → Bool) → ℝ := fun ω => ‖∑ i, sgn (ω i) • z i‖ with hu
  have hq3 : ((q ^ 3)⁻¹) ^ (4 / 3 : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Real.inv_rpow (pow_nonneg hq.le 3), ← Real.rpow_natCast q 3, ← Real.rpow_mul hq.le,
      show ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hq4]
  have hterm : ∀ k, ‖x k‖ ^ (4 / 3 : ℝ) =
      ((2 : ℝ) ^ n)⁻¹ * ‖∑ i, sgn (signEquiv n k i) • z i‖ ^ (4 / 3 : ℝ) := by
    intro k
    show ‖(q ^ 3)⁻¹ • ∑ i, sgn (signEquiv n k i) • z i‖ ^ (4 / 3 : ℝ) = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hq.le 3)),
      Real.mul_rpow (inv_nonneg.2 (pow_nonneg hq.le 3)) (norm_nonneg _), hq3]
  rw [Finset.sum_congr rfl fun k _ => hterm k] at hT
  have hs : ∑ k, ((2 : ℝ) ^ n)⁻¹ * ‖∑ i, sgn (signEquiv n k i) • z i‖ ^ (4 / 3 : ℝ) =
      ∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ (4 / 3 : ℝ) :=
    Equiv.sum_comp (signEquiv n) (fun ω => ((2 : ℝ) ^ n)⁻¹ * u ω ^ (4 / 3 : ℝ))
  rw [hs] at hT
  have hw : ∑ _ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signs, mul_inv_cancel₀ hρ.ne']
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ => ((2 : ℝ) ^ n)⁻¹)
    (fun ω => u ω ^ (4 / 3 : ℝ)) (fun _ _ => inv_nonneg.2 hρ.le) hw
    (fun ω _ => Real.rpow_nonneg (norm_nonneg _) _) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hpow : ∀ ω, (u ω ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = u ω ^ 2 := fun ω => by
    rw [← Real.rpow_mul (norm_nonneg _), show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num,
      Real.rpow_two]
  simp only [hpow] at hpm
  have hS : 0 ≤ ∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ (4 / 3 : ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (inv_nonneg.2 hρ.le) (Real.rpow_nonneg
      (norm_nonneg _) _)
  have hX : (∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤
      rademacherMean z := by
    have hrm : rademacherMean z =
        (∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ 2) ^ (1 / 2 : ℝ) := by
      rw [rademacherMean, div_eq_inv_mul (∑ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • z i‖ ^ 2),
        Finset.mul_sum, Real.sqrt_eq_rpow]
    rw [hrm]
    calc (∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ)
        = ((∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)) ^
            (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hS]
          norm_num
      _ ≤ (∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hS _) hpm (by norm_num)
  calc (∑ i, ‖z i‖ ^ b) ^ (1 / b)
      ≤ K * 3 ^ (1 / 4 : ℝ) *
          (∑ ω : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * u ω ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) := hT
    _ ≤ K * 3 ^ (1 / 4 : ℝ) * rademacherMean z :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hK (by positivity))
    _ = 3 ^ (1 / 4 : ℝ) * K * rademacherMean z := by ring

end Normed

theorem typeFromMatrix : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (K : ℝ),
    (∀ a : ℝ, 1 ≤ a → a ≤ 2 → MatrixBound Z a 2 K → TypeConst Z a K) ∧
    (∀ a : ℝ, 1 ≤ a → a ≤ 2 → MatrixBound Z a 4 K → TypeConst Z a (3 ^ (1 / 4 : ℝ) * K)) ∧
    (∀ b : ℝ, 2 ≤ b → MatrixBound Z 2 b K → CotypeConst Z b K) ∧
    (∀ b : ℝ, 2 ≤ b → MatrixBound Z (4 / 3) b K → CotypeConst Z b (3 ^ (1 / 4 : ℝ) * K)) :=
  fun _ _ _ _ => ⟨fun _ ha1 ha2 h => typeConst_of_matrixBound_two ha1 ha2 h,
    fun _ ha1 ha2 h => typeConst_of_matrixBound_four ha1 ha2 h,
    fun _ hb h => cotypeConst_of_matrixBound_two hb h,
    fun _ hb h => cotypeConst_of_matrixBound_four_thirds hb h⟩

end B0206.Banach
