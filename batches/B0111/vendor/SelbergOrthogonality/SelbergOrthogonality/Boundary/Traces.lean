module

public import SelbergOrthogonality.Boundary.Abel
public import SelbergOrthogonality.Boundary.Frequencies
public import SelbergOrthogonality.Boundary.PrimeSeries
public import SelbergOrthogonality.Boundary.LocalSeries
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open Filter Topology Complex Finset LSeries

namespace Selberg.Boundary

def uval (n : ℕ) : ℝ := Real.sqrt (Wfun (Real.log n) / Real.log n)

def wval (n : ℕ) : ℝ := Real.sqrt (Wfun (Real.log n) * Real.log n)

def tval (i n : ℕ) : ℝ := etaSeq i (Nat.count Nat.Prime n) + uval n

theorem log_two_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9

theorem log_ge_log_two {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

theorem uval_mul_log (n : ℕ) : uval n * Real.log n = wval n := by
  have hL := Real.log_natCast_nonneg n
  rcases hL.eq_or_lt with h | h
  · simp [wval, ← h]
  · have hW := (Wfun_pos (Real.log n)).le
    unfold uval wval
    calc Real.sqrt (Wfun (Real.log n) / Real.log n) * Real.log n =
          Real.sqrt (Wfun (Real.log n) / Real.log n) * Real.sqrt (Real.log n ^ 2) := by
          rw [Real.sqrt_sq h.le]
      _ = Real.sqrt (Wfun (Real.log n) / Real.log n * Real.log n ^ 2) :=
          (Real.sqrt_mul (div_nonneg hW h.le) _).symm
      _ = Real.sqrt (Wfun (Real.log n) * Real.log n) := by
          congr 1
          field_simp

theorem uval_sq_mul_log {n : ℕ} (hn : 2 ≤ n) : uval n ^ 2 * Real.log n = Wfun (Real.log n) := by
  have hL : 0 < Real.log n := lt_of_lt_of_le (by linarith [log_two_gt]) (log_ge_log_two hn)
  unfold uval
  rw [Real.sq_sqrt (div_nonneg (Wfun_pos _).le hL.le)]
  field_simp

theorem uval_nonneg (n : ℕ) : 0 ≤ uval n := Real.sqrt_nonneg _

theorem uval_le (n : ℕ) : uval n ≤ 1 / 4 := by
  unfold uval
  rw [Real.sqrt_le_left (by norm_num)]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hL : 0.69 < Real.log n := lt_of_lt_of_le log_two_gt (log_ge_log_two hn)
    rw [div_le_iff₀ (by linarith)]
    have := Wfun_lt (Real.log n)
    nlinarith

theorem abs_tval_le (i n : ℕ) : |tval i n| ≤ 2 := by
  unfold tval
  refine (abs_add_le _ _).trans ?_
  rw [abs_etaSeq, abs_of_nonneg (uval_nonneg n)]
  linarith [uval_le n]

theorem tval_mul (i j n : ℕ) (hn : 2 ≤ n) :
    tval i n * tval j n * Real.log n =
      etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) * Real.log n +
      (etaSeq i (Nat.count Nat.Prime n) + etaSeq j (Nat.count Nat.Prime n)) * wval n +
      Wfun (Real.log n) := by
  rw [← uval_sq_mul_log hn, ← uval_mul_log]
  unfold tval
  ring

theorem wval_zero : wval 0 = 0 := by simp [wval]

theorem wval_one : wval 1 = 0 := by simp [wval]

theorem wval_nonneg (n : ℕ) : 0 ≤ wval n := Real.sqrt_nonneg _

theorem wval_le (n : ℕ) : wval n ≤ 1 + Real.log n := by
  have hL := Real.log_natCast_nonneg n
  have hW := Wfun_lt (Real.log n)
  have hW0 := (Wfun_pos (Real.log n)).le
  unfold wval
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

theorem wval_lower {n : ℕ} (hn : 2 ≤ n) : 1 / 13 ≤ wval n := by
  have hL : 0.69 < Real.log n := lt_of_lt_of_le log_two_gt (log_ge_log_two hn)
  have hW := Wfun_gt (Real.log n)
  unfold wval
  rw [Real.le_sqrt' (by norm_num)]
  nlinarith

theorem log_succ_sub_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.log_div (by positivity) hk0.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

theorem log_succ_ge (k : ℕ) : Real.log k ≤ Real.log ((k : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact Real.log_le_log (by exact_mod_cast hk) (by linarith)

theorem inv_le_two_div {k : ℕ} (hk : 1 ≤ k) : 1 / (k : ℝ) ≤ 2 / ((k : ℝ) + 1) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem log_diff_bound {k : ℕ} (hk : 1 ≤ k) :
    |Real.log ((k + 1 : ℕ) : ℝ) - Real.log k| ≤
      2 * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr (log_succ_ge k))]
  have h1 := log_succ_sub_le k hk
  have h2 := inv_le_two_div hk
  have hL : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc Real.log ((k : ℝ) + 1) - Real.log k ≤ 2 / ((k : ℝ) + 1) := h1.trans h2
    _ ≤ 2 * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) hk1.le

theorem sqrt_diff_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℝ} (hm : 0 < m)
    (hma : m ≤ Real.sqrt a) (hmb : m ≤ Real.sqrt b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / (2 * m) := by
  rw [le_div_iff₀ (by linarith)]
  have h : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b), ← abs_mul]
    congr 1
    rw [show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
      Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [← h]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem wval_diff_bound {k : ℕ} (hk : 1 ≤ k) :
    |wval (k + 1) - wval k| ≤ 13 * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hL : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    rw [wval_one, sub_zero, abs_of_nonneg (wval_nonneg _)]
    have := wval_le 2
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num at this ⊢
    linarith
  · set x := Real.log k
    set y := Real.log ((k : ℝ) + 1)
    have hx : 0 ≤ x := Real.log_natCast_nonneg k
    have hxy : x ≤ y := log_succ_ge k
    have hyx : y - x ≤ 1 / k := log_succ_sub_le k hk
    have hWx := Wfun_lt x
    have hWx0 := (Wfun_pos x).le
    have hWy0 := (Wfun_pos y).le
    have hlip := Wfun_lipschitz y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hlip
    have hab : |Wfun y * y - Wfun x * x| ≤ (y - x) * (1 + y) := by
      rw [show Wfun y * y - Wfun x * x = (Wfun y - Wfun x) * y + Wfun x * (y - x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (le_trans hx hxy), abs_of_nonneg hWx0,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      have hyx0 : 0 ≤ y - x := sub_nonneg.mpr hxy
      nlinarith [mul_le_mul_of_nonneg_right hlip (le_trans hx hxy)]
    have hw1 : wval (k + 1) = Real.sqrt (Wfun y * y) := by
      unfold wval
      push_cast
      rfl
    have hsq := sqrt_diff_le (mul_nonneg hWy0 (le_trans hx hxy)) (mul_nonneg hWx0 hx)
      (by norm_num : (0 : ℝ) < 1 / 13) (hw1 ▸ wval_lower (by omega)) (wval_lower hk2)
    rw [hw1]
    refine hsq.trans ?_
    have h2 := inv_le_two_div hk
    have hyx0 : 0 ≤ y - x := sub_nonneg.mpr hxy
    calc |Wfun y * y - Wfun x * x| / (2 * (1 / 13)) ≤ (y - x) * (1 + y) / (2 * (1 / 13)) :=
          div_le_div_of_nonneg_right hab (by norm_num)
      _ ≤ (2 / ((k : ℝ) + 1)) * (1 + y) / (2 * (1 / 13)) := by
          gcongr
          exact hyx.trans h2
      _ = 13 * (1 + y) / ((k : ℝ) + 1) := by field_simp

def Gsum : ℝ := ∑' k : ℕ, (1 + Real.log ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-(2 : ℝ))

theorem summable_G : Summable fun k : ℕ => (1 + Real.log ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
  have h1 := (summable_nat_add_iff 1).mpr
    ((Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).add
      (summable_log_rpow (by norm_num : (1 : ℝ) < 2)))
  refine h1.congr fun k => ?_
  push_cast
  ring

theorem rpow_neg_two {x : ℝ} (hx : 0 < x) : x ^ (-(2 : ℝ)) = 1 / x ^ 2 := by
  rw [Real.rpow_neg hx.le, Real.rpow_two, one_div]

theorem cpow_neg_diff {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s)‖ ≤ ‖s‖ * (k : ℝ) ^ (-(2 : ℝ)) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  set f : ℝ → ℂ := fun y => (y : ℂ) ^ (-s)
  have hderiv : ∀ y ∈ Set.Icc (k : ℝ) (k + 1),
      HasDerivWithinAt f (-s * (y : ℂ) ^ (-s - 1)) (Set.Icc (k : ℝ) (k + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    exact (hasDerivAt_ofReal_cpow_const hy0 hs0).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ico (k : ℝ) (k + 1), ‖-s * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (k : ℝ) ^ (-(2 : ℝ)) := by
    intro y hy
    have hy1 : 1 ≤ y := le_trans hk0 hy.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [sub_re, neg_re, one_re]
    calc y ^ (-s.re - 1) ≤ y ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      _ ≤ (k : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by norm_num)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (k + 1)
    (Set.right_mem_Icc.mpr (by linarith))
  simp only [f, add_sub_cancel_left, mul_one] at h
  convert h using 3
  push_cast
  rfl

theorem wf_diff (w : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 ≤ s.re) (hw0 : 0 ≤ w k) :
    ‖(w (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) - (w k : ℂ) * (k : ℂ) ^ (-s)‖ ≤
      |w (k + 1) - w k| * (1 / ((k : ℝ) + 1)) + w k * (‖s‖ * (k : ℝ) ^ (-(2 : ℝ))) := by
  rw [show (w (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) - (w k : ℂ) * (k : ℂ) ^ (-s) =
    ((w (k + 1) - w k : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) +
      (w k : ℂ) * (((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s)) by push_cast; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := norm_cpow_neg_le_inv (p := k + 1) (by omega) hs
    push_cast at this ⊢
    exact this
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left (cpow_neg_diff hk hs) hw0

theorem abel_prime_bound {ψ : ℕ → ℝ} {B : ℝ} (hψB : ∀ M, |∑ n ∈ range M, ψ n| ≤ B)
    (hψ : ∀ n, |ψ n| ≤ 2) {w : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1 + Real.log k) (hw00 : w 0 = 0) (hw01 : w 1 = 0)
    (hwΔ : ∀ k, 1 ≤ k → |w (k + 1) - w k| ≤ A * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1))
    {s : ℂ} (hs : 1 < s.re) :
    ‖∑' n, primeIndexed ψ n * ((w n : ℂ) * (n : ℂ) ^ (-s))‖ ≤ B * ((A + 4 * ‖s‖) * Gsum) := by
  set f : ℕ → ℂ := fun n => (w n : ℂ) * (n : ℂ) ^ (-s)
  have hmaj : Summable fun n : ℕ => (n : ℝ) ^ (-s.re) + Real.log n * (n : ℝ) ^ (-s.re) :=
    (Real.summable_nat_rpow.mpr (by linarith)).add (summable_log_rpow hs)
  have hfn : ∀ n, ‖f n‖ ≤ (n : ℝ) ^ (-s.re) + Real.log n * (n : ℝ) ^ (-s.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [f, hw00, Complex.ofReal_zero, zero_mul, norm_zero]
      simp only [Nat.cast_zero, Real.log_zero, zero_mul, add_zero]
      exact Real.rpow_nonneg le_rfl _
    · simp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n),
        norm_natCast_cpow_of_pos hn, neg_re]
      have := hw1 n
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-s.re)]
  have hfs : Summable f := Summable.of_norm_bounded hmaj hfn
  have hf0 : Tendsto f atTop (𝓝 0) := hfs.tendsto_atTop_zero
  have hz1 : ∀ n, ‖primeIndexed ψ n‖ ≤ 2 := fun n => by
    unfold primeIndexed
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hψ _
    · simp
  have hzf : Summable fun n => primeIndexed ψ n * f n :=
    Summable.of_norm_bounded (hmaj.mul_left 2) fun n => by
      rw [norm_mul]
      exact mul_le_mul (hz1 n) (hfn n) (norm_nonneg _) (by norm_num)
  have hg : Summable fun k : ℕ => (A + 4 * ‖s‖) *
      ((1 + Real.log ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-(2 : ℝ))) := summable_G.mul_left _
  have hfg : ∀ k, ‖f (k + 1) - f k‖ ≤ (A + 4 * ‖s‖) *
      ((1 + Real.log ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hL : 0 ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [f, zero_add, hw00, hw01, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
      positivity
    · have hd := wf_diff w hk hs.le (hw0 k)
      have hΔ := hwΔ k hk
      have hwk : w k ≤ 1 + Real.log ((k : ℝ) + 1) := (hw1 k).trans (by linarith [log_succ_ge k])
      have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hkk : (k : ℝ) ^ (-(2 : ℝ)) ≤ 4 * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
        rw [rpow_neg_two (by linarith), rpow_neg_two hk1, mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hpos : 0 ≤ (k : ℝ) ^ (-(2 : ℝ)) := by positivity
      simp only [f]
      refine hd.trans ?_
      rw [rpow_neg_two hk1]
      rw [rpow_neg_two hk1] at hkk
      have e1 : |w (k + 1) - w k| * (1 / ((k : ℝ) + 1)) ≤
          A * (1 + Real.log ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ 2) := by
        calc |w (k + 1) - w k| * (1 / ((k : ℝ) + 1)) ≤
              A * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hΔ (by positivity)
          _ = _ := by field_simp
      have e2 : w k * (‖s‖ * (k : ℝ) ^ (-(2 : ℝ))) ≤
          (1 + Real.log ((k : ℝ) + 1)) * (‖s‖ * (4 * (1 / ((k : ℝ) + 1) ^ 2))) :=
        mul_le_mul hwk (mul_le_mul_of_nonneg_left hkk (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) hpos) (by positivity)
      nlinarith [e1, e2]
  have hb := abel_tsum_bound (primeIndexed_bound hψB) hf0 hg hfg hzf
  rw [tsum_mul_left] at hb
  exact hb

theorem heights_ne_zero {h : ℝ} (hh : h ∈ heights) : h ≠ 0 := by
  obtain ⟨m, hm | hm⟩ := hh
  · rw [hm]; exact (freq_pos m).ne'
  · rw [hm]; exact neg_ne_zero.mpr (freq_pos m).ne'

theorem summable_primeTerm {X : ℕ → ℂ} {C : ℝ} (hX : ∀ n, ‖X n‖ ≤ C * (1 + Real.log n))
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => if n.Prime then X n * (n : ℂ) ^ (-s) else 0 := by
  have hC : 0 ≤ C := by
    have := hX 0
    simp only [Nat.cast_zero, Real.log_zero, add_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hmaj : Summable fun n : ℕ => C * ((n : ℝ) ^ (-s.re) + Real.log n * (n : ℝ) ^ (-s.re)) :=
    ((Real.summable_nat_rpow.mpr (by linarith)).add (summable_log_rpow hs)).mul_left C
  refine Summable.of_norm_bounded hmaj fun n => ?_
  split_ifs with hp
  · rw [norm_mul, norm_natCast_cpow_of_pos hp.pos, neg_re]
    have h0 := Real.rpow_nonneg (Nat.cast_nonneg n) (-s.re)
    calc ‖X n‖ * (n : ℝ) ^ (-s.re) ≤ C * (1 + Real.log n) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hX n) h0
      _ = _ := by ring
  · rw [norm_zero]
    have h0 := Real.rpow_nonneg (Nat.cast_nonneg n) (-s.re)
    have h1 := Real.log_natCast_nonneg n
    positivity

theorem primeIndexed_mul (ψ w : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    primeIndexed ψ n * ((w n : ℂ) * (n : ℂ) ^ (-s)) =
      if n.Prime then (((ψ (Nat.count Nat.Prime n) * w n : ℝ)) : ℂ) * (n : ℂ) ^ (-s) else 0 := by
  unfold primeIndexed
  split_ifs
  · push_cast
    ring
  · simp

theorem norm_line_le (σ h : ℝ) (hσ : 1 < σ) (h2 : σ ≤ 2) : ‖(σ : ℂ) + h * I‖ ≤ 2 + |h| := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
  linarith

theorem Gsum_nonneg : 0 ≤ Gsum :=
  tsum_nonneg fun k => mul_nonneg (by
    have : 0 ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    linarith) (Real.rpow_nonneg (by positivity) _)

theorem abel_uniform {ψ : ℕ → ℝ} {B : ℝ} (hψB : ∀ M, |∑ n ∈ range M, ψ n| ≤ B)
    (hψ : ∀ n, |ψ n| ≤ 2) {w : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1 + Real.log k) (hw00 : w 0 = 0) (hw01 : w 1 = 0)
    (hwΔ : ∀ k, 1 ≤ k → |w (k + 1) - w k| ≤ A * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1))
    (h : ℝ) : ∃ M, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖∑' n : ℕ, if n.Prime then (((ψ (Nat.count Nat.Prime n) * w n : ℝ)) : ℂ) *
        (n : ℂ) ^ (-((σ : ℂ) + h * I)) else 0‖ ≤ M := by
  have hB : 0 ≤ B := by
    have := hψB 0
    simp only [range_zero, sum_empty, abs_zero] at this
    exact this
  refine ⟨B * ((A + 4 * (2 + |h|)) * Gsum), fun σ h1 h2 => ?_⟩
  have hs : 1 < ((σ : ℂ) + h * I).re := by simpa using h1
  have hb := abel_prime_bound hψB hψ hA hw0 hw1 hw00 hw01 hwΔ hs
  simp only [primeIndexed_mul] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ Gsum_nonneg) hB)
  linarith [norm_line_le σ h h1 h2]

theorem log_nonneg_nat (n : ℕ) : 0 ≤ Real.log n := Real.log_natCast_nonneg n

theorem etaPair_bounded (i j : ℕ) {h : ℝ} (hh : h ≠ 0) : ∃ M, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    ‖∑' n : ℕ, if n.Prime then
      (((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) * Real.log n : ℝ)) : ℂ) *
        (n : ℂ) ^ (-((σ : ℂ) + h * I)) else 0‖ ≤ M := by
  have hlogw : ∀ k : ℕ, 1 ≤ k → |Real.log ((k + 1 : ℕ) : ℝ) - Real.log k| ≤
      2 * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) := fun k hk => log_diff_bound hk
  have hψ : ∀ a b : ℕ, ∀ n, |etaSeq a n * etaSeq b n| ≤ 2 := fun a b n => by
    rw [abs_mul, abs_etaSeq, abs_etaSeq]; norm_num
  have habel : ∀ a b : ℕ, a < b → ∃ M, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖∑' n : ℕ, if n.Prime then
        (((etaSeq a (Nat.count Nat.Prime n) * etaSeq b (Nat.count Nat.Prime n) *
          Real.log n : ℝ)) : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + h * I)) else 0‖ ≤ M := by
    intro a b hab
    exact abel_uniform (ψ := fun n => etaSeq a n * etaSeq b n) (etaSeq_mul_sum_bound hab)
      (hψ a b) (by norm_num) (w := fun n => Real.log n) log_nonneg_nat
      (fun k => by linarith) (by simp) (by simp) hlogw h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact habel i j hij
  · obtain ⟨C, hC⟩ := primeLogSeries_bounded hh
    refine ⟨C, fun σ h1 h2 => ?_⟩
    have he : (fun n : ℕ => if n.Prime then
        (((etaSeq i (Nat.count Nat.Prime n) * etaSeq i (Nat.count Nat.Prime n) *
          Real.log n : ℝ)) : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + h * I)) else 0) =
        term primeLog ((σ : ℂ) + h * I) := by
      funext n
      rw [etaSeq_sq, one_mul]
      by_cases hp : n.Prime
      · rw [ite_eq_left hp, term_of_ne_zero hp.ne_zero, primeLog, ite_eq_left hp, Complex.cpow_neg,
          div_eq_mul_inv]
      · rw [ite_eq_right hp]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [term_of_ne_zero hn.ne', primeLog, ite_eq_right hp, zero_div]
    rw [he]
    exact hC σ h1 h2
  · obtain ⟨M, hM⟩ := habel j i hij
    refine ⟨M, fun σ h1 h2 => ?_⟩
    have := hM σ h1 h2
    simp only [mul_comm (etaSeq j _) (etaSeq i _)] at this
    exact this

theorem etaW_bounded (i : ℕ) (h : ℝ) : ∃ M, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    ‖∑' n : ℕ, if n.Prime then
      (((etaSeq i (Nat.count Nat.Prime n) * wval n : ℝ)) : ℂ) *
        (n : ℂ) ^ (-((σ : ℂ) + h * I)) else 0‖ ≤ M :=
  abel_uniform (etaSeq_sum_bound i) (fun n => by rw [abs_etaSeq]; norm_num) (by norm_num)
    wval_nonneg wval_le wval_zero wval_one (fun k hk => wval_diff_bound hk) h

theorem trace_split {b : ℕ → ℂ} {i j n : ℕ} (s : ℂ) :
    (if n.Prime then b n * Real.log n * (n : ℂ) ^ (-s) else 0) =
      (if n.Prime then ((Wfun (Real.log n) : ℝ) : ℂ) * (n : ℂ) ^ (-s) else 0) +
      (if n.Prime then
        (((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) *
          Real.log n : ℝ)) : ℂ) * (n : ℂ) ^ (-s) else 0) +
      (if n.Prime then (((etaSeq i (Nat.count Nat.Prime n) * wval n : ℝ)) : ℂ) *
        (n : ℂ) ^ (-s) else 0) +
      (if n.Prime then (((etaSeq j (Nat.count Nat.Prime n) * wval n : ℝ)) : ℂ) *
        (n : ℂ) ^ (-s) else 0) +
      (if n.Prime then (b n - ((tval i n * tval j n : ℝ) : ℂ)) * Real.log n *
        (n : ℂ) ^ (-s) else 0) := by
  split_ifs with hp
  · have ht := tval_mul i j n hp.two_le
    have htc : ((tval i n * tval j n * Real.log n : ℝ) : ℂ) =
        ((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) * Real.log n +
          (etaSeq i (Nat.count Nat.Prime n) + etaSeq j (Nat.count Nat.Prime n)) * wval n +
          Wfun (Real.log n) : ℝ) : ℂ) := by rw [ht]
    push_cast at htc ⊢
    linear_combination ((n : ℂ) ^ (-s)) * htc
  · simp

theorem trace_tendsto {b : ℕ → ℂ} {i j : ℕ}
    (hb : Summable fun n : ℕ => if n.Prime then
      ‖b n - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n / n else 0)
    {h : ℝ} (hh : h ∈ heights) :
    Tendsto (fun σ : ℝ => (∑' n : ℕ, if n.Prime then
      b n * Real.log n * (n : ℂ) ^ (-((σ : ℂ) + h * I)) else 0).re) (𝓝[>] 1) atTop := by
  have hh0 := heights_ne_zero hh
  obtain ⟨M2, hM2⟩ := etaPair_bounded i j hh0
  obtain ⟨M3, hM3⟩ := etaW_bounded i h
  obtain ⟨M4, hM4⟩ := etaW_bounded j h
  set R := ∑' n : ℕ, if n.Prime then
    ‖b n - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n / n else 0
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(M2 + M3 + M4 + R))
    (Wseries_re_tendsto hh))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
  set s : ℂ := (σ : ℂ) + h * I
  have hs : 1 < s.re := by simpa [s] using hσ.1
  have hW : ∀ n : ℕ, ‖((Wfun (Real.log n) : ℝ) : ℂ)‖ ≤ 1 * (1 + Real.log n) := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Wfun_pos _).le]
    linarith [Wfun_lt (Real.log n), log_nonneg_nat n]
  have h2 : ∀ n : ℕ, ‖((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) *
      Real.log n : ℝ) : ℂ)‖ ≤ 1 * (1 + Real.log n) := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_etaSeq, abs_etaSeq,
      abs_of_nonneg (log_nonneg_nat n)]
    linarith
  have h3 : ∀ a : ℕ, ∀ n : ℕ, ‖((etaSeq a (Nat.count Nat.Prime n) * wval n : ℝ) : ℂ)‖ ≤
      1 * (1 + Real.log n) := fun a n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_etaSeq,
      abs_of_nonneg (wval_nonneg n), one_mul, one_mul]
    exact wval_le n
  have hb5 : ∀ n : ℕ, ‖if n.Prime then (b n - ((tval i n * tval j n : ℝ) : ℂ)) * Real.log n *
      (n : ℂ) ^ (-s) else 0‖ ≤ if n.Prime then
      ‖b n - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n / n else 0 := fun n => by
    split_ifs with hp
    · have hc := norm_cpow_neg_le_inv hp.one_lt.le hs.le
      have hl := log_nonneg_nat n
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
      calc ‖b n - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n * ‖(n : ℂ) ^ (-s)‖ ≤
            ‖b n - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n * (1 / n) :=
            mul_le_mul_of_nonneg_left hc (mul_nonneg (norm_nonneg _) hl)
        _ = _ := by ring
    · simp
  have hS1 := summable_primeTerm hW hs
  have hS2 := summable_primeTerm h2 hs
  have hS3 := summable_primeTerm (h3 i) hs
  have hS4 := summable_primeTerm (h3 j) hs
  have hS5 := Summable.of_norm_bounded hb hb5
  have hsplit := fun n : ℕ => trace_split (b := b) (i := i) (j := j) (n := n) s
  rw [tsum_congr hsplit, Summable.tsum_add (((hS1.add hS2).add hS3).add hS4) hS5,
    Summable.tsum_add ((hS1.add hS2).add hS3) hS4, Summable.tsum_add (hS1.add hS2) hS3,
    Summable.tsum_add hS1 hS2]
  have hL : (∑' n : ℕ, if n.Prime then ((Wfun (Real.log n) : ℝ) : ℂ) * (n : ℂ) ^ (-s) else 0) =
      LSeries Wcoef s := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hp : n.Prime
    · rw [ite_eq_left hp, term_of_ne_zero hp.ne_zero, Wcoef, ite_eq_left hp, Complex.cpow_neg,
        div_eq_mul_inv]
    · rw [ite_eq_right hp]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [term_of_ne_zero hn.ne', Wcoef, ite_eq_right hp, zero_div]
  rw [hL]
  have e2 := hM2 σ hσ.1 hσ.2.le
  have e3 := hM3 σ hσ.1 hσ.2.le
  have e4 := hM4 σ hσ.1 hσ.2.le
  have e5 := tsum_of_norm_bounded hb.hasSum hb5
  simp only [Complex.add_re]
  have r2 := Complex.abs_re_le_norm (∑' n : ℕ, if n.Prime then
    (((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) *
      Real.log n : ℝ)) : ℂ) * (n : ℂ) ^ (-s) else 0)
  have r3 := Complex.abs_re_le_norm (∑' n : ℕ, if n.Prime then
    (((etaSeq i (Nat.count Nat.Prime n) * wval n : ℝ)) : ℂ) * (n : ℂ) ^ (-s) else 0)
  have r4 := Complex.abs_re_le_norm (∑' n : ℕ, if n.Prime then
    (((etaSeq j (Nat.count Nat.Prime n) * wval n : ℝ)) : ℂ) * (n : ℂ) ^ (-s) else 0)
  have r5 := Complex.abs_re_le_norm (∑' n : ℕ, if n.Prime then
    (b n - ((tval i n * tval j n : ℝ) : ℂ)) * Real.log n * (n : ℂ) ^ (-s) else 0)
  rw [abs_le] at r2 r3 r4 r5
  linarith [r2.1, r3.1, r4.1, r5.1]

end Selberg.Boundary
