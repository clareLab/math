module

public import B0042.ComplexModularFlow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0042

open Matrix Complex Statements

noncomputable section

section Constants

variable {K t₀ Δ : ℝ} {D : ℕ}

theorem sExp_pos (hΔ : 0 < Δ) (hD : 0 < D) : 0 < sExp Δ D :=
  lt_min (by norm_num) (div_pos hΔ (by positivity))

theorem sExp_le (Δ : ℝ) (D : ℕ) : sExp Δ D ≤ 1 / 8 := min_le_left _ _

theorem sExp_mul_le (hD : 0 < D) : 8 * D * sExp Δ D ≤ Δ := by
  have h := min_le_right (1 / 8 : ℝ) (Δ / (8 * D))
  have hD' : (0 : ℝ) < 8 * D := by positivity
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  calc 8 * D * sExp Δ D ≤ 8 * D * (Δ / (8 * D)) := mul_le_mul_of_nonneg_left h hD'.le
    _ = Δ := by field_simp

theorem tau_pos (hK : 0 < K) (ht₀ : t₀ ≠ 0) (hΔ : 0 < Δ) (hD : 0 < D) :
    0 < tau K t₀ Δ D := by
  have hs := sExp_pos hΔ hD
  refine lt_min (lt_min (div_pos (abs_pos.mpr ht₀) two_pos) (by positivity)) ?_
  refine div_pos (mul_pos hs hΔ) (mul_pos (mul_pos (by norm_num) hK) ?_)
  exact Real.rpow_pos_of_pos (by exact_mod_cast hD) _

theorem tau_le_pi (K t₀ Δ : ℝ) (D : ℕ) : tau K t₀ Δ D ≤ 1 / (4 * Real.pi) :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem tau_le_third (K t₀ Δ : ℝ) (D : ℕ) :
    tau K t₀ Δ D ≤ sExp Δ D * Δ / (4 * K * (D : ℝ) ^ sExp Δ D) :=
  min_le_right _ _

theorem gamma_eq (K t₀ Δ : ℝ) (D : ℕ) :
    gamma K t₀ Δ D =
      5 * (sExp Δ D * Δ / 4) * tau K t₀ Δ D * Real.exp (-(4 * Real.pi * |t₀|)) := by
  unfold gamma
  ring

theorem gamma_pos (hK : 0 < K) (ht₀ : t₀ ≠ 0) (hΔ : 0 < Δ) (hD : 0 < D) :
    0 < gamma K t₀ Δ D := by
  have hs := sExp_pos hΔ hD
  have hτ := tau_pos hK ht₀ hΔ hD
  unfold gamma
  positivity

theorem gap_le_quarter (hK : 0 < K) (ht₀ : t₀ ≠ 0) (hΔ : 0 < Δ) (hD : 0 < D) :
    gap K t₀ Δ D ≤ Δ / 4 := by
  have hs := sExp_pos hΔ hD
  have hs1 := sExp_le Δ D
  have hτ := tau_pos hK ht₀ hΔ hD
  have hτ1 := tau_le_pi K t₀ Δ D
  have hE : Real.exp (-(4 * Real.pi * |t₀|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hE0 := Real.exp_pos (-(4 * Real.pi * |t₀|))
  have hpi : 1 / (4 * Real.pi) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have h1 : sExp Δ D * tau K t₀ Δ D * Real.exp (-(4 * Real.pi * |t₀|)) ≤
      1 / 8 * (1 / 12) * 1 :=
    mul_le_mul (mul_le_mul hs1 (hτ1.trans hpi) hτ.le (by norm_num)) hE hE0.le (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 hΔ.le
  unfold gap gamma
  nlinarith

theorem radius_pos (hK : 0 < K) (ht₀ : t₀ ≠ 0) (hΔ : 0 < Δ) (hD : 0 < D) :
    0 < radius K t₀ Δ D := by
  have hτ := tau_pos hK ht₀ hΔ hD
  have hγ := gamma_pos hK ht₀ hΔ hD
  exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)

theorem radius_mul_sq (hK : 0 < K) :
    radius K t₀ Δ D * K ^ 2 ≤ gamma K t₀ Δ D / 4 := by
  have h : radius K t₀ Δ D ≤ gamma K t₀ Δ D / (4 * K ^ 2) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hK0 : K ≠ 0 := hK.ne'
  calc radius K t₀ Δ D * K ^ 2 ≤ gamma K t₀ Δ D / (4 * K ^ 2) * K ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg K)
    _ = gamma K t₀ Δ D / 4 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
        ring

theorem radius_mul_le (hK : 0 < K) : 2 * radius K t₀ Δ D * K ≤ 1 := by
  have h : radius K t₀ Δ D ≤ 1 / (2 * K) := min_le_right _ _
  have hK2 : 0 < 2 * K := by positivity
  calc 2 * radius K t₀ Δ D * K = radius K t₀ Δ D * (2 * K) := by ring
    _ ≤ 1 / (2 * K) * (2 * K) := mul_le_mul_of_nonneg_right h hK2.le
    _ = 1 := one_div_mul_cancel hK2.ne'

end Constants

section Scalar

variable {T : Type*} [Fintype T]

def lpNorm (s : ℝ) (y : T → ℝ) : ℝ := (∑ j, y j ^ (2 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2)

def shannon (p : T → ℝ) : ℝ := ∑ j, Real.negMulLog (p j)

theorem exp_le_one_add_mul_exp (w : ℝ) : Real.exp w ≤ 1 + w * Real.exp w := by
  have h := Real.add_one_le_exp (-w)
  have h2 : Real.exp (-w) * Real.exp w = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos w).le
  rw [h2] at h3
  linarith

theorem sq_le_exp {L : ℝ} (hL : 0 ≤ L) : L ^ 2 ≤ Real.exp (4 / 5 * L) := by
  have h1 := Real.add_one_le_exp (2 / 5 * L - 1)
  have he : Real.exp (2 / 5 * L) = Real.exp (2 / 5 * L - 1) * Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he1 := Real.exp_one_gt_d9
  have h2 : L ≤ Real.exp (2 / 5 * L) := by
    rw [he]
    have h3 : 2 / 5 * L ≤ Real.exp (2 / 5 * L - 1) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
    nlinarith
  have h4 : Real.exp (4 / 5 * L) = Real.exp (2 / 5 * L) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h4]
  exact pow_le_pow_left₀ hL h2 2

theorem rpow_le_renyi_term {p a : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1 / 5) : p ^ (1 - a) ≤ p + a * (Real.negMulLog p + a) := by
  rcases hp₀.eq_or_lt with h | hp
  · rw [← h, Real.zero_rpow (by linarith : (0 : ℝ) < 1 - a).ne', Real.negMulLog_zero]
    nlinarith
  have hlog : Real.log p ≤ 0 := Real.log_nonpos hp₀ hp₁
  have hpow : p ^ (1 - a) = p * Real.exp (a * -Real.log p) := by
    rw [Real.rpow_def_of_pos hp]
    have h2 : Real.exp (Real.log p * (1 - a)) =
        Real.exp (Real.log p) * Real.exp (a * -Real.log p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2, Real.exp_log hp]
  have hη : Real.negMulLog p = -Real.log p * p := by
    rw [Real.negMulLog]
    ring
  have hL : 0 ≤ -Real.log p := neg_nonneg.mpr hlog
  have h1 := exp_le_one_add_mul_exp (a * -Real.log p)
  have h3 : (-Real.log p) ^ 2 * p ^ (1 - a) ≤ 1 := by
    have hq : p ^ (1 - a) = Real.exp (-((1 - a) * -Real.log p)) := by
      rw [Real.rpow_def_of_pos hp]
      congr 1
      ring
    rw [hq]
    have hb : Real.exp (-((1 - a) * -Real.log p)) ≤ Real.exp (-(4 / 5 * -Real.log p)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) hL])
    have hc := sq_le_exp hL
    calc (-Real.log p) ^ 2 * Real.exp (-((1 - a) * -Real.log p))
        ≤ Real.exp (4 / 5 * -Real.log p) * Real.exp (-(4 / 5 * -Real.log p)) :=
          mul_le_mul hc hb (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE := Real.exp_pos (a * -Real.log p)
  have s1 : p ^ (1 - a) ≤ p + a * -Real.log p * p ^ (1 - a) := by
    rw [hpow]
    have := mul_le_mul_of_nonneg_left h1 hp₀
    linarith
  have s2 : -Real.log p * p ^ (1 - a) ≤
      -Real.log p * p + a * (-Real.log p) ^ 2 * p ^ (1 - a) := by
    rw [hpow]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hL hp₀)
    linarith
  have s3 := mul_le_mul_of_nonneg_left s2 ha₀
  have s4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha₀ ha₀)
  rw [hη]
  linarith

theorem rpow_sum_le_renyi (p : T → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1 / 8) :
    ∑ j, p j ^ (1 / (1 + 2 * s)) ≤
      1 + 2 * s / (1 + 2 * s) * (shannon p + 2 * s / (1 + 2 * s) * Fintype.card T) := by
  have h12 : 0 < 1 + 2 * s := by linarith
  have h12ne : 1 + 2 * s ≠ 0 := h12.ne'
  have ha₀ : 0 ≤ 2 * s / (1 + 2 * s) := by positivity
  have ha₁ : 2 * s / (1 + 2 * s) ≤ 1 / 5 := by
    rw [div_le_iff₀ h12]
    linarith
  have he : 1 / (1 + 2 * s) = 1 - 2 * s / (1 + 2 * s) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self h12ne]
  have hp1 : ∀ j, p j ≤ 1 := fun j => by
    have := Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j)
    rwa [hsum] at this
  calc ∑ j, p j ^ (1 / (1 + 2 * s))
      ≤ ∑ j, (p j + 2 * s / (1 + 2 * s) *
          (Real.negMulLog (p j) + 2 * s / (1 + 2 * s))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [he]
        exact rpow_le_renyi_term (hp j) (hp1 j) ha₀ ha₁
    _ = 1 + 2 * s / (1 + 2 * s) * (shannon p + 2 * s / (1 + 2 * s) * Fintype.card T) := by
        rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, shannon]
        ring

theorem log_lpNorm_sqrt_le (p : T → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1 / 8) :
    Real.log (lpNorm s fun j => Real.sqrt (p j)) ≤ s * (shannon p + 2 * s * Fintype.card T) := by
  have h12 : 0 < 1 + 2 * s := by linarith
  have h12ne : 1 + 2 * s ≠ 0 := h12.ne'
  have hsq : ∀ j, Real.sqrt (p j) ^ (2 / (1 + 2 * s)) = p j ^ (1 / (1 + 2 * s)) := fun j => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hp j)]
    congr 1
    ring
  have hX : 0 < ∑ j, p j ^ (1 / (1 + 2 * s)) := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
      by_contra h
      have h' : ∀ j, p j ≤ 0 := fun j => not_lt.mp fun hj => h ⟨j, hj⟩
      have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => h' j
      linarith
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hj _)
      (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hp k) _) (Finset.mem_univ j))
  have hR := rpow_sum_le_renyi p hp hsum hs₀ hs₁
  have hlog := Real.log_le_sub_one_of_pos hX
  have ha : (1 + 2 * s) / 2 * (2 * s / (1 + 2 * s)) = s := by
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  have hD : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  have ha2 : 2 * s / (1 + 2 * s) ≤ 2 * s := div_le_self (by positivity) (by linarith)
  unfold lpNorm
  simp only [hsq]
  rw [Real.log_rpow hX]
  calc (1 + 2 * s) / 2 * Real.log (∑ j, p j ^ (1 / (1 + 2 * s)))
      ≤ (1 + 2 * s) / 2 * (2 * s / (1 + 2 * s) *
          (shannon p + 2 * s / (1 + 2 * s) * Fintype.card T)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = s * (shannon p + 2 * s / (1 + 2 * s) * Fintype.card T) := by
        rw [← mul_assoc, ha]
    _ ≤ s * (shannon p + 2 * s * Fintype.card T) := by
        refine mul_le_mul_of_nonneg_left ?_ hs₀.le
        have := mul_le_mul_of_nonneg_right ha2 hD
        linarith

theorem lpNorm_le_add (y y' : T → ℝ) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, 0 ≤ y' j) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1 / 8) :
    lpNorm s y ≤
      lpNorm s y' + (Fintype.card T : ℝ) ^ s * Real.sqrt (∑ j, (y j - y' j) ^ 2) := by
  have h12 : 0 < 1 + 2 * s := by linarith
  have h12ne : 1 + 2 * s ≠ 0 := h12.ne'
  have hsne : s ≠ 0 := hs₀.ne'
  have hq1 : 1 ≤ 2 / (1 + 2 * s) := by
    rw [le_div_iff₀ h12]
    linarith
  have hq0 : 0 < 2 / (1 + 2 * s) := by positivity
  have hinv : 1 / (2 / (1 + 2 * s)) = (1 + 2 * s) / 2 := one_div_div _ _
  have hmono : lpNorm s y ≤
      (∑ j, (y' j + |y j - y' j|) ^ (2 / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s))) := by
    unfold lpNorm
    rw [hinv]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hy j) _) ?_
      (by positivity)
    refine Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (hy j) ?_ hq0.le
    have := le_abs_self (y j - y' j)
    linarith
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := y')
    (g := fun j => |y j - y' j|) hq1 (fun j _ => hy' j) (fun j _ => abs_nonneg _)
  have hdim : (∑ j, |y j - y' j| ^ (2 / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s))) ≤
      (Fintype.card T : ℝ) ^ s * Real.sqrt (∑ j, (y j - y' j) ^ 2) := by
    have hPQ : Real.HolderConjugate (1 + 2 * s) ((1 + 2 * s) / (2 * s)) :=
      ⟨by rw [inv_div, inv_one, ← one_div, ← add_div, div_self h12ne], h12,
        by positivity⟩
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun j => |y j - y' j| ^ (2 / (1 + 2 * s))) (g := fun _ => (1 : ℝ)) hPQ
      (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => zero_le_one)
    have e1 : ∀ j, (|y j - y' j| ^ (2 / (1 + 2 * s))) ^ (1 + 2 * s) = (y j - y' j) ^ 2 :=
      fun j => by
        rw [← Real.rpow_mul (abs_nonneg _), show 2 / (1 + 2 * s) * (1 + 2 * s) = 2 by
          field_simp, Real.rpow_two, sq_abs]
    simp only [mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e1,
      one_div_div] at hH
    have hS0 : 0 ≤ ∑ j, (y j - y' j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hD0 : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
    have ex1 : 1 / (1 + 2 * s) * ((1 + 2 * s) / 2) = 1 / 2 := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    have ex2 : 2 * s / (1 + 2 * s) * ((1 + 2 * s) / 2) = s := by
      rw [div_mul_div_comm, div_eq_iff (by positivity)]
      ring
    calc (∑ j, |y j - y' j| ^ (2 / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s)))
        ≤ ((∑ j, (y j - y' j) ^ 2) ^ (1 / (1 + 2 * s)) *
            (Fintype.card T : ℝ) ^ (2 * s / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s))) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
            hH (by positivity)
      _ = (Fintype.card T : ℝ) ^ s * Real.sqrt (∑ j, (y j - y' j) ^ 2) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hS0 _) (Real.rpow_nonneg hD0 _),
            ← Real.rpow_mul hS0, ← Real.rpow_mul hD0, hinv, ex1, ex2, Real.sqrt_eq_rpow]
          exact mul_comm _ _
  have hy'eq : (∑ j, y' j ^ (2 / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s))) = lpNorm s y' := by
    unfold lpNorm
    rw [hinv]
  calc lpNorm s y
      ≤ (∑ j, (y' j + |y j - y' j|) ^ (2 / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s))) := hmono
    _ ≤ (∑ j, y' j ^ (2 / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s))) +
          (∑ j, |y j - y' j| ^ (2 / (1 + 2 * s))) ^ (1 / (2 / (1 + 2 * s))) := hmink
    _ ≤ lpNorm s y' + (Fintype.card T : ℝ) ^ s * Real.sqrt (∑ j, (y j - y' j) ^ 2) := by
        rw [hy'eq]
        linarith

theorem one_le_lpNorm (y : T → ℝ) (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∀ j, y j ≤ 1)
    (hsum : ∑ j, y j ^ 2 = 1) {s : ℝ} (hs₀ : 0 < s) : 1 ≤ lpNorm s y := by
  have h12 : 0 < 1 + 2 * s := by linarith
  have hq : 2 / (1 + 2 * s) ≤ 2 := by
    rw [div_le_iff₀ h12]
    linarith
  have hge : ∑ j, y j ^ 2 ≤ ∑ j, y j ^ (2 / (1 + 2 * s)) :=
    Finset.sum_le_sum fun j _ => by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' (hy₀ j) (hy₁ j) (by positivity) hq
  unfold lpNorm
  exact Real.one_le_rpow (by linarith) (by positivity)

theorem log_add_le {N ε : ℝ} (hN : 1 ≤ N) (hε : 0 ≤ ε) :
    Real.log (N + ε) ≤ Real.log N + ε := by
  have hN0 : 0 < N := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (N + ε) / N by positivity)
  rw [Real.log_div (by linarith : (0 : ℝ) < N + ε).ne' hN0.ne'] at h
  have h2 : (N + ε) / N - 1 = ε / N := by
    rw [div_sub_one hN0.ne']
    ring
  have h3 : ε / N ≤ ε := div_le_self hε hN
  linarith

end Scalar

variable {V T₁ T₂ T₃ T₄ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
  [Fintype T₃] [DecidableEq T₃] [Fintype T₄]

def bornProb (e : T₃ × T₄ ≃ V) (b : T₃ → T₃ → ℂ) (φ : V → ℂ) (j : T₃) : ℝ := sqNorm (coef e b φ j)

omit [Fintype V] [DecidableEq T₃] in
theorem bornProb_complexModularFlow_I (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) (ψ : V → ℂ)
    (b : T₃ → T₃ → ℂ) (t : ℝ) :
    bornProb eY b (complexModularFlow e ψ (t * I)) = bornProb eY b (modularFlow e ψ t) := by
  funext j
  rw [bornProb, bornProb, complexModularFlow_I, coef_smul, sqNorm_smul, norm_cexp_mul_I, one_pow,
    one_mul]

theorem sum_bornProb_complexModularFlow (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {b : T₃ → T₃ → ℂ} (hb : IsONB b) (u : ℝ) :
    ∑ j, bornProb eY b (complexModularFlow e ψ (u * I)) j = 1 := by
  show ∑ j, sqNorm (coef eY b (complexModularFlow e ψ (u * I)) j) = 1
  rw [sum_sqNorm_coef hb eY]
  exact sqNorm_complexModularFlow_I e hψ u

theorem one_le_lpNorm_complexModularFlow (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {b : T₃ → T₃ → ℂ} (hb : IsONB b) {s : ℝ} (hs₀ : 0 < s) (u : ℝ) :
    1 ≤ lpNorm s fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (u * I)) j) := by
  have hp1 := sum_bornProb_complexModularFlow e eY hψ hb u
  refine one_le_lpNorm _ (fun j => Real.sqrt_nonneg _) (fun j => ?_) ?_ hs₀
  · have h1 : bornProb eY b (complexModularFlow e ψ (u * I)) j ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun k _ => sqNorm_nonneg _) (Finset.mem_univ j)
    calc Real.sqrt (bornProb eY b (complexModularFlow e ψ (u * I)) j) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  · rw [← hp1]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (sqNorm_nonneg _)

theorem log_lpNorm_interval (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K t₀ Δ : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig e ψ) K)
    {b : T₃ → T₃ → ℂ} (hb : IsONB b) (h : ℝ) (hΔ : 0 < Δ)
    (hdrop : shannon (bornProb eY b (modularFlow e ψ t₀)) ≤ h - Δ) (t : ℝ)
    (ht : |t - t₀| ≤ tau K t₀ Δ (Fintype.card T₃)) :
    Real.log (lpNorm (sExp Δ (Fintype.card T₃))
      fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j)) ≤
      sExp Δ (Fintype.card T₃) * (h - Δ / 2) := by
  have hDpos : 0 < Fintype.card T₃ := card_pos_of_unit eY hψ
  have hs₀ : 0 < sExp Δ (Fintype.card T₃) := sExp_pos hΔ hDpos
  have hs₁ : sExp Δ (Fintype.card T₃) ≤ 1 / 8 := sExp_le Δ _
  have hsD : 8 * (Fintype.card T₃ : ℝ) * sExp Δ (Fintype.card T₃) ≤ Δ := sExp_mul_le hDpos
  have hτ := tau_le_third K t₀ Δ (Fintype.card T₃)
  have hstep : Real.log (lpNorm (sExp Δ (Fintype.card T₃))
      fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t₀ * I)) j)) ≤
      sExp Δ (Fintype.card T₃) * (h - Δ + Δ / 4) := by
    have h1 := log_lpNorm_sqrt_le (bornProb eY b (complexModularFlow e ψ (t₀ * I)))
      (fun j => sqNorm_nonneg _) (sum_bornProb_complexModularFlow e eY hψ hb t₀) hs₀ hs₁
    rw [bornProb_complexModularFlow_I] at h1
    rw [bornProb_complexModularFlow_I]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hs₀.le)
    nlinarith
  have hdiff : Real.sqrt (∑ j, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) -
      Real.sqrt (bornProb eY b (complexModularFlow e ψ (t₀ * I)) j)) ^ 2) ≤ K * |t - t₀| := by
    have h1 : ∑ j, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) -
        Real.sqrt (bornProb eY b (complexModularFlow e ψ (t₀ * I)) j)) ^ 2 ≤
        sqNorm (complexModularFlow e ψ (t * I) - complexModularFlow e ψ (t₀ * I)) := by
      rw [← sum_sqNorm_coef hb eY]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := abs_sqrt_sqNorm_sub_le (coef eY b (complexModularFlow e ψ (t * I)) j)
        (coef eY b (complexModularFlow e ψ (t₀ * I)) j)
      rw [← coef_sub] at h2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs, Real.sq_sqrt (sqNorm_nonneg _)] at h3
      exact h3
    have h4 := sqNorm_complexModularFlow_I_sub e hψ hK t t₀
    calc Real.sqrt (∑ j, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) -
          Real.sqrt (bornProb eY b (complexModularFlow e ψ (t₀ * I)) j)) ^ 2)
        ≤ Real.sqrt (K ^ 2 * (t - t₀) ^ 2) := Real.sqrt_le_sqrt (h1.trans h4)
      _ = K * |t - t₀| := by
          rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hKpos.le, Real.sqrt_sq_eq_abs]
  have hmink := lpNorm_le_add
    (fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j))
    (fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t₀ * I)) j))
    (fun j => Real.sqrt_nonneg _) (fun j => Real.sqrt_nonneg _) hs₀ hs₁
  have hone := one_le_lpNorm_complexModularFlow e eY hψ hb hs₀ t₀
  have hone' := one_le_lpNorm_complexModularFlow e eY hψ hb hs₀ t
  have hDs : 0 ≤ (Fintype.card T₃ : ℝ) ^ sExp Δ (Fintype.card T₃) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDs' : 0 < (Fintype.card T₃ : ℝ) ^ sExp Δ (Fintype.card T₃) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hDpos) _
  have hlip : (Fintype.card T₃ : ℝ) ^ sExp Δ (Fintype.card T₃) * (K * |t - t₀|) ≤
      sExp Δ (Fintype.card T₃) * Δ / 4 := by
    have h1 := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hKpos) hDs')).mp
      (ht.trans hτ)
    linarith
  have hN : lpNorm (sExp Δ (Fintype.card T₃))
      (fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j)) ≤
      lpNorm (sExp Δ (Fintype.card T₃))
        (fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t₀ * I)) j)) +
      (Fintype.card T₃ : ℝ) ^ sExp Δ (Fintype.card T₃) * (K * |t - t₀|) :=
    hmink.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff hDs))
  have hlog1 := Real.log_le_log (by linarith) hN
  have hlog2 := log_add_le hone (mul_nonneg hDs (mul_nonneg hKpos.le (abs_nonneg (t - t₀))))
  linarith

end

end B0042
