module

public import SelbergDefinitions.Reflection.UBound
public import SelbergOrthogonality.Reflection.Map

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

lemma one_add_log_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have h3 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
  nlinarith

lemma summable_tsum_tsum_le {f : Nat.Primes → ℕ → ℂ} {c : ℝ} {w : Nat.Primes → ℝ} {v : ℕ → ℝ}
    (hw : Summable w) (hv : Summable v)
    (h : ∀ p k, ‖f p k‖ ≤ c * w p * v k) :
    (∀ p, Summable (f p)) ∧ Summable (fun p => ∑' k, f p k) ∧
      ‖∑' p, ∑' k, f p k‖ ≤ c * (∑' p, w p) * (∑' k, v k) := by
  have hin : ∀ p, Summable (fun k => ‖f p k‖) := fun p =>
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (h p) (hv.mul_left (c * w p))
  have hinb : ∀ p, ‖∑' k, f p k‖ ≤ c * w p * ∑' k, v k := by
    intro p
    refine (norm_tsum_le_tsum_norm (hin p)).trans ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (h p) (hin p) (hv.mul_left _)
  have hout : Summable (fun p => ‖∑' k, f p k‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hinb
      ((hw.mul_left c).mul_right (∑' k, v k))
  refine ⟨fun p => (hin p).of_norm, hout.of_norm, ?_⟩
  refine (norm_tsum_le_tsum_norm hout).trans ?_
  calc ∑' p, ‖∑' k, f p k‖ ≤ ∑' p, c * w p * ∑' k, v k :=
        Summable.tsum_le_tsum hinb hout ((hw.mul_left c).mul_right _)
    _ = c * (∑' p, w p) * (∑' k, v k) := by
        rw [tsum_mul_right, tsum_mul_left]

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def Admissible (T : Nat.Primes → ℝ) : Prop := ∀ p, |T p| ≤ A.τ p ∧ |T p| ≤ A.P.ts

lemma a_gt : 1 / 4 < A.a := by unfold a; linarith [A.P.θ_lt]

lemma a_le : A.a ≤ 3 / 8 := by unfold a; linarith [A.P.θ_pos]

lemma four_a_gt : 1 < 4 * A.a := by linarith [A.a_gt]

lemma θ_sub_le : A.P.θ - 1 / 2 ≤ -A.a := by unfold a; linarith [A.P.θ_lt]

lemma ρ_pos : 0 < A.ρ := Real.rpow_pos_of_pos two_pos _

lemma ρ_lt_one : A.ρ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [A.a_gt])

lemma half_le_ρ : 1 / 2 ≤ A.ρ := by
  unfold ρ
  have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-A.a) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [A.a_le])
  rw [Real.rpow_neg_one] at this
  linarith

lemma w_nonneg (p : Nat.Primes) : 0 ≤ A.w p := by
  have h2 := prime_two_le p
  unfold w
  have h : 0 ≤ 1 + Real.log p := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ p)]
  exact mul_nonneg (pow_nonneg h 3) (Real.rpow_nonneg (by linarith) _)

lemma v_nonneg (k : ℕ) : 0 ≤ A.v k := by
  unfold v
  have := A.ρ_pos
  positivity

lemma one_le_kpow (k : ℕ) : 1 ≤ ((k : ℝ) + 3) ^ A.P.CL :=
  Real.one_le_rpow (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith [A.P.CL_ge])

lemma ρpow_le_v (k : ℕ) : A.ρ ^ k ≤ A.v k := by
  unfold v
  have := A.one_le_kpow k
  have := pow_nonneg A.ρ_pos.le k
  nlinarith

lemma w_summable : Summable A.w := by
  set ε := (4 * A.a - 1) / 6 with hε
  have hε0 : 0 < ε := by have := A.four_a_gt; rw [hε]; linarith
  have hs : Summable (fun p : Nat.Primes => (1 + 1 / ε) ^ 3 * (p : ℝ) ^ (3 * ε - 4 * A.a)) :=
    (Nat.Primes.summable_rpow.mpr (by rw [hε]; linarith [A.four_a_gt])).mul_left _
  refine Summable.of_nonneg_of_le A.w_nonneg (fun p => ?_) hs
  have hp1 : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 := one_add_log_le hp1 hε0
  have h0 : 0 ≤ 1 + Real.log p := by linarith [Real.log_nonneg hp1]
  unfold w
  calc (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a))
      ≤ ((1 + 1 / ε) * (p : ℝ) ^ ε) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) := by
        gcongr
    _ = (1 + 1 / ε) ^ 3 * (p : ℝ) ^ (3 * ε - 4 * A.a) := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul hp0.le, mul_assoc,
          ← Real.rpow_add hp0]
        push_cast
        ring_nf

lemma v_summable : Summable A.v := by
  set N := ⌈A.P.CL⌉₊
  have hρ := A.ρ_pos
  have hs0 : Summable (fun n : ℕ => ((n : ℝ)) ^ N * A.ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one N (by rw [Real.norm_of_nonneg hρ.le]; exact A.ρ_lt_one)
  have hs1 : Summable (fun k : ℕ => ((k + 3 : ℕ) : ℝ) ^ N * A.ρ ^ (k + 3)) :=
    (summable_nat_add_iff 3).mpr hs0
  have hs2 : Summable (fun k : ℕ => (A.ρ ^ 3)⁻¹ * (((k + 3 : ℕ) : ℝ) ^ N * A.ρ ^ (k + 3))) :=
    hs1.mul_left _
  refine Summable.of_nonneg_of_le A.v_nonneg (fun k => ?_) hs2
  unfold v
  have hk : (1 : ℝ) ≤ (k : ℝ) + 3 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 : ((k : ℝ) + 3) ^ A.P.CL ≤ ((k : ℝ) + 3) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  have h2 : (A.ρ ^ 3)⁻¹ * (((k + 3 : ℕ) : ℝ) ^ N * A.ρ ^ (k + 3)) = ((k : ℝ) + 3) ^ N * A.ρ ^ k := by
    push_cast
    rw [pow_add]
    field_simp
  rw [h2]
  gcongr

lemma τ_le (p : Nat.Primes) : A.τ p ≤ Real.log p * (p : ℝ) ^ (-A.a) := by
  unfold τ
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p]) A.θ_sub_le)
    (Real.log_nonneg (by linarith [prime_two_le p]))

lemma norm_cpow_le (p : Nat.Primes) (k : ℕ) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ ≤ (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) := by
  rw [norm_prime_cpow]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p])
  have hre : (-(((k : ℂ) + 2) * (1 / 2 + z))).re = -(((k : ℝ) + 2) * (1 / 2 + z.re)) := by
    simp
  rw [hre]
  have : A.a ≤ 1 / 2 + z.re := by unfold lo at hz; unfold a; linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  nlinarith

lemma prime_rpow_le_two (p : Nat.Primes) {x : ℝ} (hx : 0 ≤ x) :
    (p : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-x) :=
  Real.rpow_le_rpow_of_nonpos two_pos (prime_two_le p) (by linarith)

lemma Uterm_norm_eq (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k‖ ≤ |A.S.s p (k + 2) (T p)| *
      ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) := by
  unfold Uterm
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hk : ‖((k : ℂ) + 2)‖ = (k : ℝ) + 2 := by
    rw [show ((k : ℂ) + 2) = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hk]
  have hv : ‖A.X.val i p‖ ^ (k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (A.X.val_norm i p)
  have hd : 0 < (k : ℝ) + 2 := by positivity
  gcongr
  calc |A.S.s p (k + 2) (T p)| * ‖A.X.val i p‖ ^ (k + 2) ≤ |A.S.s p (k + 2) (T p)| * 1 := by
        gcongr
    _ = _ := mul_one _

lemma rpow_neg_a_le_one (p : Nat.Primes) : (p : ℝ) ^ (-A.a) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [prime_two_le p]) (by linarith [A.a_gt])

lemma rpow_k_eq (p : Nat.Primes) (k : ℕ) :
    (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) = ((p : ℝ) ^ (-A.a)) ^ (k + 2) := by
  rw [← Real.rpow_natCast ((p : ℝ) ^ (-A.a)) (k + 2), ← Real.rpow_mul (prime_pos p).le]
  push_cast; ring_nf

lemma rpow_four_eq (p : Nat.Primes) :
    ((p : ℝ) ^ (-A.a)) ^ 4 = (p : ℝ) ^ (-(4 * A.a)) := by
  rw [← Real.rpow_natCast ((p : ℝ) ^ (-A.a)) 4, ← Real.rpow_mul (prime_pos p).le]
  push_cast; ring_nf

lemma rpow_k_le (p : Nat.Primes) {k : ℕ} (hk : 2 ≤ k) :
    (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) ≤ (p : ℝ) ^ (-(4 * A.a)) * A.ρ ^ (k - 2) := by
  have hp0 := prime_pos p
  have e : (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) =
      (p : ℝ) ^ (-(4 * A.a)) * (p : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) * A.a)) := by
    rw [← Real.rpow_add hp0]; congr 1; push_cast [Nat.cast_sub hk]; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp0.le _)
  unfold ρ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (p : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) * A.a)) ≤ (2 : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) * A.a)) :=
        prime_rpow_le_two p (by have := A.a_gt; positivity)
    _ = _ := by ring_nf

lemma ρ_sub_two_le {k : ℕ} (hk : 2 ≤ k) : A.ρ ^ (k - 2) ≤ 4 * A.ρ ^ k := by
  have e : A.ρ ^ k = A.ρ ^ (k - 2) * A.ρ ^ 2 := by rw [← pow_add]; congr 1; omega
  rw [e]
  have h := A.half_le_ρ
  have h0 : 0 ≤ A.ρ ^ (k - 2) := pow_nonneg A.ρ_pos.le _
  have h2 : 1 / 4 ≤ A.ρ ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

lemma one_le_four_ρ {k : ℕ} (hk : k < 2) : 1 ≤ 4 * A.ρ ^ k := by
  have := A.half_le_ρ
  interval_cases k
  · norm_num
  · simp; linarith

lemma w_ge (p : Nat.Primes) : (p : ℝ) ^ (-(4 * A.a)) ≤ A.w p := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith [prime_two_le p])
  unfold w
  have h1 : 1 ≤ (1 + Real.log p) ^ 3 := one_le_pow₀ (by linarith)
  have h0 : 0 ≤ (p : ℝ) ^ (-(4 * A.a)) := Real.rpow_nonneg (prime_pos p).le _
  nlinarith

lemma Uterm_bound {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k‖ ≤ 4 * (1 + A.P.CL) * A.w p * A.v k := by
  have hp2 := prime_two_le p
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hc := A.norm_cpow_le p k hz
  have hb := A.Uterm_norm_eq T i z p k
  have hτ := A.τ_le p
  have hT1 := (hT p).1
  have hT2 := (hT p).2
  have hw0 := A.w_nonneg p
  have hvk := A.ρpow_le_v k
  have hCL := A.P.CL_ge
  have hpa : 0 ≤ (p : ℝ) ^ (-A.a) := Real.rpow_nonneg hp0.le _
  have hpa1 := A.rpow_neg_a_le_one p
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hn0 : 0 ≤ ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ := norm_nonneg _
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hs : |A.S.s p (k + 2) (T p)| ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) := by
      rw [A.S.s_low p (k + 2) (T p) (by omega) (by omega) hT2, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hT1.trans hτ) _
    have hmain : |A.S.s p (k + 2) (T p)| * ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ ≤
        (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) := by
      calc _ ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) * ((p : ℝ) ^ (-A.a)) ^ (k + 2) := by
            rw [← A.rpow_k_eq]; exact mul_le_mul hs hc hn0 (by positivity)
        _ = (Real.log p) ^ (k + 2) * ((p : ℝ) ^ (-A.a)) ^ (2 * (k + 2)) := by ring
        _ ≤ (1 + Real.log p) ^ 3 * ((p : ℝ) ^ (-A.a)) ^ 4 := by
            apply mul_le_mul _ (pow_le_pow_of_le_one hpa hpa1 (by omega)) (by positivity)
              (by positivity)
            calc (Real.log p) ^ (k + 2) ≤ (1 + Real.log p) ^ (k + 2) := by
                  gcongr; linarith
              _ ≤ (1 + Real.log p) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
        _ = (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) := by rw [A.rpow_four_eq]
    have h4v : 1 ≤ 4 * A.v k := le_trans (A.one_le_four_ρ hk) (by linarith)
    calc ‖A.Uterm T i z p k‖ ≤ (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) / ((k : ℝ) + 2) :=
          hb.trans (div_le_div_of_nonneg_right hmain hk2.le)
      _ ≤ A.w p := div_le_self (by unfold w at hw0; exact hw0) (by linarith)
      _ = A.w p * 1 * 1 := by ring
      _ ≤ A.w p * (4 * A.v k) * (1 + A.P.CL) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h4v hw0) (by linarith) zero_le_one
          positivity
      _ = 4 * (1 + A.P.CL) * A.w p * A.v k := by ring
  · have hs : |A.S.s p (k + 2) (T p)| ≤ A.P.CL := A.S.s_bound p (k + 2) (T p) (by omega) hT2
    have hpk := A.rpow_k_le p hk
    have hρk2 := A.ρ_sub_two_le hk
    have hw1 := A.w_ge p
    have hP4 : 0 ≤ (p : ℝ) ^ (-(4 * A.a)) := Real.rpow_nonneg hp0.le _
    calc ‖A.Uterm T i z p k‖ ≤ A.P.CL * ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) :=
          hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn0) hk2.le)
      _ ≤ A.P.CL * ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ :=
          div_le_self (by positivity) (by linarith)
      _ ≤ A.P.CL * ((p : ℝ) ^ (-(4 * A.a)) * (4 * A.ρ ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact hc.trans (hpk.trans (mul_le_mul_of_nonneg_left hρk2 hP4))
      _ = 4 * A.P.CL * (p : ℝ) ^ (-(4 * A.a)) * A.ρ ^ k := by ring
      _ ≤ 4 * (1 + A.P.CL) * A.w p * A.v k := by
          gcongr
          · exact pow_nonneg A.ρ_pos.le k
          · linarith

lemma Uterm_sub_norm_eq (T T' : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| *
      ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) := by
  have e : A.Uterm T i z p k - A.Uterm T' i z p k =
      ((A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p) : ℝ) : ℂ) * A.X.val i p ^ (k + 2) *
        (p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z))) / ((k : ℂ) + 2) := by
    unfold Uterm; push_cast; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hk : ‖((k : ℂ) + 2)‖ = (k : ℝ) + 2 := by
    rw [show ((k : ℂ) + 2) = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hk]
  have hv : ‖A.X.val i p‖ ^ (k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (A.X.val_norm i p)
  have hd : 0 < (k : ℝ) + 2 := by positivity
  gcongr
  calc _ * ‖A.X.val i p‖ ^ (k + 2) ≤ |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| * 1 := by
        gcongr
    _ = _ := mul_one _

lemma Uterm_sub_bound {T T' : Nat.Primes → ℝ} (hT : A.Admissible T) (hT' : A.Admissible T') {lam : ℝ}
    (hl : ∀ p, |T p - T' p| ≤ lam * A.τ p) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ lam * (4 * (1 + A.P.CL) * A.w p * A.v k) := by
  have hp2 := prime_two_le p
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hc := A.norm_cpow_le p k hz
  have hb := A.Uterm_sub_norm_eq T T' i z p k
  have hτ := A.τ_le p
  have hτ0 := A.τ_nonneg p
  have hT1 := (hT p).1
  have hT2 := (hT p).2
  have hT1' := (hT' p).1
  have hT2' := (hT' p).2
  have hlp := hl p
  have hlam : 0 ≤ lam := by
    have := (abs_nonneg (T p - T' p)).trans hlp
    exact nonneg_of_mul_nonneg_left this (A.τ_pos p)
  have hw0 := A.w_nonneg p
  have hvk := A.ρpow_le_v k
  have hCL := A.P.CL_ge
  have hpa : 0 ≤ (p : ℝ) ^ (-A.a) := Real.rpow_nonneg hp0.le _
  have hpa1 := A.rpow_neg_a_le_one p
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hn0 : 0 ≤ ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ := norm_nonneg _
  have hτL : A.τ p ≤ Real.log p * (p : ℝ) ^ (-A.a) := hτ
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hs : |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| ≤
        lam * (k + 2) * (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) := by
      rw [A.S.s_low p (k + 2) (T p) (by omega) (by omega) hT2,
        A.S.s_low p (k + 2) (T' p) (by omega) (by omega) hT2']
      have hL : 0 ≤ Real.log p * (p : ℝ) ^ (-A.a) := mul_nonneg hlog hpa
      have ha1 : |T p| ≤ Real.log p * (p : ℝ) ^ (-A.a) := hT1.trans hτL
      have ha2 : |T' p| ≤ Real.log p * (p : ℝ) ^ (-A.a) := hT1'.trans hτL
      have hd : |T p - T' p| ≤ lam * (Real.log p * (p : ℝ) ^ (-A.a)) :=
        hlp.trans (mul_le_mul_of_nonneg_left hτL hlam)
      interval_cases k
      · have e : T p ^ (0 + 2) - T' p ^ (0 + 2) = (T p - T' p) * (T p + T' p) := by ring
        rw [e, abs_mul]
        calc |T p - T' p| * |T p + T' p| ≤ (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
              (2 * (Real.log p * (p : ℝ) ^ (-A.a))) := by
              apply mul_le_mul hd _ (abs_nonneg _) (by positivity)
              calc |T p + T' p| ≤ |T p| + |T' p| := abs_add_le _ _
                _ ≤ _ := by linarith
          _ = _ := by push_cast; ring
      · have e : T p ^ (1 + 2) - T' p ^ (1 + 2) =
            (T p - T' p) * (T p ^ 2 + T p * T' p + T' p ^ 2) := by ring
        rw [e, abs_mul]
        calc |T p - T' p| * |T p ^ 2 + T p * T' p + T' p ^ 2| ≤
              (lam * (Real.log p * (p : ℝ) ^ (-A.a))) * (3 * (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2) := by
              apply mul_le_mul hd _ (abs_nonneg _) (by positivity)
              have hq : 0 ≤ T p ^ 2 + T p * T' p + T' p ^ 2 := by
                nlinarith [sq_nonneg (T p + T' p), sq_nonneg (T p), sq_nonneg (T' p)]
              rw [abs_of_nonneg hq]
              have hm : T p * T' p ≤ |T p| * |T' p| := by rw [← abs_mul]; exact le_abs_self _
              have hm2 : |T p| * |T' p| ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2 := by
                rw [sq]; exact mul_le_mul ha1 ha2 (abs_nonneg _) hL
              have h1 : T p ^ 2 ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
              have h2 : T' p ^ 2 ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha2 2
              linarith
          _ = _ := by push_cast; ring
    have hmain : |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| *
        ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) ≤
        lam * ((1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a))) := by
      rw [div_le_iff₀ hk2]
      calc _ ≤ lam * (k + 2) * (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) *
            ((p : ℝ) ^ (-A.a)) ^ (k + 2) := by
            rw [← A.rpow_k_eq]; exact mul_le_mul hs hc hn0 (by positivity)
        _ = lam * (k + 2) * ((Real.log p) ^ (k + 2) * ((p : ℝ) ^ (-A.a)) ^ (2 * (k + 2))) := by ring
        _ ≤ lam * (k + 2) * ((1 + Real.log p) ^ 3 * ((p : ℝ) ^ (-A.a)) ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlam hk2.le)
            apply mul_le_mul _ (pow_le_pow_of_le_one hpa hpa1 (by omega)) (by positivity)
              (by positivity)
            calc (Real.log p) ^ (k + 2) ≤ (1 + Real.log p) ^ (k + 2) := by
                  gcongr; linarith
              _ ≤ (1 + Real.log p) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
        _ = _ := by rw [A.rpow_four_eq]; ring
    have h4v : 1 ≤ 4 * A.v k := le_trans (A.one_le_four_ρ hk) (by linarith)
    calc ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ lam * A.w p := hb.trans hmain
      _ = lam * (A.w p * 1 * 1) := by ring
      _ ≤ lam * (A.w p * (4 * A.v k) * (1 + A.P.CL)) := by
          apply mul_le_mul_of_nonneg_left _ hlam
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4v hw0) (by linarith) zero_le_one
            (mul_nonneg hw0 (by linarith))
      _ = lam * (4 * (1 + A.P.CL) * A.w p * A.v k) := by ring
  · have hs : |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| ≤
        A.P.CL * ((k : ℝ) + 3) ^ A.P.CL * (lam * (Real.log p * (p : ℝ) ^ (-A.a))) := by
      have := A.S.s_lip p (k + 2) (T p) (T' p) (by omega) hT2 hT2'
      push_cast at this
      rw [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ ?_)
      · exact hlp.trans (mul_le_mul_of_nonneg_left hτL hlam)
      · have := A.one_le_kpow k; nlinarith
    have hpk := A.rpow_k_le p hk
    have hρk2 := A.ρ_sub_two_le hk
    have hw1 := A.w_ge p
    have hP4 : 0 ≤ (p : ℝ) ^ (-(4 * A.a)) := Real.rpow_nonneg hp0.le _
    have hlogw : Real.log p * (p : ℝ) ^ (-A.a) * (p : ℝ) ^ (-(4 * A.a)) ≤ A.w p := by
      unfold w
      apply mul_le_mul_of_nonneg_right _ hP4
      calc Real.log p * (p : ℝ) ^ (-A.a) ≤ Real.log p * 1 := by gcongr
        _ ≤ (1 + Real.log p) ^ 3 := by
            nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + Real.log p) (n := 2)]
    have hkp := A.one_le_kpow k
    calc ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ A.P.CL * ((k : ℝ) + 3) ^ A.P.CL *
          (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
            ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) :=
          hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn0) hk2.le)
      _ ≤ A.P.CL * ((k : ℝ) + 3) ^ A.P.CL * (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
            ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ :=
          div_le_self (by positivity) (by linarith)
      _ ≤ A.P.CL * ((k : ℝ) + 3) ^ A.P.CL * (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
            ((p : ℝ) ^ (-(4 * A.a)) * (4 * A.ρ ^ k)) := by
          gcongr
          exact hc.trans (hpk.trans (mul_le_mul_of_nonneg_left hρk2 hP4))
      _ = lam * (4 * A.P.CL) * (Real.log p * (p : ℝ) ^ (-A.a) * (p : ℝ) ^ (-(4 * A.a))) *
            (((k : ℝ) + 3) ^ A.P.CL * A.ρ ^ k) := by ring
      _ ≤ lam * (4 * (1 + A.P.CL)) * A.w p * A.v k := by
          have hX : 0 ≤ Real.log p * (p : ℝ) ^ (-A.a) * (p : ℝ) ^ (-(4 * A.a)) := by positivity
          have h1 : lam * (4 * A.P.CL) ≤ lam * (4 * (1 + A.P.CL)) :=
            mul_le_mul_of_nonneg_left (by linarith) hlam
          have h2 : 0 ≤ lam * (4 * (1 + A.P.CL)) := mul_nonneg hlam (by linarith)
          exact mul_le_mul (mul_le_mul h1 hlogw hX h2) (le_of_eq rfl)
            (by have := pow_nonneg A.ρ_pos.le k; positivity) (mul_nonneg h2 hw0)
      _ = lam * (4 * (1 + A.P.CL) * A.w p * A.v k) := by ring

lemma CU_nonneg : 0 ≤ A.CU := by
  unfold CU Wsum Vsum
  have := A.P.CL_ge
  have h1 : 0 ≤ ∑' p, A.w p := tsum_nonneg A.w_nonneg
  have h2 : 0 ≤ ∑' k, A.v k := tsum_nonneg A.v_nonneg
  positivity

lemma U_bound {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.U T i z‖ ≤ A.CU := by
  have h := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT i hz)
  unfold U CU Wsum Vsum
  exact h.2.2

lemma U_sub_bound {T T' : Nat.Primes → ℝ} (hT : A.Admissible T) (hT' : A.Admissible T') {lam : ℝ}
    (hl : ∀ p, |T p - T' p| ≤ lam * A.τ p) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.U T i z - A.U T' i z‖ ≤ lam * A.CU := by
  have h1 := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT i hz)
  have h2 := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT' i hz)
  have h3 := summable_tsum_tsum_le (f := fun p k => A.Uterm T i z p k - A.Uterm T' i z p k)
    A.w_summable A.v_summable (fun p k => by
      have := A.Uterm_sub_bound hT hT' hl i hz p k
      rw [show lam * (4 * (1 + A.P.CL) * A.w p * A.v k) = lam * (4 * (1 + A.P.CL)) * A.w p * A.v k
        by ring] at this
      exact this)
  unfold U
  rw [← h1.2.1.tsum_sub h2.2.1]
  simp_rw [← (h1.1 _).tsum_sub (h2.1 _)]
  refine h3.2.2.trans (le_of_eq ?_)
  unfold CU Wsum Vsum
  ring

lemma Uterm_differentiable (T : Nat.Primes → ℝ) (i : ι) (p : Nat.Primes) (k : ℕ) :
    Differentiable ℂ (fun z => A.Uterm T i z p k) := by
  have hp : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  unfold Uterm
  intro z
  apply DifferentiableAt.div_const
  apply DifferentiableAt.mul (differentiableAt_const _)
  apply DifferentiableAt.const_cpow (by fun_prop) (Or.inl hp)

lemma U_differentiableOn {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) :
    DifferentiableOn ℂ (A.U T i) {z | A.lo < z.re} := by
  have hO : IsOpen {z : ℂ | A.lo < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hin : ∀ p, DifferentiableOn ℂ (fun z => ∑' k, A.Uterm T i z p k) {z | A.lo < z.re} := by
    intro p
    exact differentiableOn_tsum_of_summable_norm (A.v_summable.mul_left (4 * (1 + A.P.CL) * A.w p))
      (fun k => (A.Uterm_differentiable T i p k).differentiableOn) hO
      (fun k z hz => A.Uterm_bound hT i (le_of_lt hz) p k)
  have hb : ∀ p z, z ∈ {z : ℂ | A.lo < z.re} →
      ‖∑' k, A.Uterm T i z p k‖ ≤ 4 * (1 + A.P.CL) * A.w p * A.Vsum := by
    intro p z hz
    have hs : Summable (fun k => ‖A.Uterm T i z p k‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (A.Uterm_bound hT i (le_of_lt hz) p)
        (A.v_summable.mul_left _)
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    unfold Vsum
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (A.Uterm_bound hT i (le_of_lt hz) p) hs (A.v_summable.mul_left _)
  exact differentiableOn_tsum_of_summable_norm
    ((A.w_summable.mul_left (4 * (1 + A.P.CL))).mul_right A.Vsum) hin hO hb

lemma Zl_summable : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(1 + A.a))) :=
  Nat.Primes.summable_rpow.mpr (by linarith [A.a_gt])

lemma Linterm_bound (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) (p : Nat.Primes) :
    ‖(A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))‖ ≤ A.κ * (p : ℝ) ^ (-(1 + A.a)) := by
  have hp0 := prime_pos p
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prime_cpow]
  have h1 : (p : ℝ) ^ (-(1 / 2 + z)).re ≤ (p : ℝ) ^ (-A.a) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p])
    simp only [Complex.neg_re, Complex.add_re]
    have : A.a ≤ 1 / 2 + z.re := by unfold lo at hz; unfold a; linarith
    norm_num
    linarith
  have h2 := A.u_le p
  have h3 := A.X.val_norm i p
  have e : A.κ * (p : ℝ) ^ (-(1 + A.a)) = A.κ / p * (p : ℝ) ^ (-A.a) := by
    rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]; ring
  rw [e]
  have := A.κ_nonneg
  calc |A.u p| * ‖A.X.val i p‖ * (p : ℝ) ^ (-(1 / 2 + z)).re ≤ A.κ / p * 1 * (p : ℝ) ^ (-A.a) := by
        gcongr
    _ = _ := by ring

lemma Lin_bound (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) : ‖A.Lin i z‖ ≤ A.κ * A.Zl := by
  have hs : Summable (fun p : Nat.Primes => ‖(A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) (A.Linterm_bound i hz)
      (A.Zl_summable.mul_left _)
  unfold Lin Zl
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (A.Linterm_bound i hz) hs (A.Zl_summable.mul_left _)

lemma Lin_differentiableOn (i : ι) : DifferentiableOn ℂ (A.Lin i) {z | A.lo < z.re} := by
  have hO : IsOpen {z : ℂ | A.lo < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine differentiableOn_tsum_of_summable_norm (A.Zl_summable.mul_left A.κ) (fun p => ?_) hO
    (fun p z hz => A.Linterm_bound i (le_of_lt hz) p)
  have hp : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  intro z _
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.mul (differentiableAt_const _)
  apply DifferentiableAt.const_cpow (by fun_prop) (Or.inl hp)

end Data

end Selberg.Reflection
