module

public import SelbergOrthogonality.MellinGrowth
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
open Set Real MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Selberg

def freq (k q : ℝ) (n : ℕ) : ℝ := q * (n : ℝ) ^ k⁻¹

theorem Ramanujan.summable {a : Coeff} (ha : Ramanujan a) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s := by
  let x := (1 + s.re) / 2
  obtain ⟨C, hC⟩ := ha (x-1) (by unfold x; linarith)
  exact LSeriesSummable_of_le_const_mul_rpow (x := x) (by unfold x; linarith)
    ⟨C, fun n _ => hC n⟩

theorem Ramanujan.absSum {a : Coeff} (ha : Ramanujan a) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
  have h : Summable (LSeries.term a s) := ha.summable hs
  refine h.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases h0 : n = 0 <;> simp [h0]

theorem freq_lower {q k : ℝ} (hk : 0 < k) (hq : 0 < q) {n : ℕ} (hn : n ≠ 0) :
    q ≤ freq k q n := by
  apply le_mul_of_one_le_right hq.le
  exact one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by positivity)

theorem theta_majorant {a : Coeff} (ha : Ramanujan a) {k q t : ℝ}
    (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) :
    Summable fun n : ℕ => ‖a n‖ * exp (-freq k q n * t) := by
  have h2 : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ)) := by
    simpa using ha.absSum (s := 2) (by norm_num)
  apply (h2.mul_right (exp ((k*2)^2 / (q*t)))).of_nonneg_of_le (fun n => by positivity)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n : ℝ) := by positivity
  have hb := rpow_exp_bound (rpow_pos_of_pos hn' k⁻¹) (show 0 ≤ k*2 by positivity)
    (mul_pos hq ht)
  rw [← rpow_mul hn'.le, inv_mul_cancel_left₀ hk.ne',
    show -(q*t) * (n : ℝ)^k⁻¹ = -freq k q n * t by unfold freq; ring] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hb (norm_nonneg (a n)))

theorem mellin_conj_real {f : ℝ → ℂ} (hf : ∀ t, conj (f t) = f t) (s : ℂ) :
    mellin f (conj s) = conj (mellin f s) := by
  unfold mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : (t : ℂ).arg ≠ π := by rw [Complex.arg_ofReal_of_nonneg (mem_Ioi.mp ht).le]; exact pi_pos.ne
  change (t : ℂ) ^ (conj s - 1) * f t = conj ((t : ℂ) ^ (s - 1) * f t)
  rw [map_mul, hf, show conj s - 1 = conj (s - 1) by simp,
    Complex.cpow_conj _ _ h, Complex.conj_ofReal]

end Selberg
