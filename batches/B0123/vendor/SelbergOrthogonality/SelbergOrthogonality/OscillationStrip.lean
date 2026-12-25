module

public import SelbergOrthogonality.DegreeGrowth
public import SelbergOrthogonality.DegreeOne.StripPL

@[expose] public section

noncomputable section

open Asymptotics Filter Real Set
open scoped Topology

namespace Selberg

theorem FiniteOrder.polynomial_on_strip {g : ℂ → ℂ} (hg : FiniteOrder g)
    (hdiff : Differentiable ℂ g) {a b : ℝ} (hab : a < b) {k : ℕ}
    (ha : Upper (fun t => g (line a t)) k) (hb : Upper (fun t => g (line b t)) k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖g z‖ ≤ C * (1 + |z.im|) ^ k := by
  obtain ⟨C, hC, n, hCn⟩ := hg
  exact DegreeOne.strip_polynomial hab hdiff.differentiableOn ⟨C, hC, n, fun z _ _ => hCn z⟩
    ha hb

private theorem upper_regularizing_factor (x : ℝ) (m : ℕ) :
    Upper (fun t => (line x t - 1) ^ m) m := by
  obtain ⟨C, hC, h⟩ := vertical_upper ((x - 1 : ℝ) : ℂ) 1
  have he (t : ℝ) : vertical ((x - 1 : ℝ) : ℂ) 1 t = line x t - 1 := by
    unfold vertical line
    push_cast
    ring
  refine ⟨C ^ m, by positivity, fun t => ?_⟩
  rw [norm_pow, rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [he, rpow_one] using h t) _

private theorem upper_regularized_boundary {m : ℕ} {g : ℂ → ℂ} {x u : ℝ} (hx : x ≠ 1)
    (h : Upper (fun t => value m g (line x t)) u) :
    Upper (fun t => g (line x t)) (u + m) := by
  convert h.mul (upper_regularizing_factor x m) using 1
  funext t
  have he : line x t - 1 ≠ 0 := by
    intro hn
    apply hx
    have he := congrArg Complex.re (sub_eq_zero.mp hn)
    simpa using he
  rw [value, div_mul_cancel₀ _ (pow_ne_zero m he)]

theorem Continuation.regularized_polynomial_on_strip {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) (l r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ z : ℂ, l ≤ z.re → z.re ≤ r →
      ‖g z‖ ≤ C * (1 + |z.im|) ^ k := by
  obtain ⟨E, hE⟩ := h.growth ha
  obtain ⟨B, hb, hgrowth, hright⟩ := ((eventually_gt_atTop (max 0 (max (-l) r))).and
    (hE.and (h.right_bound ha))).exists
  have hB : 0 < B := (le_max_left _ _).trans_lt hb
  have hleft := upper_regularized_boundary (m := m) (by linarith : -B ≠ 1) hgrowth.1
  have hr : Upper (fun t => value m g (line (1 + B) t)) 0 :=
    ⟨2, by norm_num, fun t => by simpa only [rpow_zero, mul_one] using (hright t).2⟩
  have hright' := upper_regularized_boundary (m := m) (by linarith : 1 + B ≠ 1) hr
  obtain ⟨k, hk⟩ := exists_nat_gt (max (A.degree * (B + 1 / 2) + E + m) (0 + m))
  have hka := hleft.mono ((le_max_left _ _).trans hk.le)
  have hkb := hright'.mono ((le_max_right _ _).trans hk.le)
  obtain ⟨C, hC, huv⟩ := h.order.polynomial_on_strip h.entire (by linarith : -B < 1 + B) hka hkb
  have hL : -l < B := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hb
  have hR : r < B := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hb
  exact ⟨C, hC, k, fun z hzl hzr => huv z (by linarith) (by linarith)⟩

theorem Continuation.vertical_polynomial {a : Coeff} {A : Archimedean} {m : ℕ}
    {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) {σ : ℝ} (hσ : σ ≠ 1) :
    ∃ k : ℕ, Upper (fun t => value m g (line σ t)) k := by
  obtain ⟨C, hC, k, hb⟩ := h.regularized_polynomial_on_strip ha σ σ
  have hdist : 0 < |σ - 1| := abs_pos.mpr (sub_ne_zero.mpr hσ)
  refine ⟨k, C / |σ - 1| ^ m, by positivity, fun t => ?_⟩
  have hn : |σ - 1| ≤ ‖line σ t - 1‖ := by
    simpa only [Complex.sub_re, line_re, Complex.one_re] using Complex.abs_re_le_norm (line σ t - 1)
  change ‖value m g (line σ t)‖ ≤ _
  rw [value, norm_div, norm_pow, rpow_natCast, div_mul_eq_mul_div]
  have hnum := hb (line σ t) (line_re σ t).ge (line_re σ t).le
  rw [line_im] at hnum
  exact div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ hdist.le hn _)

end Selberg
