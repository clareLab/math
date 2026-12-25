module

public import SelbergOrthogonality.DensityUpper.Mellin
public import SelbergOrthogonality.Theta
public import SelbergOrthogonality.Reflection

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory Complex
open scoped Topology
namespace Selberg

def cutoff (a : Coeff) (Y : ℝ) : Coeff := ⟨fun n => a n * V0c (n / Y), by simp⟩

theorem cutoff_apply (a : Coeff) (Y : ℝ) (n : ℕ) : cutoff a Y n = a n * V0c (n / Y) := rfl

def vline (c y : ℝ) : ℂ := (c : ℂ) + y * Complex.I

theorem vline_re (c y : ℝ) : (vline c y).re = c := by simp [vline]

theorem vline_continuous (c : ℝ) : Continuous (vline c) := by unfold vline; fun_prop

theorem vline_ne_zero {c : ℝ} (hc : c ≠ 0) (y : ℝ) : vline c y ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [vline_re, Complex.zero_re] at this
  exact hc this

def Vt (z : ℂ) : ℂ := Wb z / z

theorem Vt_integrable {c : ℝ} (hc : 0 < c) : Integrable (fun y : ℝ => Vt (vline c y)) := by
  have := V0c_verticalIntegrable hc
  unfold VerticalIntegrable at this
  refine this.congr (ae_of_all _ fun y => ?_)
  exact mellin_V0 (by simpa using hc)

theorem Vt_continuous {c : ℝ} (hc : c ≠ 0) : Continuous (fun y : ℝ => Vt (vline c y)) :=
  Continuous.div (W_continuous.comp (vline_continuous c)) (vline_continuous c) (vline_ne_zero hc)

theorem ratio_cpow {n Y : ℝ} (hn : 0 < n) (hY : 0 < Y) (w : ℂ) :
    ((n / Y : ℝ) : ℂ) ^ (-w) = (n : ℂ) ^ (-w) * (Y : ℂ) ^ w := by
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn.le (inv_nonneg.mpr hY.le),
    Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hY.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg (Y : ℂ) w, inv_inv]

theorem term_cutoff {a : Coeff} {Y c : ℝ} (hY : 0 < Y) (hc : 0 < c) (s : ℂ) (n : ℕ) :
    LSeries.term (cutoff a Y) s n =
      (1 / (2 * π) : ℂ) * ∫ y : ℝ, LSeries.term a (s + vline c y) n *
        (Y : ℂ) ^ vline c y * Vt (vline c y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [LSeries.term_of_ne_zero hn.ne', cutoff_apply]
  have hm := V0_mellinInv hc (div_pos hn' hY)
  rw [← hm]
  have e : ∀ y : ℝ, LSeries.term a (s + vline c y) n * (Y : ℂ) ^ vline c y * Vt (vline c y) =
      a n / (n : ℂ) ^ s * ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + y * Complex.I)) •
        (Wb ((c : ℂ) + y * Complex.I) / ((c : ℂ) + y * Complex.I))) := by
    intro y
    rw [LSeries.term_of_ne_zero hn.ne', ratio_cpow hn' hY, Complex.cpow_add _ _ hn0,
      Complex.cpow_neg, smul_eq_mul]
    unfold Vt vline
    push_cast
    field_simp
  simp_rw [e]
  rw [integral_const_mul, Complex.real_smul]
  push_cast
  ring

theorem Continuation.lseries_eq {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) {s : ℂ} (hs : 1 < s.re) : LSeries a s = value m g s :=
  (h.series s hs).LSeries_eq

theorem Continuation.mellin_cutoff {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (hR : Ramanujan a) {Y c : ℝ} (hY : 0 < Y) (hc : 0 < c)
    {s : ℂ} (hs : 1 < s.re + c) :
    LSeries (cutoff a Y) s =
      (1 / (2 * π) : ℂ) * ∫ y : ℝ, value m g (s + vline c y) * (Y : ℂ) ^ vline c y *
        Vt (vline c y) := by
  unfold LSeries
  simp_rw [term_cutoff hY hc s]
  rw [tsum_mul_left]
  congr 1
  set G : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a (s + vline c y) n * (Y : ℂ) ^ vline c y * Vt (vline c y) with hG
  have hre : ∀ y : ℝ, (s + vline c y).re = s.re + c := fun y => by
    rw [Complex.add_re, vline_re]
  have hnormG : ∀ n y, ‖G n y‖ = ‖a n‖ / (n : ℝ) ^ (s.re + c) * Y ^ c * ‖Vt (vline c y)‖ := by
    intro n y
    simp only [hG, norm_mul]
    rw [LSeries.norm_term_eq, Complex.norm_cpow_eq_rpow_re_of_pos hY, vline_re, hre]
    by_cases h0 : n = 0 <;> simp [h0]
  have hVi := Vt_integrable hc
  have hGint : ∀ n, Integrable (G n) := by
    intro n
    refine Integrable.mono' (hVi.norm.const_mul (‖a n‖ / (n : ℝ) ^ (s.re + c) * Y ^ c)) ?_
      (ae_of_all _ fun y => (hnormG n y).le)
    have hc1 : Continuous fun y : ℝ => LSeries.term a (s + vline c y) n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn.ne']
        refine Continuous.div continuous_const ?_ (fun y => by
          rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => absurd h.1 (by exact_mod_cast hn.ne'))
        exact Continuous.const_cpow (continuous_const.add (vline_continuous c))
          (Or.inl (by exact_mod_cast hn.ne'))
    have hc2 : Continuous fun y : ℝ => (Y : ℂ) ^ vline c y :=
      Continuous.const_cpow (vline_continuous c) (Or.inl (by exact_mod_cast hY.ne'))
    exact ((hc1.mul hc2).mul (Vt_continuous hc.ne')).aestronglyMeasurable
  have hsum : Summable fun n => ∫ y, ‖G n y‖ := by
    simp_rw [hnormG]
    have h1 := hR.absSum (s := ((s.re + c : ℝ) : ℂ)) (by simpa using hs)
    simp only [Complex.ofReal_re] at h1
    refine (h1.mul_right (Y ^ c * ∫ y, ‖Vt (vline c y)‖)).congr fun n => ?_
    rw [integral_const_mul]
    ring
  rw [integral_tsum_of_summable_integral_norm hGint hsum]
  congr 1
  funext y
  simp only [hG]
  rw [tsum_mul_right, tsum_mul_right]
  have hsy : 1 < (s + vline c y).re := by rw [hre]; exact hs
  have := h.lseries_eq hsy
  unfold LSeries at this
  rw [this]

end Selberg
