module

public import SelbergOrthogonality.DegreeOne.GammaScale
public import Mathlib.Analysis.MellinInversion

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

theorem gamma_mb {u : ℂ} (hu : 0 < u.re) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    (1 / (2 * π)) * ∫ t : ℝ, Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I)) = cexp (-u) := by
  set F : ℝ → ℂ := fun x => cexp (-(u * x))
  have hconv := Selberg.DegreeOne.mellinConvergent_cexp_neg hu hσ₀
  have hline : ∀ t : ℝ, mellin F (σ₀ + t * I) =
      Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I)) :=
    fun t => Selberg.DegreeOne.mellin_cexp_neg hu (by simpa using hσ₀)
  have hvi : Complex.VerticalIntegrable (mellin F) σ₀ := by
    have := Selberg.DegreeOne.verticalIntegrable_gamma_cpow hu hσ₀
    unfold Complex.VerticalIntegrable at this ⊢
    simp_rw [hline]
    exact this
  have hc : ContinuousAt F 1 := by fun_prop
  have := mellinInv_mellin_eq σ₀ F one_pos hconv hvi hc
  unfold mellinInv at this
  simp only [Complex.ofReal_one, Complex.one_cpow, smul_eq_mul, hline, one_mul] at this
  have h2 : (1 / (2 * π) : ℂ) * ∫ t : ℝ, Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I)) = F 1 := by
    rw [← this, Complex.real_smul]
    push_cast
    ring
  simpa [F] using h2

theorem inner_eval {d : ℝ} (hd : 0 < d) {Λ α : ℂ} (hΛ : |Λ.im| < d * (π / 2)) {σ c : ℝ}
    (hσ₀ : 0 < α.re - d * σ - d * c) :
    ∫ v : ℝ, Complex.Gamma (α - d * (σ + (c + v * I))) * cexp ((c + v * I) * Λ) =
      (2 * π / d) * cexp ((α - d * σ) * Λ / d) * cexp (-cexp (Λ / d)) := by
  set u := cexp (Λ / d)
  have him : (Λ / d).im = Λ.im / d := by simp [Complex.div_ofReal_im]
  have hbd : |(Λ / d).im| < π / 2 := by
    rw [him, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    linarith
  have hu : 0 < u.re := by
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
    · rw [abs_lt] at hbd; linarith [hbd.1, hbd.2]
  set σ₀ := α.re - d * σ - d * c
  have hθ : ∀ v : ℝ, α - d * (σ + (c + v * I)) = σ₀ + ((α.im - d * v : ℝ) : ℂ) * I := by
    intro v
    apply Complex.ext
    · simp [σ₀]; ring
    · simp [σ₀]
  have hlog : Complex.log u = Λ / d := by
    rw [Complex.log_exp] <;> · rw [abs_lt] at hbd; linarith [hbd.1, hbd.2, Real.pi_pos]
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hexp : ∀ v : ℝ, cexp ((c + v * I) * Λ) =
      cexp ((α - d * σ) * Λ / d) * u ^ (-(σ₀ + ((α.im - d * v : ℝ) : ℂ) * I)) := by
    intro v
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [Complex.cpow_def_of_ne_zero hu0, hlog, ← Complex.exp_add, ← hθ v]
    congr 1
    field_simp
    ring
  simp_rw [hθ, hexp]
  have hG : ∀ v : ℝ, Complex.Gamma (σ₀ + ((α.im - d * v : ℝ) : ℂ) * I) *
      (cexp ((α - d * σ) * Λ / d) * u ^ (-(σ₀ + ((α.im - d * v : ℝ) : ℂ) * I))) =
      cexp ((α - d * σ) * Λ / d) * (fun t : ℝ => Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I)))
        (α.im - d * v) := by
    intro v; simp only; ring
  simp_rw [hG]
  rw [integral_const_mul]
  have hsub : ∫ v : ℝ, (fun t : ℝ => Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I)))
      (α.im - d * v) = (1 / d : ℂ) * ∫ t : ℝ, Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I)) := by
    have h1 := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ => (fun t : ℝ => Complex.Gamma (σ₀ + t * I) * u ^ (-(σ₀ + t * I))) (α.im - y)) d
    simp only at h1
    rw [h1, integral_sub_left_eq_self (fun t : ℝ => Complex.Gamma (σ₀ + t * I) *
      u ^ (-(σ₀ + t * I))), abs_inv, abs_of_pos hd, Complex.real_smul]
    push_cast
    ring
  rw [hsub]
  have hmb := gamma_mb hu (σ₀ := σ₀) (by simpa [σ₀] using hσ₀)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2π : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hπ
  rw [one_div, inv_mul_eq_iff_eq_mul₀ h2π] at hmb
  rw [hmb]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
