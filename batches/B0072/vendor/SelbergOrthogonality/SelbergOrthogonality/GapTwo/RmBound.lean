module

public import SelbergOrthogonality.GapTwo.Voronoi
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

noncomputable section

open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo.RMB

theorem mainK_eq (A : Archimedean) (cp cm : Fin 2 → ℂ) (x : ℂ) :
    mainK A cp cm x = ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
      Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ) := by
  unfold mainK alphaL
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 2
  ring

theorem integrable_bracket {e : ℝ} (he : e < -1) :
    Integrable (fun v : ℝ => (1 + |v|) ^ e) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := -e) (by simp; linarith)
  simpa [Real.norm_eq_abs] using this

end Selberg.GapTwo.RMB

namespace Selberg.GapTwo

open Selberg.GapTwo.RMB

theorem Rm_unif {A : Archimedean} {f : Phase} {d₀ : ℝ} (hf : f.Good d₀) (cp cm : Fin 2 → ℂ)
    {δ C c σ : ℝ}
    (hH : ∀ x : ℂ, -δ ≤ x.re → x.re ≤ 0 →
      ‖Hfac A x - ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
          Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ)‖ ≤
        C * (1 + |x.im|) ^ (A.degree * (1 / 2 - x.re) - 2))
    (hc : -f.lowexp < c) (hc' : c < 0) (h1 : -δ ≤ σ + c) (h2 : σ + c ≤ 0)
    (h3 : A.degree * (1 / 2 - (σ + c)) - 2 < -1) :
    ∃ B : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, n ≠ 0 → ‖Rm A cp cm f X c σ n‖ ≤ B * (n : ℝ) ^ (σ + c - 1) := by
  set e := A.degree * (1 / 2 - (σ + c)) - 2
  set Mx := 2 * (1 + 2 * π * f.mass) / (f.lowexp + c) + 2 / (-c)
  have hint := integrable_bracket h3
  refine ⟨C * Mx * ∫ v : ℝ, (1 + |v|) ^ e, fun X hX n hn => ?_⟩
  unfold Rm
  calc _ ≤ ∫ v : ℝ, C * (1 + |v|) ^ e * (n : ℝ) ^ (σ + c - 1) * Mx :=
        norm_integral_le_of_norm_le (((hint.const_mul C).mul_const _).mul_const _)
          (Eventually.of_forall fun v => ?_)
    _ = C * Mx * (∫ v : ℝ, (1 + |v|) ^ e) * (n : ℝ) ^ (σ + c - 1) := by
        rw [integral_mul_const, integral_mul_const, integral_const_mul]
        ring
  have hre : ((σ : ℂ) + (c + v * I)).re = σ + c := by simp
  have him : ((σ : ℂ) + (c + v * I)).im = v := by simp
  have hx := hH ((σ : ℂ) + (c + v * I)) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
  rw [hre, him, ← mainK_eq] at hx
  have hP : 0 ≤ C * (1 + |v|) ^ e := (norm_nonneg _).trans hx
  rw [norm_mul, norm_mul, norm_natCast_cpow_line n σ c v hn]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity)) (MX_uniform hf hX hc hc' v)
    (norm_nonneg _) (by positivity)

end Selberg.GapTwo
