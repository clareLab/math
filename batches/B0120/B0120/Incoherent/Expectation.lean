module

public import B0120.Incoherent.Frobenius
public import B0120.Incoherent.Semicontinuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

namespace B0120

open Module Matrix MeasureTheory

variable {ι a b c e : Type*} [Fintype ι] [Fintype a] [Fintype b] [Fintype c] [Fintype e]

theorem frobeniusSq_sum_smul (A : ι → Matrix c e ℂ) (x : ι → ℂ) :
    frobeniusSq (∑ i, x i • A i) = ∑ i, ∑ j, (x i * star (x j) * (A i * (A j)ᴴ).trace).re := by
  have h : (frobeniusSq (∑ i, x i • A i) : ℂ) =
      ∑ i, ∑ j, x i * star (x j) * (A i * (A j)ᴴ).trace := by
    rw [← trace_mul_conjTranspose, conjTranspose_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
    simp only [smul_eq_mul]
    ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.re_sum _ _

theorem measurable_rank_sum_smul {Ω : Type*} [MeasurableSpace Ω] (M : ι → Matrix a b ℂ)
    {d : ι → Ω → ℂ} (hd : ∀ i, Measurable (d i)) :
    Measurable fun ω => ((∑ i, d i ω • M i).rank : ℝ) := by
  have hc : Continuous fun x : ι → ℂ => ∑ i, x i • M i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hl : LowerSemicontinuous fun x : ι → ℂ => (∑ i, x i • M i).rank := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    exact (isOpen_setOf_lt_rank y).preimage hc
  have hD : Measurable fun ω => fun i => d i ω := measurable_pi_iff.2 hd
  exact measurable_from_nat.comp (hl.measurable.comp hD)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype ι] in
theorem integrable_mul_star_mul {d : ι → Ω → ℂ} (hd : ∀ i, Measurable (d i))
    (hb : ∀ i ω, ‖d i ω‖ ≤ 1) (i j : ι) (t : ℂ) :
    Integrable (fun ω => d i ω * star (d j ω) * t) P := by
  have hm : Measurable fun ω => d i ω * star (d j ω) * t :=
    ((hd i).mul (Complex.continuous_conj.measurable.comp (hd j))).mul_const t
  refine Integrable.mono' (integrable_const ‖t‖) hm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have h1 := hb i ω
  have h2 := hb j ω
  have h3 := norm_nonneg (d i ω)
  have h4 := norm_nonneg (d j ω)
  have h5 := norm_nonneg t
  calc ‖d i ω‖ * ‖d j ω‖ * ‖t‖ ≤ 1 * 1 * ‖t‖ := by gcongr
    _ = ‖t‖ := by ring

omit [Fintype ι] in
theorem integrable_re_mul_star_mul {d : ι → Ω → ℂ} (hd : ∀ i, Measurable (d i))
    (hb : ∀ i ω, ‖d i ω‖ ≤ 1) (i j : ι) (t : ℂ) :
    Integrable (fun ω => (d i ω * star (d j ω) * t).re) P := by
  simpa only [RCLike.re_to_complex] using (integrable_mul_star_mul (P := P) hd hb i j t).re

omit [Fintype ι] in
theorem integral_re_mul_star_mul {d : ι → Ω → ℂ} (hd : ∀ i, Measurable (d i))
    (hb : ∀ i ω, ‖d i ω‖ ≤ 1) (i j : ι) (t : ℂ) :
    ∫ ω, (d i ω * star (d j ω) * t).re ∂P = ((∫ ω, d i ω * star (d j ω) ∂P) * t).re := by
  have h := integral_re (𝕜 := ℂ) (integrable_mul_star_mul (P := P) hd hb i j t)
  simp only [RCLike.re_to_complex] at h
  rw [h, integral_mul_const]

theorem le_integral_rank (M : ι → Matrix a b ℂ) (A : ι → Matrix c e ℂ) (d : ι → Ω → ℂ)
    (η μ : ℝ) (hμ0 : 0 ≤ μ) (hd : ∀ i, Measurable (d i)) (hb : ∀ i ω, ‖d i ω‖ ≤ 1)
    (hη : ∀ i, 1 - η ≤ ∫ ω, ‖d i ω‖ ^ 2 ∂P)
    (hμ : ∀ i j, i ≠ j → ‖∫ ω, d i ω * star (d j ω) ∂P‖ ≤ μ)
    (hA : ∀ x : ι → ℂ, (∀ i, ‖x i‖ ≤ 1) →
      frobeniusSq (∑ i, x i • A i) ≤ (∑ i, x i • M i).rank) :
    (1 - η) * ∑ i, frobeniusSq (A i) - μ * ∑ i, ∑ j, ‖(A i * (A j)ᴴ).trace‖ ≤
      ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P := by
  classical
  have hg : ∀ ω, ∑ i, ∑ j, (d i ω * star (d j ω) * (A i * (A j)ᴴ).trace).re ≤
      ((∑ i, d i ω • M i).rank : ℝ) := fun ω => by
    rw [← frobeniusSq_sum_smul A fun i => d i ω]
    exact hA _ fun i => hb i ω
  have hg_int : Integrable (fun ω => ∑ i, ∑ j,
      (d i ω * star (d j ω) * (A i * (A j)ᴴ).trace).re) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_re_mul_star_mul hd hb i j _
  have hr_int : Integrable (fun ω => ((∑ i, d i ω • M i).rank : ℝ)) P := by
    refine Integrable.mono' (integrable_const (Fintype.card b : ℝ))
      (measurable_rank_sum_smul M hd).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_natCast]
    exact_mod_cast rank_le_card_width _
  have h1 := integral_mono hg_int hr_int hg
  have h2 : ∫ ω, ∑ i, ∑ j, (d i ω * star (d j ω) * (A i * (A j)ᴴ).trace).re ∂P =
      ∑ i, ∑ j, ((∫ ω, d i ω * star (d j ω) ∂P) * (A i * (A j)ᴴ).trace).re := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_re_mul_star_mul hd hb i j _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_re_mul_star_mul hd hb i j _]
    exact Finset.sum_congr rfl fun j _ => integral_re_mul_star_mul hd hb i j _
  rw [h2] at h1
  have h3 : ∀ i j, (if i = j then (1 - η) * frobeniusSq (A i) else 0) -
      μ * ‖(A i * (A j)ᴴ).trace‖ ≤
      ((∫ ω, d i ω * star (d j ω) ∂P) * (A i * (A j)ᴴ).trace).re := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e1 : ∫ ω, d i ω * star (d i ω) ∂P = ((∫ ω, ‖d i ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        show d i ω * (starRingEnd ℂ) (d i ω) = ((‖d i ω‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [e1, trace_mul_conjTranspose, ite_eq_left rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hF := frobeniusSq_nonneg (A i)
      have h4 := mul_le_mul_of_nonneg_right (hη i) hF
      have h5 : 0 ≤ μ * ‖((frobeniusSq (A i) : ℝ) : ℂ)‖ := mul_nonneg hμ0 (norm_nonneg _)
      linarith
    · rw [ite_eq_right hij, zero_sub]
      have h4 := (abs_le.1 (Complex.abs_re_le_norm ((∫ ω, d i ω * star (d j ω) ∂P) *
        (A i * (A j)ᴴ).trace))).1
      rw [norm_mul] at h4
      have h5 := mul_le_mul_of_nonneg_right (hμ i j hij) (norm_nonneg ((A i * (A j)ᴴ).trace))
      linarith
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 i j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum] at h6
  linarith

end B0120
