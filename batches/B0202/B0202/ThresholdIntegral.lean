module

public import B0202.MatrixAverage

@[expose] public section

namespace B0202

noncomputable section

open B0191 MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder

variable {d : ℕ}

def spectralProjection (z : ComplexMatrix d) (t : ℝ) : ComplexMatrix d :=
  cfc ((Set.Ici t).indicator 1) z

theorem spectralProjection_projection (z : ComplexMatrix d) (t : ℝ) :
    star (spectralProjection z t) = spectralProjection z t ∧
      spectralProjection z t * spectralProjection z t = spectralProjection z t :=
  Spectral.cut_projection z t

theorem trace_cfc_mul {z : ComplexMatrix d} (hz : z.IsHermitian) (g : ℝ → ℝ)
    (A : ComplexMatrix d) :
    (cfc g z * A).trace = ∑ k, (g (hz.eigenvalues k) : ℂ) *
      (star (hz.eigenvectorUnitary : ComplexMatrix d) * A * hz.eigenvectorUnitary) k k := by
  rw [Spectral.cfc_eq_conj hz g]
  set V := (hz.eigenvectorUnitary : ComplexMatrix d)
  set D := diagonal fun i => ((g (hz.eigenvalues i) : ℝ) : ℂ)
  calc (V * D * star V * A).trace = (V * (D * (star V * A))).trace := by simp only [mul_assoc]
    _ = (D * (star V * A) * V).trace := Matrix.trace_mul_comm _ _
    _ = (D * (star V * A * V)).trace := by simp only [mul_assoc]
    _ = _ := by simp [D, Matrix.trace, Matrix.diagonal_mul]

theorem projection_sub_sq {e f : ComplexMatrix d} (he : star e = e) :
    ‖matrixVector (e - f)‖ ^ 2 =
      ‖matrixVector e‖ ^ 2 + ‖matrixVector f‖ ^ 2 - 2 * ((e * f).trace.re / d) := by
  rw [matrixVector_sub, norm_sub_sq (𝕜 := ℂ), matrixVector_inner, he, RCLike.re_to_complex,
    Complex.div_natCast_re]
  ring

theorem integral_indicator_Ici {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    IntegrableOn (fun t => (Set.Ici t).indicator (1 : ℝ → ℝ) l) (Set.Ioc 0 1) ∧
      ∫ t in Set.Ioc 0 1, (Set.Ici t).indicator (1 : ℝ → ℝ) l = l := by
  have e : (fun t => (Set.Ici t).indicator (1 : ℝ → ℝ) l) = (Set.Iic l).indicator 1 := by
    funext t
    simp [Set.indicator_apply]
  rw [e]
  refine ⟨(integrable_const (1 : ℝ)).indicator measurableSet_Iic, ?_⟩
  rw [integral_indicator_one measurableSet_Iic, Measure.real,
    Measure.restrict_apply measurableSet_Iic]
  have hs : Set.Iic l ∩ Set.Ioc 0 1 = Set.Ioc 0 l := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro ⟨h, h', _⟩
      exact ⟨h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨h, h', h.trans h1⟩
  rw [hs, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h0]

theorem eigenvalues_le_one {z : ComplexMatrix d} (hz : z.IsHermitian) (h1 : (1 - z).PosSemidef)
    (k : Fin d) : hz.eigenvalues k ≤ 1 := by
  set V := (hz.eigenvectorUnitary : ComplexMatrix d)
  have hV : Vᴴ * V = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hz.eigenvectorUnitary.2
  have hP := h1.conjTranspose_mul_mul_same V
  rw [mul_sub, sub_mul, mul_one, hV, Spectral.eigenvectorUnitary_conj_eq_diagonal hz] at hP
  have hk := hP.diag_nonneg (i := k)
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
    show (1 : ℂ) - ((hz.eigenvalues k : ℝ) : ℂ) = ((1 - hz.eigenvalues k : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.zero_le_real] at hk
  linarith

theorem re_trace_mul_sub {f p : ComplexMatrix d} :
    (f * (1 - (2 : ℂ) • p)).trace.re = f.trace.re - 2 * (f * p).trace.re := by
  rw [mul_sub, mul_one, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]

theorem re_trace_cfc_mul {z : ComplexMatrix d} (hz : z.IsHermitian) (g : ℝ → ℝ)
    (A : ComplexMatrix d) :
    (cfc g z * A).trace.re = ∑ k, g (hz.eigenvalues k) *
      ((star (hz.eigenvectorUnitary : ComplexMatrix d) * A * hz.eigenvectorUnitary) k k).re := by
  rw [trace_cfc_mul hz g A, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

theorem threshold_integral {z p : ComplexMatrix d} (hz : z.IsHermitian)
    (h0 : ∀ k, 0 ≤ hz.eigenvalues k) (h1 : ∀ k, hz.eigenvalues k ≤ 1) :
    IntegrableOn (fun t => ‖matrixVector (spectralProjection z t - p)‖ ^ 2) (Set.Ioc 0 1) ∧
      ∫ t in Set.Ioc 0 1, ‖matrixVector (spectralProjection z t - p)‖ ^ 2 =
        ‖matrixVector p‖ ^ 2 + (z.trace.re - 2 * (z * p).trace.re) / d := by
  set V := (hz.eigenvectorUnitary : ComplexMatrix d)
  let c (k : Fin d) : ℝ := ((star V * (1 - (2 : ℂ) • p) * V) k k).re
  have hf (t : ℝ) : ‖matrixVector (spectralProjection z t - p)‖ ^ 2 =
      ‖matrixVector p‖ ^ 2 + (∑ k, (Set.Ici t).indicator (1 : ℝ → ℝ) (hz.eigenvalues k) * c k) /
        d := by
    obtain ⟨he, he'⟩ := spectralProjection_projection z t
    rw [projection_sub_sq he, matrixVector_projection_sq he he']
    have hr := re_trace_cfc_mul hz ((Set.Ici t).indicator 1) (1 - (2 : ℂ) • p)
    rw [re_trace_mul_sub] at hr
    have hr' : (spectralProjection z t).trace.re - 2 * (spectralProjection z t * p).trace.re =
        ∑ k, (Set.Ici t).indicator (1 : ℝ → ℝ) (hz.eigenvalues k) * c k := hr
    rw [← hr']
    ring
  have hk (k : Fin d) := integral_indicator_Ici (h0 k) (h1 k)
  have hi : IntegrableOn (fun t => ∑ k, (Set.Ici t).indicator (1 : ℝ → ℝ) (hz.eigenvalues k) *
      c k) (Set.Ioc 0 1) := integrable_finsetSum _ fun k _ => (hk k).1.mul_const _
  simp only [hf]
  refine ⟨(integrable_const _).add (hi.div_const _), ?_⟩
  rw [integral_add (integrable_const _) (hi.div_const _), setIntegral_const,
    Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul, integral_div,
    integral_finsetSum _ fun k _ => (hk k).1.mul_const _]
  simp only [integral_mul_const, fun k => (hk k).2]
  have hr := re_trace_cfc_mul hz id (1 - (2 : ℂ) • p)
  rw [cfc_id ℝ z hz.isSelfAdjoint, re_trace_mul_sub] at hr
  have hr' : z.trace.re - 2 * (z * p).trace.re = ∑ k, hz.eigenvalues k * c k := hr
  rw [hr']

theorem commutatorEnergy_nonneg {ι : Type*} [Fintype ι] (u : ι → ComplexMatrix d)
    (X : ComplexMatrix d) : 0 ≤ Spectral.commutatorEnergy u X :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Spectral.hilbertSchmidtSq_nonneg _) (by positivity)

theorem integral_commutatorEnergy_le {ι : Type*} [Fintype ι] {u : ι → ComplexMatrix d}
    (hu : ∀ j, u j ∈ unitaryGroup (Fin d) ℂ) {z : ComplexMatrix d} (hz : z.PosSemidef)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun t => Spectral.commutatorEnergy u (spectralProjection z t)) (Set.Ioc a b) ∧
      ∫ t in Set.Ioc a b, Spectral.commutatorEnergy u (spectralProjection z t) ≤
        Real.sqrt (z.trace.re / d / (2 * a) * Spectral.commutatorEnergy u z) := by
  obtain ⟨hint, hle⟩ := Spectral.integral_commutatorEnergy_cfc_indicator_le_sum u hz.1 a b
  refine ⟨hint, hle.trans ?_⟩
  have hcs := Spectral.sum_mul_abs_le_sqrt_mul_sqrt (α := ι × Fin d × Fin d)
    (fun q => Spectral.eigenbasisWeight hz.1 u q.1 q.2.1 q.2.2)
    (fun q => (Set.Ici a).indicator 1 (max (hz.1.eigenvalues q.2.1) (hz.1.eigenvalues q.2.2)))
    (fun q => hz.1.eigenvalues q.2.1 - hz.1.eigenvalues q.2.2)
    (fun q => Spectral.eigenbasisWeight_nonneg _ _ _ _ _)
    (fun q => Spectral.indicator_Ici_nonneg _ _)
    (fun q => Spectral.indicator_Ici_le_one _ _)
  simp only [Fintype.sum_prod_type] at hcs
  refine hcs.trans ?_
  rw [← Spectral.commutatorEnergy_eq_sum hz.1 u, Real.sqrt_mul' _ (commutatorEnergy_nonneg u z)]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have h := Spectral.sum_eigenbasisWeight_mul_indicator_le hu hz ha
  rwa [Fintype.card_fin] at h

theorem exists_spectralProjection_le {ι : Type*} [Fintype ι] {u : ι → ComplexMatrix d}
    (hu : ∀ j, u j ∈ unitaryGroup (Fin d) ℂ) {z p : ComplexMatrix d} (hz : z.PosSemidef)
    (hz' : (1 - z).PosSemidef) {b A α : ℝ} (hb : 0 < b)
    (hb' : 2 * b < 1) (hA : 0 < A) (hα : 0 < α) (hτ : 0 < ‖matrixVector p‖ ^ 2)
    (hD : ‖matrixVector p‖ ^ 2 + (z.trace.re - 2 * (z * p).trace.re) / d ≤ A)
    (hE : Real.sqrt (z.trace.re / d / (2 * b) * Spectral.commutatorEnergy u z) <
      α * b * ‖matrixVector p‖ ^ 2) :
    ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧
      ‖matrixVector (f - p)‖ ^ 2 ≤ A / (1 - 2 * b) ∧
      Spectral.commutatorEnergy u f ≤ α * ‖matrixVector p‖ ^ 2 := by
  let g₁ (t : ℝ) := ‖matrixVector (spectralProjection z t - p)‖ ^ 2
  let g₂ (t : ℝ) := Spectral.commutatorEnergy u (spectralProjection z t)
  obtain ⟨hi₁, he₁⟩ := threshold_integral hz.1 (fun k => hz.eigenvalues_nonneg k)
    (fun k => eigenvalues_le_one hz.1 hz' k)
  obtain ⟨hi₂, he₂⟩ := integral_commutatorEnergy_le hu hz hb 1
  have hsub : Set.Ioc b 1 ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc_left hb.le
  have hi₁' : IntegrableOn g₁ (Set.Ioc b 1) := hi₁.mono_set hsub
  have hm : ∫ t in Set.Ioc b 1, g₁ t ≤ ∫ t in Set.Ioc 0 1, g₁ t :=
    setIntegral_mono_set hi₁ (ae_of_all _ fun t => sq_nonneg _)
      (Filter.Eventually.of_forall fun x hx => hsub hx)
  set S := Real.sqrt (z.trace.re / d / (2 * b) * Spectral.commutatorEnergy u z)
  set τ := ‖matrixVector p‖ ^ 2
  have h2b : 0 < 1 - 2 * b := by linarith
  set c₁ := (1 - 2 * b) / A
  set c₂ := 1 / (α * τ)
  have hc₁ : 0 < c₁ := div_pos h2b hA
  have hc₂ : 0 < c₂ := by positivity
  let h (t : ℝ) := c₁ * g₁ t + c₂ * g₂ t
  have hint : IntegrableOn h (Set.Ioc b 1) := (hi₁'.const_mul c₁).add (hi₂.const_mul c₂)
  have hC : ∫ t in Set.Ioc b 1, h t ≤ c₁ * A + c₂ * S := by
    rw [integral_add (hi₁'.const_mul c₁) (hi₂.const_mul c₂), integral_const_mul,
      integral_const_mul]
    have h₁ : ∫ t in Set.Ioc 0 1, g₁ t ≤ A := he₁.symm ▸ hD
    exact add_le_add (mul_le_mul_of_nonneg_left (hm.trans h₁) hc₁.le)
      (mul_le_mul_of_nonneg_left he₂ hc₂.le)
  have hlt : c₁ * A + c₂ * S < 1 - b := by
    have e₁ : c₁ * A = 1 - 2 * b := div_mul_cancel₀ _ hA.ne'
    have e₂ : c₂ * (α * b * τ) = b := by
      simp only [c₂]
      field_simp
    nlinarith [mul_lt_mul_of_pos_left hE hc₂]
  obtain ⟨t, _, ht⟩ := Spectral.exists_le_of_integral_le (by linarith : b < 1) hint hC
  have ht' : h t < 1 := by
    refine ht.trans_lt ?_
    rw [div_lt_one (by linarith)]
    exact hlt
  have hg₁ : 0 ≤ g₁ t := sq_nonneg _
  have hg₂ : 0 ≤ g₂ t := commutatorEnergy_nonneg u _
  obtain ⟨hf, hf'⟩ := spectralProjection_projection z t
  refine ⟨spectralProjection z t, hf, hf', ?_, ?_⟩
  · rw [le_div_iff₀ h2b]
    have : c₁ * g₁ t < 1 := by nlinarith [mul_nonneg hc₂.le hg₂]
    have e : c₁ * g₁ t * A = g₁ t * (1 - 2 * b) := by
      simp only [c₁]
      field_simp
    nlinarith
  · have : c₂ * g₂ t < 1 := by nlinarith [mul_nonneg hc₁.le hg₁]
    have e : c₂ * g₂ t * (α * τ) = g₂ t := by
      simp only [c₂]
      field_simp
    nlinarith [mul_pos hα hτ]

end

end B0202
