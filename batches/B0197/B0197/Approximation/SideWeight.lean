module

public import B0197.Approximation.Rectangle
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set

noncomputable section

variable {l : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def approxSum (S : Finset (Heis l)) (ψ : Heis l → Heis l → ℝ) (v : Heis l → X) (g : Heis l) :
    X :=
  ∑ γ ∈ S, ψ γ g • v γ

def approxDeriv (S : Finset (Heis l)) (ψ : Heis l → Heis l → ℝ) (v : Heis l → X) (g : Heis l)
    (p : (Fin l → ℝ) × (Fin l → ℝ)) : X :=
  ∑ γ ∈ S, horizontalDeriv (ψ γ) g p • v γ

theorem measurable_horizontalDeriv_apply (f : Heis l → ℝ) (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    Measurable fun g => horizontalDeriv f g p := by
  have hc : Measurable (coordEquiv l) := continuous_coord.measurable
  have h1 := (measurable_fderiv_apply_const ℝ (coordRep f)
    ((p, 0) : ((Fin l → ℝ) × (Fin l → ℝ)) × ℝ)).comp hc
  have h2 := (measurable_fderiv_apply_const ℝ (coordRep f)
    ((0, 1) : ((Fin l → ℝ) × (Fin l → ℝ)) × ℝ)).comp hc
  have h3 : Measurable fun g : Heis l => symp g.x g.y p.1 p.2 / 2 := by
    have hx := continuous_x (k := l)
    have hy := continuous_y (k := l)
    have : Continuous fun g : Heis l => symp g.x g.y p.1 p.2 / 2 := by
      unfold symp
      fun_prop
    exact this.measurable
  have key : ∀ g : Heis l, horizontalDeriv f g p =
      fderiv ℝ (coordRep f) (coordEquiv l g) (p, 0) +
        (symp g.x g.y p.1 p.2 / 2) * fderiv ℝ (coordRep f) (coordEquiv l g) (0, 1) := by
    intro g
    rw [horizontalDeriv, ContinuousLinearMap.comp_apply, horizontalFrame_apply, ← smul_eq_mul,
      ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  simp_rw [key]
  exact h1.add (h3.mul h2)

theorem stronglyMeasurable_approxDeriv (S : Finset (Heis l)) (ψ : Heis l → Heis l → ℝ)
    (v : Heis l → X) (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    StronglyMeasurable fun g => approxDeriv S ψ v g p :=
  Finset.stronglyMeasurable_fun_sum S fun γ _ =>
    (measurable_horizontalDeriv_apply (ψ γ) p).stronglyMeasurable.smul_const (v γ)

theorem hasDerivAt_approxSum (S : Finset (Heis l)) (ψ : Heis l → Heis l → ℝ) (v : Heis l → X)
    (g₀ w : Heis l) (t : ℝ) (p : (Fin l → ℝ) × (Fin l → ℝ)) (s : ℝ)
    (hd : ∀ γ ∈ S, DifferentiableAt ℝ (coordRep (ψ γ))
      (coordEquiv l (g₀ * dilation t (w * horiz (s • p))))) :
    HasDerivAt (fun r : ℝ => approxSum S ψ v (g₀ * dilation t (w * horiz (r • p))))
      (t • approxDeriv S ψ v (g₀ * dilation t (w * horiz (s • p))) p) s := by
  have key : ∀ r : ℝ, g₀ * dilation t (w * horiz (r • p)) =
      g₀ * dilation t w * horiz (r • (t • p)) := by
    intro r
    rw [dilation_mul, dilation_horiz, smul_comm, mul_assoc]
  simp_rw [key]
  unfold approxSum approxDeriv
  rw [Finset.smul_sum]
  refine HasDerivAt.fun_sum fun γ hγ => ?_
  have h := (hasDerivAt_comp_mul_horiz (f := ψ γ) (g := g₀ * dilation t w) (p := t • p)
    (s := s) (by rw [← key]; exact hd γ hγ)).smul_const (v γ)
  rwa [map_smul, smul_eq_mul, mul_smul] at h

theorem sideWeight_nonneg {ζ : Heis l → ℝ} (hζ : ∀ u, 0 ≤ ζ u) (g₀ : Heis l) {t : ℝ}
    (ht : 0 < t) (c : Heis l) (p : (Fin l → ℝ) × (Fin l → ℝ)) (g : Heis l) :
    0 ≤ sideWeight ζ g₀ t c p g :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => hζ _)

theorem continuous_sideWeight {ζ : Heis l → ℝ} (hζ : Continuous ζ) (g₀ : Heis l) (t : ℝ)
    (c : Heis l) (p : (Fin l → ℝ) × (Fin l → ℝ)) : Continuous (sideWeight ζ g₀ t c p) := by
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun g s => ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹)) ?_ 0 1
  exact hζ.comp (continuous_mul_heis.comp (((continuous_dilation t⁻¹).comp
    ((continuous_mul_left_heis g₀⁻¹).comp continuous_fst)).prodMk (continuous_inv_heis.comp
      (continuous_mul_heis.comp (continuous_const.prodMk
        ((continuous_horiz_smul p).comp continuous_snd))))))

theorem abs_sideWeight_le {ζ : Heis l → ℝ} {B : ℝ} (hB : ∀ u, |ζ u| ≤ B) (g₀ : Heis l) {t : ℝ}
    (ht : 0 < t) (c : Heis l) (p : (Fin l → ℝ) × (Fin l → ℝ)) (g : Heis l) :
    |sideWeight ζ g₀ t c p g| ≤ (t ^ (2 * l + 2))⁻¹ * B := by
  rw [sideWeight, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := B)
    (f := fun s => ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹)) fun s _ => hB _
  simpa using h

theorem sideWeight_eq_zero [Fact (0 < l)] {ζ : Heis l → ℝ} {ρ : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (c : Heis l)
    (p : (Fin l → ℝ) × (Fin l → ℝ)) {g : Heis l}
    (hg : t * (ρ + heisDist 1 c + horizNorm p) < heisDist g₀ g) :
    sideWeight ζ g₀ t c p g = 0 := by
  have hl : 0 < l := Fact.out
  rw [sideWeight, intervalIntegral.integral_of_le zero_le_one]
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_)
  by_contra hne
  set u := dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹ with hu
  have h1 := hζ u hne
  have hg' : g = g₀ * dilation t (u * (c * horiz (s • p))) :=
    ((rightAffine g₀ (c * horiz (s • p)) ht.ne').right_inv g).symm
  have h2 : heisDist g₀ g = t * heisDist 1 (u * (c * horiz (s • p))) := by
    rw [hg', heisDist_eq_one_left, inv_mul_cancel_left]
    have h := heisDist_dilation hl ht 1 (u * (c * horiz (s • p)))
    rwa [dilation_one] at h
  have h3 : heisDist 1 (u * (c * horiz (s • p))) ≤ ρ + heisDist 1 c + horizNorm p := by
    have t1 := heisDist_triangle hl 1 u (u * (c * horiz (s • p)))
    have t2 := heisDist_triangle hl 1 c (c * horiz (s • p))
    rw [heisDist_eq_one_left u (u * _), inv_mul_cancel_left] at t1
    have t3 : heisDist c (c * horiz (s • p)) ≤ horizNorm p := by
      refine (heisDist_mul_horiz_le c (s • p)).trans ?_
      rw [horizNorm_smul, abs_of_nonneg hs.1.le]
      exact mul_le_of_le_one_left (horizNorm_nonneg p) hs.2
    linarith
  rw [h2] at hg
  nlinarith

end

end B0197
