module

public import B0197.Heis.Measure
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0197

open Statements Filter Topology

noncomputable section

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem symp_smul_right (c : ℝ) (x y x' y' : Fin k → ℝ) :
    symp x y (c • x') (c • y') = c * symp x y x' y' := by
  simpa using symp_smul 1 c x y x' y'

def horizontalFrame (g : Heis k) :
    ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p, symp g.x g.y p.1 p.2 / 2)
      map_add' := fun p q => Prod.ext rfl (by
        show symp g.x g.y (p.1 + q.1) (p.2 + q.2) / 2 =
          symp g.x g.y p.1 p.2 / 2 + symp g.x g.y q.1 q.2 / 2
        rw [symp_add_right]
        ring)
      map_smul' := fun c p => Prod.ext rfl (by
        show symp g.x g.y (c • p.1) (c • p.2) / 2 = c * (symp g.x g.y p.1 p.2 / 2)
        rw [symp_smul_right]
        ring) }

theorem horizontalFrame_apply (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    horizontalFrame g p = (p, symp g.x g.y p.1 p.2 / 2) := rfl

def coordRep {F : Type*} (f : Heis k → F) : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ → F :=
  fun e => f ((coordEquiv k).symm e)

theorem coordRep_coordEquiv {F : Type*} (f : Heis k → F) (g : Heis k) :
    coordRep f (coordEquiv k g) = f g :=
  rfl

def horizontalDeriv (f : Heis k → E) (g : Heis k) : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] E :=
  (fderiv ℝ (coordRep f) (coordEquiv k g)).comp (horizontalFrame g)

theorem horiz_zero : horiz (0 : (Fin k → ℝ) × (Fin k → ℝ)) = 1 := rfl

theorem coordEquiv_mul_horiz (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (s : ℝ) :
    coordEquiv k (g * horiz (s • p)) = coordEquiv k g + s • horizontalFrame g p := by
  rw [horizontalFrame_apply]
  refine Prod.ext rfl ?_
  show g.t + 0 + symp g.x g.y (s • p.1) (s • p.2) / 2 = g.t + s * (symp g.x g.y p.1 p.2 / 2)
  rw [symp_smul_right]
  ring

theorem horizontalFrame_mul_horiz (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (s : ℝ) :
    horizontalFrame (g * horiz (s • p)) p = horizontalFrame g p := by
  rw [horizontalFrame_apply, horizontalFrame_apply]
  refine Prod.ext rfl ?_
  show symp (g.x + s • p.1) (g.y + s • p.2) p.1 p.2 / 2 = symp g.x g.y p.1 p.2 / 2
  have h0 : symp (s • p.1) (s • p.2) p.1 p.2 = 0 := by
    unfold symp
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [symp_add_left, h0, add_zero]

theorem hasDerivAt_comp_mul_horiz {f : Heis k → E} {g : Heis k}
    {p : (Fin k → ℝ) × (Fin k → ℝ)} {s : ℝ}
    (hf : DifferentiableAt ℝ (coordRep f) (coordEquiv k (g * horiz (s • p)))) :
    HasDerivAt (fun t : ℝ => f (g * horiz (t • p)))
      (horizontalDeriv f (g * horiz (s • p)) p) s := by
  have h1 : HasDerivAt (fun t : ℝ => coordEquiv k g + t • horizontalFrame g p)
      (horizontalFrame g p) s := by
    simpa using ((hasDerivAt_id s).smul_const (horizontalFrame g p)).const_add (coordEquiv k g)
  have h2 := hf.hasFDerivAt
  rw [coordEquiv_mul_horiz] at h2
  have h3 := h2.comp_hasDerivAt s h1
  have e : (fun t : ℝ => f (g * horiz (t • p))) =
      coordRep f ∘ fun t : ℝ => coordEquiv k g + t • horizontalFrame g p := by
    funext t
    show f _ = f ((coordEquiv k).symm (coordEquiv k g + t • horizontalFrame g p))
    rw [← coordEquiv_mul_horiz, Equiv.symm_apply_apply]
  rw [e, horizontalDeriv, ContinuousLinearMap.comp_apply, horizontalFrame_mul_horiz,
    coordEquiv_mul_horiz]
  exact h3

theorem hasDerivAt_comp_mul_horiz_zero {f : Heis k → E} {g : Heis k}
    {p : (Fin k → ℝ) × (Fin k → ℝ)} (hf : DifferentiableAt ℝ (coordRep f) (coordEquiv k g)) :
    HasDerivAt (fun t : ℝ => f (g * horiz (t • p))) (horizontalDeriv f g p) 0 := by
  have h := hasDerivAt_comp_mul_horiz (s := 0) (p := p)
    (by rwa [zero_smul, horiz_zero, mul_one] : DifferentiableAt ℝ (coordRep f)
      (coordEquiv k (g * horiz ((0 : ℝ) • p))))
  rwa [zero_smul, horiz_zero, mul_one] at h

theorem horizontalDeriv_eq_of_hasDerivAt {f : Heis k → E} {g : Heis k}
    {p : (Fin k → ℝ) × (Fin k → ℝ)} {v : E}
    (hf : DifferentiableAt ℝ (coordRep f) (coordEquiv k g))
    (h : HasDerivAt (fun t : ℝ => f (g * horiz (t • p))) v 0) : horizontalDeriv f g p = v :=
  (hasDerivAt_comp_mul_horiz_zero hf).unique h

theorem horiz_smul_mul_horiz_smul (s t : ℝ) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    horiz (s • p) * horiz (t • p) = horiz ((s + t) • p) := by
  rw [horiz_add_of_symp]
  ext i
  · simp [horiz, add_smul]
  · simp [horiz, add_smul]
  · show symp (s • p.1) (s • p.2) (t • p.1) (t • p.2) / 2 = 0
    rw [symp_smul, symp_self, mul_zero, zero_div]

theorem hasDerivAt_comp_mul_horiz_of_zero {f : Heis k → E} {D : Heis k → E} {g : Heis k}
    {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hD : ∀ g' : Heis k, HasDerivAt (fun t : ℝ => f (g' * horiz (t • p))) (D g') 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (g * horiz (t • p))) (D (g * horiz (s • p))) s := by
  have h1 : HasDerivAt (fun t : ℝ => f (g * horiz (s • p) * horiz (t • p)))
      (D (g * horiz (s • p))) (s + -s) := by
    rw [add_neg_cancel]
    exact hD _
  have h2 := HasDerivAt.comp_add_const s (-s) h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show f (g * horiz (t • p)) = f (g * horiz (s • p) * horiz ((t + -s) • p))
  rw [mul_assoc, horiz_smul_mul_horiz_smul, show s + (t + -s) = t by ring]

theorem stepBound_iff_of_hasDerivAt {f : Heis k → E}
    {D : Heis k → (Fin k → ℝ) × (Fin k → ℝ) → E}
    (hD : ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
      HasDerivAt (fun t : ℝ => f (g * horiz (t • p))) (D g p) 0) {M : ℝ} :
    (∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)), ‖f (g * horiz p) - f g‖ ≤ M * horizNorm p) ↔
      ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)), ‖D g p‖ ≤ M * horizNorm p := by
  constructor
  · intro h g p
    have hd := (hD g p).tendsto_slope_zero
    refine le_of_tendsto hd.norm ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : |t| ≠ 0 := abs_ne_zero.2 ht
    simp only [zero_add, zero_smul, horiz_zero, mul_one]
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    calc |t|⁻¹ * ‖f (g * horiz (t • p)) - f g‖ ≤ |t|⁻¹ * (M * horizNorm (t • p)) :=
          mul_le_mul_of_nonneg_left (h g _) (inv_nonneg.2 (abs_nonneg t))
      _ = M * horizNorm p := by
          rw [horizNorm_smul]
          field_simp
  · intro h g p
    have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t : ℝ => f (g * horiz (t • p))) (C := M * horizNorm p)
      (fun t _ => (hasDerivAt_comp_mul_horiz_of_zero (fun g' => hD g' p) t).hasDerivWithinAt)
      (fun t _ => h _ p)
    simpa only [one_smul, zero_smul, horiz_zero, mul_one] using key

theorem stepBound_iff_horizontalDeriv_bound {f : Heis k → E}
    (hf : Differentiable ℝ (coordRep f)) {M : ℝ} :
    (∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)), ‖f (g * horiz p) - f g‖ ≤ M * horizNorm p) ↔
      ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
        ‖horizontalDeriv f g p‖ ≤ M * horizNorm p :=
  stepBound_iff_of_hasDerivAt fun g _ => hasDerivAt_comp_mul_horiz_zero (hf (coordEquiv k g))

theorem contDiff_coord_mul_left {n : WithTop ℕ∞} (h : Heis k) :
    ContDiff ℝ n fun e => coordEquiv k (h * (coordEquiv k).symm e) := by
  show ContDiff ℝ n fun e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ =>
      (((h.x + e.1.1, h.y + e.1.2), h.t + e.2 + symp h.x h.y e.1.1 e.1.2 / 2) :
        ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
  unfold symp
  fun_prop

theorem contDiff_coord_dilation {n : WithTop ℕ∞} (c : ℝ) :
    ContDiff ℝ n fun e => coordEquiv k (dilation c ((coordEquiv k).symm e)) := by
  show ContDiff ℝ n fun e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ =>
      (((c • e.1.1, c • e.1.2), c ^ 2 * e.2) : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
  fun_prop

theorem contDiff_coordRep_mul_left {n : WithTop ℕ∞} {f : Heis k → E} (h : Heis k)
    (hf : ContDiff ℝ n (coordRep f)) : ContDiff ℝ n (coordRep fun x => f (h * x)) :=
  hf.comp (contDiff_coord_mul_left h)

theorem contDiff_coordRep_dilation {n : WithTop ℕ∞} {f : Heis k → E} (c : ℝ)
    (hf : ContDiff ℝ n (coordRep f)) : ContDiff ℝ n (coordRep fun x => f (dilation c x)) :=
  hf.comp (contDiff_coord_dilation c)

theorem differentiable_coordRep_mul_left {f : Heis k → E} (h : Heis k)
    (hf : Differentiable ℝ (coordRep f)) : Differentiable ℝ (coordRep fun x => f (h * x)) :=
  hf.comp ((contDiff_coord_mul_left (n := 1) h).differentiable one_ne_zero)

theorem differentiable_coordRep_dilation {f : Heis k → E} (c : ℝ)
    (hf : Differentiable ℝ (coordRep f)) :
    Differentiable ℝ (coordRep fun x => f (dilation c x)) :=
  hf.comp ((contDiff_coord_dilation (n := 1) c).differentiable one_ne_zero)

theorem horizontalDeriv_mul_left {f : Heis k → E} (hf : Differentiable ℝ (coordRep f))
    (h g : Heis k) : horizontalDeriv (fun x => f (h * x)) g = horizontalDeriv f (h * g) := by
  have hf' := differentiable_coordRep_mul_left h hf
  refine ContinuousLinearMap.ext fun p => ?_
  refine horizontalDeriv_eq_of_hasDerivAt (hf' _) ?_
  have := hasDerivAt_comp_mul_horiz_zero (p := p) (hf (coordEquiv k (h * g)))
  simpa only [mul_assoc] using this

theorem horizontalDeriv_dilation {f : Heis k → E} (hf : Differentiable ℝ (coordRep f))
    (c : ℝ) (g : Heis k) :
    horizontalDeriv (fun x => f (dilation c x)) g = c • horizontalDeriv f (dilation c g) := by
  have hf' := differentiable_coordRep_dilation c hf
  refine ContinuousLinearMap.ext fun p => ?_
  refine horizontalDeriv_eq_of_hasDerivAt (hf' _) ?_
  have h1 := hasDerivAt_comp_mul_horiz_zero (p := p) (hf (coordEquiv k (dilation c g)))
  have h1' : HasDerivAt (fun t : ℝ => f (dilation c g * horiz (t • p)))
      (horizontalDeriv f (dilation c g) p) ((fun t : ℝ => c * t) 0) := by
    simpa using h1
  have h2 : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h3 := HasDerivAt.scomp (0 : ℝ) h1' h2
  have e : (fun t : ℝ => f (dilation c (g * horiz (t • p)))) =
      (fun t : ℝ => f (dilation c g * horiz (t • p))) ∘ fun t : ℝ => c * t := by
    funext t
    simp only [Function.comp_apply, dilation_mul, dilation_horiz, smul_smul]
  show HasDerivAt _ (c • horizontalDeriv f (dilation c g) p) 0
  rw [e]
  exact h3

end

end B0197
