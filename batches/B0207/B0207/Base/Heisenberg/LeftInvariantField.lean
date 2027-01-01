module

public import B0207.Base.Heisenberg.HaarMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace B0207

open Set

def horizontalPoint (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, v.2, 0)

noncomputable def horizontalDirection (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, v.2, (x.1 * v.2 - x.2.1 * v.1) / 2)

theorem realHeisenbergMul_horizontalPoint (x : ℝ × ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    realHeisenbergMul x (horizontalPoint (t • v)) = x + t • horizontalDirection v x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [realHeisenbergMul, horizontalPoint, horizontalDirection, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem horizontalDirection_add_smul (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) (t : ℝ) :
    horizontalDirection v (x + t • horizontalDirection v x) = horizontalDirection v x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [horizontalDirection, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
  ring

theorem horizontalDirection_add (v w : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    horizontalDirection (v + w) x = horizontalDirection v x + horizontalDirection w x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [horizontalDirection, Prod.fst_add, Prod.snd_add]
  ring

theorem horizontalDirection_smul (c : ℝ) (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    horizontalDirection (c • v) x = c • horizontalDirection v x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [horizontalDirection, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem realHeisenbergMul_horizontalPoint_add (x : ℝ × ℝ × ℝ) (v : ℝ × ℝ) (s t : ℝ) :
    realHeisenbergMul (realHeisenbergMul x (horizontalPoint (s • v))) (horizontalPoint (t • v)) =
      realHeisenbergMul x (horizontalPoint ((s + t) • v)) := by
  rw [realHeisenbergMul_horizontalPoint, realHeisenbergMul_horizontalPoint,
    realHeisenbergMul_horizontalPoint, horizontalDirection_add_smul, add_smul, add_assoc]

theorem realHeisenbergMul_horizontalPoint_zero (x : ℝ × ℝ × ℝ) (v : ℝ × ℝ) :
    realHeisenbergMul x (horizontalPoint ((0 : ℝ) • v)) = x := by
  rw [realHeisenbergMul_horizontalPoint, zero_smul, add_zero]

theorem realHeisenbergMul_horizontalPoint_neg (x : ℝ × ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    realHeisenbergMul (realHeisenbergMul x (horizontalPoint (t • v))) (horizontalPoint (-t • v)) =
      x := by
  rw [realHeisenbergMul_horizontalPoint_add, add_neg_cancel,
    realHeisenbergMul_horizontalPoint_zero]

theorem continuous_horizontalDirection (v : ℝ × ℝ) : Continuous (horizontalDirection v) := by
  unfold horizontalDirection
  fun_prop

theorem contDiff_horizontalDirection (v : ℝ × ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (horizontalDirection v) := by
  unfold horizontalDirection
  fun_prop

theorem contDiff_realHeisenbergMul_right (h : ℝ × ℝ × ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun g => realHeisenbergMul g h := by
  unfold realHeisenbergMul
  fun_prop

theorem contDiff_realHeisenbergMul_left (h : ℝ × ℝ × ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (realHeisenbergMul h) := by
  unfold realHeisenbergMul
  fun_prop

theorem continuous_realHeisenbergMul : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    realHeisenbergMul p.1 p.2 := by
  unfold realHeisenbergMul
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def leftInvariantField (v : ℝ × ℝ) (φ : ℝ × ℝ × ℝ → E) (x : ℝ × ℝ × ℝ) : E :=
  fderiv ℝ φ x (horizontalDirection v x)

theorem hasDerivAt_horizontalLine {φ : ℝ × ℝ × ℝ → E} (hφ : Differentiable ℝ φ)
    (x : ℝ × ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => φ (realHeisenbergMul x (horizontalPoint (s • v))))
      (leftInvariantField v φ (realHeisenbergMul x (horizontalPoint (t • v)))) t := by
  simp_rw [realHeisenbergMul_horizontalPoint]
  rw [leftInvariantField, horizontalDirection_add_smul]
  have h := ((hasDerivAt_id t).smul_const (horizontalDirection v x)).const_add x
  rw [one_smul] at h
  exact (hφ _).hasFDerivAt.comp_hasDerivAt t h

theorem leftInvariantField_comp_horizontalPoint {φ : ℝ × ℝ × ℝ → E} (hφ : Differentiable ℝ φ)
    (v : ℝ × ℝ) (s : ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField v (fun y => φ (realHeisenbergMul y (horizontalPoint (s • v)))) x =
      leftInvariantField v φ (realHeisenbergMul x (horizontalPoint (s • v))) := by
  have hd : Differentiable ℝ fun y => φ (realHeisenbergMul y (horizontalPoint (s • v))) :=
    hφ.comp ((contDiff_realHeisenbergMul_right _ (n := 1)).differentiable one_ne_zero)
  have h1 := hasDerivAt_horizontalLine hd x v 0
  rw [realHeisenbergMul_horizontalPoint_zero] at h1
  have h2 := (hasDerivAt_horizontalLine hφ x v (0 + s)).comp_add_const 0 s
  simp only [realHeisenbergMul_horizontalPoint_add] at h1
  rw [zero_add] at h2
  exact h1.unique h2

theorem leftInvariantField_add_left (v w : ℝ × ℝ) (φ : ℝ × ℝ × ℝ → E) (x : ℝ × ℝ × ℝ) :
    leftInvariantField (v + w) φ x = leftInvariantField v φ x + leftInvariantField w φ x := by
  rw [leftInvariantField, horizontalDirection_add, map_add]
  rfl

theorem leftInvariantField_smul_left (c : ℝ) (v : ℝ × ℝ) (φ : ℝ × ℝ × ℝ → E)
    (x : ℝ × ℝ × ℝ) : leftInvariantField (c • v) φ x = c • leftInvariantField v φ x := by
  rw [leftInvariantField, horizontalDirection_smul, map_smul]
  rfl

theorem leftInvariantField_add {φ ψ : ℝ × ℝ × ℝ → E} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField v (φ + ψ) x = leftInvariantField v φ x + leftInvariantField v ψ x := by
  rw [leftInvariantField, fderiv_add (hφ x) (hψ x)]
  rfl

theorem leftInvariantField_sub {φ ψ : ℝ × ℝ × ℝ → E} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField v (φ - ψ) x = leftInvariantField v φ x - leftInvariantField v ψ x := by
  rw [leftInvariantField, fderiv_sub (hφ x) (hψ x)]
  rfl

theorem leftInvariantField_smul (c : ℝ) {φ : ℝ × ℝ × ℝ → E} (hφ : Differentiable ℝ φ)
    (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField v (c • φ) x = c • leftInvariantField v φ x := by
  rw [leftInvariantField, fderiv_const_smul (hφ x)]
  rfl

theorem leftInvariantField_const (c : E) (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField v (fun _ => c) x = 0 := by
  rw [leftInvariantField, fderiv_const_apply]
  rfl

theorem continuous_leftInvariantField {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 1 φ) (v : ℝ × ℝ) :
    Continuous (leftInvariantField v φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_horizontalDirection v)

theorem contDiff_leftInvariantField {φ : ℝ × ℝ × ℝ → E} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ (n + 1) φ) (v : ℝ × ℝ) : ContDiff ℝ n (leftInvariantField v φ) :=
  (hφ.fderiv_right le_rfl).clm_apply (contDiff_horizontalDirection v)

theorem support_leftInvariantField_subset (φ : ℝ × ℝ × ℝ → E) (v : ℝ × ℝ) :
    Function.support (leftInvariantField v φ) ⊆ tsupport φ := by
  intro x hx
  refine support_fderiv_subset ℝ fun h0 => hx ?_
  rw [leftInvariantField, h0]
  rfl

theorem hasCompactSupport_leftInvariantField {φ : ℝ × ℝ × ℝ → E} (hφ : HasCompactSupport φ)
    (v : ℝ × ℝ) : HasCompactSupport (leftInvariantField v φ) :=
  hφ.mono' (support_leftInvariantField_subset φ v)

theorem norm_horizontalLine_sub_le {φ : ℝ × ℝ × ℝ → E} (hφ : Differentiable ℝ φ) {C : ℝ}
    {v : ℝ × ℝ} (hC : ∀ x, ‖leftInvariantField v φ x‖ ≤ C) (x : ℝ × ℝ × ℝ) (t : ℝ) :
    ‖φ (realHeisenbergMul x (horizontalPoint (t • v))) - φ x‖ ≤ C * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ (realHeisenbergMul x (horizontalPoint (s • v))))
    (fun s _ => (hasDerivAt_horizontalLine hφ x v s).hasDerivWithinAt)
    (fun s _ => hC _) convex_univ (mem_univ 0) (mem_univ t)
  rwa [realHeisenbergMul_horizontalPoint_zero, sub_zero, Real.norm_eq_abs] at h

theorem exists_bound_leftInvariantField {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : ℝ × ℝ) : ∃ C, ∀ x, ‖leftInvariantField v φ x‖ ≤ C :=
  (continuous_leftInvariantField hφ v).bounded_above_of_compact_support
    (hasCompactSupport_leftInvariantField hφc v)

end B0207
