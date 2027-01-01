module

public import B0207.Base.Heisenberg.LeftInvariantField
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

namespace B0207

theorem realHeisenbergMul_assoc (g h k : ℝ × ℝ × ℝ) :
    realHeisenbergMul (realHeisenbergMul g h) k = realHeisenbergMul g (realHeisenbergMul h k) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [realHeisenbergMul] <;> ring

theorem fderiv_horizontalDirection (v : ℝ × ℝ) (x h : ℝ × ℝ × ℝ) :
    fderiv ℝ (horizontalDirection v) x h = (0, 0, (h.1 * v.2 - h.2.1 * v.1) / 2) := by
  have hd : Differentiable ℝ (horizontalDirection v) :=
    (contDiff_horizontalDirection v (n := 1)).differentiable one_ne_zero
  have hl := ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  rw [one_smul] at hl
  have h1 := (hd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  simp only [id, zero_smul, add_zero] at h1
  set k : ℝ × ℝ × ℝ := (0, 0, (h.1 * v.2 - h.2.1 * v.1) / 2) with hk
  have e : (fun s : ℝ => horizontalDirection v (x + s • h)) =
      fun s => horizontalDirection v x + s • k := by
    funext s
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [hk, horizontalDirection, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
  have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add (horizontalDirection v x)
  rw [one_smul] at h2
  have h1' : HasDerivAt (fun s : ℝ => horizontalDirection v (x + s • h))
      (fderiv ℝ (horizontalDirection v) x h) 0 := h1
  rw [e] at h1'
  exact h1'.unique h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def verticalField (φ : ℝ × ℝ × ℝ → E) (x : ℝ × ℝ × ℝ) : E :=
  fderiv ℝ φ x (0, 0, 1)

theorem contDiff_leftInvariantField_of_le {φ : ℝ × ℝ × ℝ → E} {m n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) (v : ℝ × ℝ) :
    ContDiff ℝ m (leftInvariantField v φ) :=
  (hφ.fderiv_right hmn).clm_apply (contDiff_horizontalDirection v)

theorem contDiff_verticalField_of_le {φ : ℝ × ℝ × ℝ → E} {m n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) : ContDiff ℝ m (verticalField φ) :=
  (hφ.fderiv_right hmn).clm_apply contDiff_const

theorem leftInvariantField_comp_realHeisenbergMul_left {φ : ℝ × ℝ × ℝ → E}
    (hφ : Differentiable ℝ φ) (v : ℝ × ℝ) (h x : ℝ × ℝ × ℝ) :
    leftInvariantField v (fun y => φ (realHeisenbergMul h y)) x =
      leftInvariantField v φ (realHeisenbergMul h x) := by
  have hd : Differentiable ℝ fun y => φ (realHeisenbergMul h y) :=
    hφ.comp ((contDiff_realHeisenbergMul_left h (n := 1)).differentiable one_ne_zero)
  have h1 := hasDerivAt_horizontalLine hd x v 0
  have h2 := hasDerivAt_horizontalLine hφ (realHeisenbergMul h x) v 0
  rw [realHeisenbergMul_horizontalPoint_zero] at h1 h2
  simp only [← realHeisenbergMul_assoc] at h1
  exact h1.unique h2

theorem leftInvariantField_leftInvariantField {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 2 φ)
    (v w : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField w (leftInvariantField v φ) x =
      fderiv ℝ (fderiv ℝ φ) x (horizontalDirection w x) (horizontalDirection v x) +
        ((w.1 * v.2 - w.2 * v.1) / 2) • fderiv ℝ φ x (0, 0, 1) := by
  have hφ1 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hd : Differentiable ℝ (horizontalDirection v) :=
    (contDiff_horizontalDirection v (n := 1)).differentiable one_ne_zero
  have hv : ((0 : ℝ), (0 : ℝ), ((horizontalDirection w x).1 * v.2 -
      (horizontalDirection w x).2.1 * v.1) / 2) =
      ((w.1 * v.2 - w.2 * v.1) / 2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp only [horizontalDirection, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
  show fderiv ℝ (fun y => fderiv ℝ φ y (horizontalDirection v y)) x (horizontalDirection w x) = _
  rw [fderiv_clm_apply (hφ1 x) (hd x), add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, fderiv_horizontalDirection,
    hv, map_smul, add_comm]

theorem leftInvariantField_verticalField {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 2 φ)
    (w : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField w (verticalField φ) x =
      fderiv ℝ (fderiv ℝ φ) x (horizontalDirection w x) (0, 0, 1) := by
  have hφ1 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  show fderiv ℝ (fun y => fderiv ℝ φ y ((0 : ℝ), (0 : ℝ), (1 : ℝ))) x (horizontalDirection w x) = _
  rw [fderiv_clm_apply (hφ1 x) (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

theorem verticalField_leftInvariantField {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 2 φ)
    (v : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    verticalField (leftInvariantField v φ) x =
      fderiv ℝ (fderiv ℝ φ) x (0, 0, 1) (horizontalDirection v x) := by
  have hφ1 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hd : Differentiable ℝ (horizontalDirection v) :=
    (contDiff_horizontalDirection v (n := 1)).differentiable one_ne_zero
  show fderiv ℝ (fun y => fderiv ℝ φ y (horizontalDirection v y)) x ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
    _
  rw [fderiv_clm_apply (hφ1 x) (hd x), add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, fderiv_horizontalDirection]
  simp only [zero_mul, sub_self, zero_div, Prod.mk_zero_zero, map_zero, zero_add]

theorem leftInvariantField_comm {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 2 φ) (v w : ℝ × ℝ)
    (x : ℝ × ℝ × ℝ) :
    leftInvariantField w (leftInvariantField v φ) x -
        leftInvariantField v (leftInvariantField w φ) x =
      (w.1 * v.2 - w.2 * v.1) • verticalField φ x := by
  have hs := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [leftInvariantField_leftInvariantField hφ, leftInvariantField_leftInvariantField hφ,
    hs (horizontalDirection v x) (horizontalDirection w x), add_sub_add_left_eq_sub, ← sub_smul,
    verticalField]
  congr 1
  ring

theorem leftInvariantField_verticalField_comm {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 2 φ)
    (w : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    leftInvariantField w (verticalField φ) x = verticalField (leftInvariantField w φ) x := by
  have hs := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [leftInvariantField_verticalField hφ, verticalField_leftInvariantField hφ, hs]

theorem leftInvariantField_nilpotent {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 3 φ) (v w : ℝ × ℝ)
    (x : ℝ × ℝ × ℝ) :
    leftInvariantField v (leftInvariantField v (leftInvariantField w φ)) x -
        (2 : ℝ) • leftInvariantField v (leftInvariantField w (leftInvariantField v φ)) x +
      leftInvariantField w (leftInvariantField v (leftInvariantField v φ)) x = 0 := by
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 (leftInvariantField w φ) :=
    contDiff_leftInvariantField_of_le hφ (by norm_num) w
  have hv2 : ContDiff ℝ 2 (leftInvariantField v φ) :=
    contDiff_leftInvariantField_of_le hφ (by norm_num) v
  have hvw : ContDiff ℝ 1 (leftInvariantField v (leftInvariantField w φ)) :=
    contDiff_leftInvariantField_of_le hw2 (by norm_num) v
  have hwv : ContDiff ℝ 1 (leftInvariantField w (leftInvariantField v φ)) :=
    contDiff_leftInvariantField_of_le hv2 (by norm_num) w
  have hT : ContDiff ℝ 1 (verticalField φ) := contDiff_verticalField_of_le h2 (by norm_num)
  have key : leftInvariantField v (leftInvariantField w φ) -
      leftInvariantField w (leftInvariantField v φ) =
      (v.1 * w.2 - v.2 * w.1) • verticalField φ := by
    funext y
    exact leftInvariantField_comm h2 w v y
  have e1 : leftInvariantField v (leftInvariantField v (leftInvariantField w φ)) x -
      leftInvariantField v (leftInvariantField w (leftInvariantField v φ)) x =
      (v.1 * w.2 - v.2 * w.1) • leftInvariantField v (verticalField φ) x := by
    rw [← leftInvariantField_sub (hvw.differentiable one_ne_zero)
      (hwv.differentiable one_ne_zero), key,
      leftInvariantField_smul _ (hT.differentiable one_ne_zero)]
  have e2 := leftInvariantField_comm hv2 w v x
  rw [leftInvariantField_verticalField_comm h2] at e1
  have e : ∀ a b c : E, a - (2 : ℝ) • b + c = (a - b) - (b - c) := fun a b c => by
    rw [two_smul]
    abel
  rw [e, e1, e2, sub_self]

end B0207
