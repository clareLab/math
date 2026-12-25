module

public import B0122.Statements.Main
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace B0122

open B0077
open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def rotationGenerator (u v : n → ℂ) : Matrix n n ℂ :=
  Complex.I • (vecMulVec v (star u) - vecMulVec u (star v))

noncomputable def rotationPath (u v : n → ℂ) (θ s : ℝ) : Matrix n n ℂ :=
  1 + ((Real.cos (s * θ) - 1 : ℝ) : ℂ) • (rotationGenerator u v * rotationGenerator u v) -
    (Complex.I * (Real.sin (s * θ) : ℂ)) • rotationGenerator u v

omit [DecidableEq n] in
theorem vecMulVec_mulVec_eq (a b w : n → ℂ) : vecMulVec a b *ᵥ w = (b ⬝ᵥ w) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_eq_of_mulVec_eq {M N : Matrix n n ℂ} (h : ∀ w, M *ᵥ w = N *ᵥ w) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_rotationGenerator (u v : n → ℂ) : (rotationGenerator u v).IsHermitian := by
  rw [IsHermitian, rotationGenerator, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star, star_star, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

section Orthonormal

variable {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)

omit [DecidableEq n] in
theorem star_dotProduct_swap (x y : n → ℂ) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  rw [star_dotProduct, star_star, dotProduct_comm]

omit [DecidableEq n] in
theorem rotationGenerator_mulVec (w : n → ℂ) :
    rotationGenerator u v *ᵥ w =
      Complex.I • ((star u ⬝ᵥ w) • v - (star v ⬝ᵥ w) • u) := by
  rw [rotationGenerator, smul_mulVec, sub_mulVec, vecMulVec_mulVec_eq,
    vecMulVec_mulVec_eq]

include hu hv huv

omit [DecidableEq n] hv in
theorem rotationGenerator_mulVec_left : rotationGenerator u v *ᵥ u = Complex.I • v := by
  have hvu : star v ⬝ᵥ u = 0 := by rw [← star_dotProduct_swap, huv, star_zero]
  rw [rotationGenerator_mulVec, hu, hvu, one_smul, zero_smul, sub_zero]

omit [DecidableEq n] hu in
theorem rotationGenerator_mulVec_right : rotationGenerator u v *ᵥ v = -Complex.I • u := by
  rw [rotationGenerator_mulVec, hv, huv, one_smul, zero_smul, zero_sub, smul_neg, neg_smul]

omit [DecidableEq n] in
theorem rotationGenerator_sq_mulVec (w : n → ℂ) :
    (rotationGenerator u v * rotationGenerator u v) *ᵥ w =
      (star u ⬝ᵥ w) • u + (star v ⬝ᵥ w) • v := by
  rw [← mulVec_mulVec, rotationGenerator_mulVec (u := u) (v := v) w, mulVec_smul, mulVec_sub,
    mulVec_smul, mulVec_smul, rotationGenerator_mulVec_left hu huv,
    rotationGenerator_mulVec_right hv huv]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, neg_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem rotationGenerator_cube :
    rotationGenerator u v * (rotationGenerator u v * rotationGenerator u v) =
      rotationGenerator u v := by
  apply matrix_eq_of_mulVec_eq
  intro w
  rw [← mulVec_mulVec, rotationGenerator_sq_mulVec hu hv huv, mulVec_add, mulVec_smul,
    mulVec_smul, rotationGenerator_mulVec_left hu huv,
    rotationGenerator_mulVec_right hv huv, rotationGenerator_mulVec]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, neg_mul]
  ring

theorem rotationPath_mulVec_left (θ s : ℝ) :
    rotationPath u v θ s *ᵥ u =
      ((Real.cos (s * θ) : ℝ) : ℂ) • u + ((Real.sin (s * θ) : ℝ) : ℂ) • v := by
  have hvu : star v ⬝ᵥ u = 0 := by rw [← star_dotProduct_swap, huv, star_zero]
  rw [rotationPath, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec,
    rotationGenerator_sq_mulVec hu hv huv, smul_mulVec,
    rotationGenerator_mulVec_left hu huv, hu, hvu, one_smul, zero_smul, add_zero]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring_nf
  rw [Complex.I_sq]
  ring

end Orthonormal

theorem rotationPath_zero (u v : n → ℂ) (θ : ℝ) : rotationPath u v θ 0 = 1 := by
  simp [rotationPath]

theorem hasDerivAt_rotationPath (u v : n → ℂ) (θ s : ℝ) :
    HasDerivAt (rotationPath u v θ)
      (((-(θ * Real.sin (s * θ)) : ℝ) : ℂ) • (rotationGenerator u v * rotationGenerator u v) -
        (Complex.I * ((θ * Real.cos (s * θ) : ℝ) : ℂ)) • rotationGenerator u v) s := by
  have hc : HasDerivAt (fun t : ℝ => ((Real.cos (t * θ) - 1 : ℝ) : ℂ))
      (((-(θ * Real.sin (s * θ))) : ℝ) : ℂ) s := by
    have h : HasDerivAt (fun t : ℝ => Real.cos (t * θ) - 1) (-(θ * Real.sin (s * θ))) s := by
      have h0 := ((hasDerivAt_mul_const θ (x := s)).cos).sub_const 1
      rwa [show -Real.sin (s * θ) * θ = -(θ * Real.sin (s * θ)) by ring] at h0
    exact h.ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => Complex.I * ((Real.sin (t * θ) : ℝ) : ℂ))
      (Complex.I * ((θ * Real.cos (s * θ) : ℝ) : ℂ)) s := by
    have h : HasDerivAt (fun t : ℝ => Real.sin (t * θ)) (θ * Real.cos (s * θ)) s := by
      have h0 := (hasDerivAt_mul_const θ (x := s)).sin
      rwa [show Real.cos (s * θ) * θ = θ * Real.cos (s * θ) by ring] at h0
    exact h.ofReal_comp.const_mul Complex.I
  have h1 := (hc.smul_const (rotationGenerator u v * rotationGenerator u v)).const_add 1
  have h2 := h1.sub (hs.smul_const (rotationGenerator u v))
  exact h2

theorem rotationPath_derivative_eq {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = 0) (θ s : ℝ) :
    ((-(θ * Real.sin (s * θ)) : ℝ) : ℂ) • (rotationGenerator u v * rotationGenerator u v) -
        (Complex.I * ((θ * Real.cos (s * θ) : ℝ) : ℂ)) • rotationGenerator u v =
      -Complex.I • ((θ : ℂ) • rotationGenerator u v * rotationPath u v θ s) := by
  have hK := rotationGenerator_cube hu hv huv
  set K := rotationGenerator u v with hKdef
  have e : (θ : ℂ) • K * rotationPath u v θ s =
      (θ : ℂ) • K + ((θ * (Real.cos (s * θ) - 1) : ℝ) : ℂ) • K -
        ((θ : ℂ) * (Complex.I * (Real.sin (s * θ) : ℂ))) • (K * K) := by
    rw [rotationPath, ← hKdef, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_smul, hK, smul_sub, smul_add, smul_smul, smul_smul]
    push_cast
    ring_nf
  rw [e]
  simp only [smul_sub, smul_add, smul_smul]
  have hI : -Complex.I * ((θ : ℂ) * (Complex.I * (Real.sin (s * θ) : ℂ))) =
      ((θ * Real.sin (s * θ) : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hI]
  push_cast
  module


theorem lipschitzWith_mul_left (A : Matrix n n ℂ) :
    LipschitzWith ‖A‖₊ fun X : Matrix n n ℂ => A * X := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mul_sub]
  exact norm_mul_le A (X - Y)

theorem eqOn_of_hasDerivWithinAt_mul_left (A : Matrix n n ℂ) {V W : ℝ → Matrix n n ℂ}
    (hV0 : V 0 = 1) (hW0 : W 0 = 1)
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V (A * V s) (Set.Icc 0 1) s)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt W (A * W s) (Set.Icc 0 1) s) :
    Set.EqOn V W (Set.Icc 0 1) := by
  have hmono : ∀ {F : ℝ → Matrix n n ℂ},
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (A * F s) (Set.Icc 0 1) s) →
      ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt F (A * F s) (Set.Ici s) s := by
    intro F hF s hs
    exact (hF s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Set.Icc_subset_Icc_left hs.1))
  have hcont : ∀ {F : ℝ → Matrix n n ℂ},
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (A * F s) (Set.Icc 0 1) s) →
      ContinuousOn F (Set.Icc 0 1) := fun hF s hs => (hF s hs).continuousWithinAt
  exact ODE_solution_unique (v := fun _ X => A * X) (fun _ => lipschitzWith_mul_left A)
    (hcont hV) (hmono hV) (hcont hW) (hmono hW) (by rw [hV0, hW0])

theorem hasDerivWithinAt_rotationPath {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) (θ s : ℝ) :
    HasDerivWithinAt (rotationPath u v θ)
      (-Complex.I • ((θ : ℂ) • rotationGenerator u v * rotationPath u v θ s)) (Set.Icc 0 1) s := by
  rw [← rotationPath_derivative_eq hu hv huv]
  exact (hasDerivAt_rotationPath u v θ s).hasDerivWithinAt

theorem eqOn_rotationPath {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = 0) (θ : ℝ) {V : ℝ → Matrix n n ℂ} (hV0 : V 0 = 1)
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt V (-Complex.I • ((θ : ℂ) • rotationGenerator u v * V s)) (Set.Icc 0 1) s) :
    Set.EqOn V (rotationPath u v θ) (Set.Icc 0 1) := by
  have hA : ∀ X : Matrix n n ℂ, -Complex.I • ((θ : ℂ) • rotationGenerator u v * X) =
      (-Complex.I • ((θ : ℂ) • rotationGenerator u v)) * X := fun X => by
    simp only [Matrix.smul_mul]
  refine eqOn_of_hasDerivWithinAt_mul_left (-Complex.I • ((θ : ℂ) • rotationGenerator u v))
    hV0 (rotationPath_zero u v θ) (fun s hs => ?_) (fun s hs => ?_)
  · rw [← hA]
    exact hV s hs
  · rw [← hA]
    exact hasDerivWithinAt_rotationPath hu hv huv θ s

theorem eqOn_one_of_hasDerivWithinAt_zero {V : ℝ → Matrix n n ℂ} (hV0 : V 0 = 1)
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V (-Complex.I • ((0 : Matrix n n ℂ) * V s))
      (Set.Icc 0 1) s) :
    Set.EqOn V (fun _ => 1) (Set.Icc 0 1) := by
  refine eqOn_of_hasDerivWithinAt_mul_left 0 hV0 rfl (fun s hs => ?_) (fun s _ => ?_)
  · have h := hV s hs
    simpa using h
  · simpa using (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (1 : Matrix n n ℂ))

end B0122
