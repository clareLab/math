module

public import B0060.Basic.Defs
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section

namespace B0060

open Statements
open scoped ComplexOrder

universe u

inductive ModelClass
  | finDim
  | faithfulTrace
  | cstar

def ModelClass.model : ModelClass → Model.{u}
  | .finDim => finDimModel
  | .faithfulTrace => faithfulTraceModel
  | .cstar => cstarModel

theorem ModelClass.nontrivial (k : ModelClass) {𝒜 : Type u} [CStarAlgebra 𝒜] (h : k.model 𝒜) :
    Nontrivial 𝒜 := by
  cases k
  · exact h.1
  · exact h.1
  · exact h

section Point

abbrev PointAlg : Type u := C(PUnit.{u + 1}, ℂ)

noncomputable def pointEval : PointAlg.{u} →ₗ[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ PUnit.unit).toLinearMap

theorem pointEval_apply (f : PointAlg.{u}) : pointEval f = f PUnit.unit := rfl

theorem pointAlg_ext {f g : PointAlg.{u}} (h : f PUnit.unit = g PUnit.unit) : f = g :=
  ContinuousMap.ext fun x => by cases x; exact h

theorem pointEval_tracial : IsTracialState pointEval.{u} := by
  refine ⟨rfl, fun a => ?_, fun a b => ?_⟩
  · rw [pointEval_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply]
    exact star_mul_self_nonneg _
  · rw [pointEval_apply, pointEval_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
      mul_comm]

theorem pointEval_faithful (a : PointAlg.{u}) (h : pointEval (star a * a) = 0) : a = 0 := by
  rw [pointEval_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply] at h
  exact pointAlg_ext (by simpa using star_mul_self_eq_zero.mp h)

theorem pointAlg_mem : finDimModel PointAlg.{u} ∧ faithfulTraceModel PointAlg.{u} ∧
    traceModel PointAlg.{u} ∧ cstarModel PointAlg.{u} := by
  have hnt : Nontrivial PointAlg.{u} := inferInstance
  have hfd : FiniteDimensional ℂ PointAlg.{u} :=
    FiniteDimensional.of_injective pointEval.{u} fun f g h => pointAlg_ext h
  exact ⟨⟨hnt, hfd⟩, ⟨hnt, pointEval, pointEval_tracial, pointEval_faithful⟩,
    ⟨pointEval, pointEval_tracial⟩, hnt⟩

theorem ModelClass.pointAlg (k : ModelClass) : k.model PointAlg.{u} := by
  cases k
  · exact pointAlg_mem.1
  · exact pointAlg_mem.2.1
  · exact pointAlg_mem.2.2.2

end Point

section TwoByTwo

abbrev M₂ : Type := CStarMatrix (Fin 2) (Fin 2) ℂ

noncomputable def E₂ : M₂ := CStarMatrix.ofMatrix !![1, 0; 0, 0]

noncomputable def Fθ (θ : ℝ) : M₂ :=
  CStarMatrix.ofMatrix !![(Real.cos θ ^ 2 : ℂ), Real.cos θ * Real.sin θ;
    Real.cos θ * Real.sin θ, Real.sin θ ^ 2]

noncomputable def J₂ : M₂ := CStarMatrix.ofMatrix !![0, 1; -1, 0]

theorem M₂_ext {A B : M₂} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem M₂_mul_apply (A B : M₂) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [CStarMatrix.mul_apply, Fin.sum_univ_two]

theorem M₂_star_apply (A : M₂) (i j : Fin 2) : (star A) i j = star (A j i) :=
  CStarMatrix.star_apply

theorem M₂_one_apply (i j : Fin 2) : (1 : M₂) i j = if i = j then 1 else 0 :=
  CStarMatrix.one_apply

theorem M₂_sub_apply (A B : M₂) (i j : Fin 2) : (A - B) i j = A i j - B i j := rfl

theorem M₂_smul_apply (c : ℂ) (A : M₂) (i j : Fin 2) : (c • A) i j = c * A i j := rfl

theorem E₂_00 : E₂ 0 0 = 1 := rfl
theorem E₂_01 : E₂ 0 1 = 0 := rfl
theorem E₂_10 : E₂ 1 0 = 0 := rfl
theorem E₂_11 : E₂ 1 1 = 0 := rfl

theorem Fθ_00 (θ : ℝ) : Fθ θ 0 0 = (Real.cos θ : ℂ) ^ 2 := rfl
theorem Fθ_01 (θ : ℝ) : Fθ θ 0 1 = (Real.cos θ : ℂ) * Real.sin θ := rfl
theorem Fθ_10 (θ : ℝ) : Fθ θ 1 0 = (Real.cos θ : ℂ) * Real.sin θ := rfl
theorem Fθ_11 (θ : ℝ) : Fθ θ 1 1 = (Real.sin θ : ℂ) ^ 2 := rfl

theorem J₂_00 : J₂ 0 0 = 0 := rfl
theorem J₂_01 : J₂ 0 1 = 1 := rfl
theorem J₂_10 : J₂ 1 0 = -1 := rfl
theorem J₂_11 : J₂ 1 1 = 0 := rfl

theorem cos_sq_add_sin_sq_complex (θ : ℝ) : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq θ

theorem E₂_proj : IsStarProjection E₂ := by
  refine ⟨?_, ?_⟩
  · show E₂ * E₂ = E₂
    refine M₂_ext ?_ ?_ ?_ ?_ <;> simp [M₂_mul_apply, E₂_00, E₂_01, E₂_10, E₂_11]
  · show star E₂ = E₂
    refine M₂_ext ?_ ?_ ?_ ?_ <;> simp [M₂_star_apply, E₂_00, E₂_01, E₂_10, E₂_11]

theorem Fθ_proj (θ : ℝ) : IsStarProjection (Fθ θ) := by
  have h := cos_sq_add_sin_sq_complex θ
  refine ⟨?_, ?_⟩
  · show Fθ θ * Fθ θ = Fθ θ
    refine M₂_ext ?_ ?_ ?_ ?_ <;> simp only [M₂_mul_apply, Fθ_00, Fθ_01, Fθ_10, Fθ_11]
    · linear_combination (Real.cos θ : ℂ) ^ 2 * h
    · linear_combination (Real.cos θ : ℂ) * Real.sin θ * h
    · linear_combination (Real.cos θ : ℂ) * Real.sin θ * h
    · linear_combination (Real.sin θ : ℂ) ^ 2 * h
  · show star (Fθ θ) = Fθ θ
    refine M₂_ext ?_ ?_ ?_ ?_ <;>
      simp only [M₂_star_apply, Fθ_00, Fθ_01, Fθ_10, Fθ_11, Complex.star_def, map_pow, map_mul,
        Complex.conj_ofReal]

theorem comm_E₂_Fθ (θ : ℝ) : E₂ * Fθ θ - Fθ θ * E₂ =
    ((Real.cos θ * Real.sin θ : ℝ) : ℂ) • J₂ := by
  refine M₂_ext ?_ ?_ ?_ ?_ <;>
    simp only [M₂_sub_apply, M₂_smul_apply, M₂_mul_apply, E₂_00, E₂_01, E₂_10, E₂_11, Fθ_00,
      Fθ_01, Fθ_10, Fθ_11, J₂_00, J₂_01, J₂_10, J₂_11] <;> push_cast <;> ring

theorem star_J₂_mul_J₂ : star J₂ * J₂ = 1 := by
  refine M₂_ext ?_ ?_ ?_ ?_ <;>
    simp [M₂_mul_apply, M₂_star_apply, J₂_00, J₂_01, J₂_10, J₂_11]

theorem star_comm_mul_comm_E₂_Fθ (θ : ℝ) :
    star (E₂ * Fθ θ - Fθ θ * E₂) * (E₂ * Fθ θ - Fθ θ * E₂) =
      (((Real.cos θ * Real.sin θ) ^ 2 : ℝ) : ℂ) • 1 := by
  rw [comm_E₂_Fθ, star_smul, smul_mul_smul_comm, star_J₂_mul_J₂, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem norm_map_comm {𝒞 : Type*} [CStarAlgebra 𝒞] [Nontrivial 𝒞] (μ : M₂ →⋆ₐ[ℂ] 𝒞)
    (θ : ℝ) : ‖μ E₂ * μ (Fθ θ) - μ (Fθ θ) * μ E₂‖ = |Real.cos θ * Real.sin θ| := by
  set X := μ E₂ * μ (Fθ θ) - μ (Fθ θ) * μ E₂ with hXdef
  have hX : X = μ (E₂ * Fθ θ - Fθ θ * E₂) := by rw [hXdef, map_sub, map_mul, map_mul]
  have h2 : star X * X = (((Real.cos θ * Real.sin θ) ^ 2 : ℝ) : ℂ) • 1 := by
    rw [hX, ← map_star, ← map_mul, star_comm_mul_comm_E₂_Fθ, map_smul, map_one]
  have h3 : ‖X‖ * ‖X‖ = (Real.cos θ * Real.sin θ) ^ 2 := by
    rw [← CStarRing.norm_star_mul_self, h2, norm_smul, CStarRing.norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [← Real.sqrt_sq (norm_nonneg X), sq, h3, Real.sqrt_sq_eq_abs]

theorem map_comm_ne_zero {𝒞 : Type*} [CStarAlgebra 𝒞] [Nontrivial 𝒞] (μ : M₂ →⋆ₐ[ℂ] 𝒞) :
    μ E₂ * μ (Fθ (Real.pi / 4)) ≠ μ (Fθ (Real.pi / 4)) * μ E₂ := by
  intro h
  have h1 := norm_map_comm μ (Real.pi / 4)
  rw [h, sub_self, norm_zero, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
  have h2 : (0 : ℝ) < √2 / 2 * (√2 / 2) := by positivity
  rw [abs_of_pos h2] at h1
  exact h2.ne h1

noncomputable def trace₂ : M₂ →ₗ[ℂ] ℂ where
  toFun A := (2 : ℂ)⁻¹ * (A 0 0 + A 1 1)
  map_add' A B := by
    simp only [CStarMatrix.add_apply]
    ring
  map_smul' c A := by
    simp only [M₂_smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem trace₂_apply (A : M₂) : trace₂ A = (2 : ℂ)⁻¹ * (A 0 0 + A 1 1) := rfl

theorem trace₂_star_mul_self (A : M₂) :
    trace₂ (star A * A) = (((2 : ℝ)⁻¹ * (‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 0 1‖ ^ 2 +
      ‖A 1 1‖ ^ 2) : ℝ) : ℂ) := by
  simp only [trace₂_apply, M₂_mul_apply, M₂_star_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

theorem trace₂_tracial : IsTracialState trace₂ := by
  refine ⟨?_, fun A => ?_, fun A B => ?_⟩
  · simp only [trace₂_apply, M₂_one_apply]
    norm_num
  · rw [trace₂_star_mul_self]
    exact Complex.zero_le_real.mpr (by positivity)
  · simp only [trace₂_apply, M₂_mul_apply]
    ring

theorem trace₂_faithful (A : M₂) (h : trace₂ (star A * A) = 0) : A = 0 := by
  rw [trace₂_star_mul_self, Complex.ofReal_eq_zero] at h
  have p0 := sq_nonneg (‖A 0 0‖)
  have p1 := sq_nonneg (‖A 1 0‖)
  have p2 := sq_nonneg (‖A 0 1‖)
  have p3 := sq_nonneg (‖A 1 1‖)
  have h00 : ‖A 0 0‖ ^ 2 = 0 := by linarith
  have h10 : ‖A 1 0‖ ^ 2 = 0 := by linarith
  have h01 : ‖A 0 1‖ ^ 2 = 0 := by linarith
  have h11 : ‖A 1 1‖ ^ 2 = 0 := by linarith
  simp only [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h00 h10 h01 h11
  exact M₂_ext h00 h01 h10 h11

theorem ModelClass.m₂ (k : ModelClass) : k.model M₂ := by
  have hnt : Nontrivial M₂ := inferInstance
  cases k
  · exact ⟨hnt, LinearEquiv.finiteDimensional (CStarMatrix.ofMatrixₗ (R := ℂ))⟩
  · exact ⟨hnt, trace₂, trace₂_tracial, trace₂_faithful⟩
  · exact hnt

end TwoByTwo

theorem prod_traceModel (𝒜 ℬ : Type u) [CStarAlgebra 𝒜] [CStarAlgebra ℬ] (τ : ℬ →ₗ[ℂ] ℂ)
    (hτ : IsTracialState τ) : traceModel (𝒜 × ℬ) := by
  refine ⟨τ ∘ₗ LinearMap.snd ℂ 𝒜 ℬ, ?_, fun x => ?_, fun x y => ?_⟩
  · simpa using hτ.1
  · simpa using hτ.2.1 x.2
  · simpa using hτ.2.2 x.2 y.2

end B0060
