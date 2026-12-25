module

public import B0127.Complexity.Level
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace B0127

open Filter Topology
open scoped Matrix

variable {N : ℕ}

theorem map_polyEval {𝒜 ℬ F : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [Algebra ℂ ℬ]
    [FunLike F 𝒜 ℬ] [AlgHomClass F ℂ 𝒜 ℬ] (f : F) (x : Gen → 𝒜) (p : Poly Gen) :
    f (polyEval x p) = polyEval (fun g => f (x g)) p := by
  rw [polyEval, map_list_sum, List.map_map, polyEval]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply, map_smul, map_list_prod, List.map_map]
  rfl

theorem continuous_list_prod_map (w : List Gen) :
    Continuous fun Y : Gen → Matrix (Fin N) (Fin N) ℂ => (w.map Y).prod := by
  induction w with
  | nil => exact continuous_const
  | cons g w ihw =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_apply g).mul ihw

theorem continuous_polyEval (p : Poly Gen) :
    Continuous fun Y : Gen → Matrix (Fin N) (Fin N) ℂ => polyEval Y p := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    simp only [polyEval_cons]
    exact ((continuous_list_prod_map t.2).const_smul (Complex.I ^ t.1)).add ih

theorem continuous_hsNormSq :
    Continuous fun A : Matrix (Fin N) (Fin N) ℂ => hsNormSq (toM.symm A) :=
  (Complex.continuous_re.comp ((continuous_id.matrix_conjTranspose.matrix_mul
    continuous_id).matrix_trace)).div_const _

theorem continuous_re_trace_pow (k : ℕ) :
    Continuous fun A : Matrix (Fin N) (Fin N) ℂ => (Matrix.trace ((Aᴴ * A) ^ k)).re :=
  Complex.continuous_re.comp (((continuous_id.matrix_conjTranspose.matrix_mul
    continuous_id).pow k).matrix_trace)

theorem tendsto_floor_div (x : ℝ) :
    Tendsto (fun D : ℕ => (⌊(D : ℝ) * x⌋ : ℝ) / D) atTop (𝓝 x) := by
  have h1 : Tendsto (fun D : ℕ => x - 1 / (D : ℝ)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with D hD
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h2 := Int.lt_floor_add_one ((D : ℝ) * x)
    rw [le_div_iff₀ hD']
    have h3 : (x - 1 / (D : ℝ)) * D = D * x - 1 := by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with D hD
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    rw [div_le_iff₀ hD', mul_comm]
    exact Int.floor_le _

noncomputable def roundMat (D : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r s => ((⌊(D : ℝ) * (A r s).re⌋ : ℤ) : ℂ) +
    ((⌊(D : ℝ) * (A r s).im⌋ : ℤ) : ℂ) * Complex.I

theorem roundMat_zero (D : ℕ) : roundMat D (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  ext r s
  simp [roundMat]

theorem tendsto_roundMat (A : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun D : ℕ => ((D : ℂ))⁻¹ • roundMat D A) atTop (𝓝 A) := by
  refine tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun s => ?_
  have hre := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_floor_div (A r s).re)
  have him := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_floor_div (A r s).im)
  have h := hre.add (him.mul_const Complex.I)
  rw [Complex.re_add_im] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hD)
  simp only [Function.comp_apply, roundMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  push_cast
  field_simp

theorem tendsto_hermRound {A : Matrix (Fin N) (Fin N) ℂ} (hA : Aᴴ = A) :
    Tendsto (fun D : ℕ => (((2 * D : ℕ) : ℂ))⁻¹ • (roundMat D A + (roundMat D A)ᴴ)) atTop
      (𝓝 A) := by
  have h1 := tendsto_roundMat A
  have h2 := ((continuous_id.matrix_conjTranspose (R := ℂ)).tendsto A).comp h1
  have h3 := (h1.add h2).const_smul ((1 / 2 : ℂ))
  rw [Function.comp_def] at h3
  simp only [id, hA, ← two_smul ℂ A, smul_smul] at h3
  norm_num at h3
  refine h3.congr fun D => ?_
  have e : ((1 / 2 : ℂ) * (D : ℂ)⁻¹) = (((2 * D : ℕ) : ℂ))⁻¹ := by
    push_cast
    rw [mul_inv]
    ring
  rw [smul_smul, smul_smul, e, ← smul_add]

namespace MatCode

def intTerms (z : ℤ) (u r s : ℕ) : MatCode :=
  if 0 ≤ z then List.replicate z.toNat (u, r, s) else List.replicate (-z).toNat (u + 2, r, s)

noncomputable def roundCode (D : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : MatCode :=
  (List.finRange N).flatMap fun r => (List.finRange N).flatMap fun s =>
    intTerms ⌊(D : ℝ) * (A r s).re⌋ 0 r s ++ intTerms ⌊(D : ℝ) * (A r s).im⌋ 1 r s

theorem valM_replicate (k : ℕ) (t : ℕ × ℕ × ℕ) :
    valM N (List.replicate k t) = (k : ℂ) • (Complex.I ^ t.1 • unitM N t.2.1 t.2.2) := by
  induction k with
  | zero => simp [valM_nil]
  | succ k ih => rw [List.replicate_succ, valM_cons, ih]; push_cast; rw [add_smul, one_smul,
      add_comm]

theorem valM_intTerms (z : ℤ) (u r s : ℕ) :
    valM N (intTerms z u r s) = (z : ℂ) • (Complex.I ^ u • unitM N r s) := by
  unfold intTerms
  split_ifs with hz
  · rw [valM_replicate]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hz
  · rw [valM_replicate, pow_add, Complex.I_sq, mul_neg_one, neg_smul, smul_neg, ← neg_smul]
    congr 1
    have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have h2 : (((-z).toNat : ℕ) : ℂ) = ((-z : ℤ) : ℂ) := by exact_mod_cast this
    rw [h2]
    push_cast
    ring

theorem valM_flatMap {α : Type*} (l : List α) (f : α → MatCode) :
    valM N (l.flatMap f) = (l.map fun a => valM N (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, valM_append, ih, List.map_cons, List.sum_cons]

theorem valM_roundCode (D : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    valM N (roundCode D A) = roundMat D A := by
  rw [roundCode, valM_flatMap, ← Fin.sum_univ_def]
  simp only [valM_flatMap, ← Fin.sum_univ_def, valM_append, valM_intTerms]
  conv_rhs => rw [Matrix.matrix_eq_sum_single (roundMat D A)]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have hu : unitM N r s = Matrix.single r s 1 := by
    unfold unitM
    rw [dite_eq_left ⟨r.isLt, s.isLt⟩]
  rw [hu, pow_zero, one_smul, pow_one, Matrix.smul_single, Matrix.smul_single,
    Matrix.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, ← Matrix.single_add]
  simp [roundMat]

end MatCode

end B0127
