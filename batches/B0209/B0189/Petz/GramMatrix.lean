module

public import B0189.Petz.GramCompletion

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

section

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def blockInclusion (i : ι) : Matrix (ι × κ) κ ℂ :=
  of fun x j => if x = (i, j) then 1 else 0

theorem blockInclusion_mul (i j : ι) :
    (blockInclusion (κ := κ) i)ᴴ * blockInclusion (κ := κ) j =
      if i = j then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · simp [blockInclusion, Matrix.one_apply, hij, eq_comm]
  · simp [blockInclusion, hij, Ne.symm hij]

theorem norm_blockInclusion_le (i : ι) : ‖blockInclusion (κ := κ) i‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (blockInclusion (κ := κ) i)
  simp only [blockInclusion_mul, ↓reduceIte] at h
  have h1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (1 : Matrix κ κ ℂ) zero_le_one).2 le_rfl
  nlinarith

theorem posSemidef_smul_one_sub_of_norm_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {r : ℝ} (h : ‖A‖ ≤ r) : (r • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self A hA
  rw [Algebra.algebraMap_eq_smul_one] at h1
  have h2 : (‖A‖ • (1 : Matrix ι ι ℂ) - A).PosSemidef := h1
  have h3 := (posSemidef_smul_of_nonneg (PosSemidef.one (n := ι) (R := ℂ))
    (sub_nonneg.2 h)).add h2
  rwa [sub_smul, ← add_sub_assoc, sub_add_cancel] at h3

theorem exists_gram_of_norm_le {D : ι → ι → Matrix κ κ ℂ} (hD : ∀ i j, (D i j)ᴴ = D j i)
    {δ : ℝ} (hδ : ∀ i j, ‖D i j‖ ≤ δ) {r : ℝ} (hr : Fintype.card ι * (Fintype.card ι * δ) ≤ r) :
    ∃ W : ι → Matrix (ι × κ) κ ℂ, ∀ i j,
      (W i)ᴴ * W j = r • (if i = j then 1 else 0) - D i j := by
  let E : ι → Matrix (ι × κ) κ ℂ := blockInclusion
  let A := ∑ i, ∑ j, E i * D i j * (E j)ᴴ
  have hA : A.IsHermitian := by
    change Aᴴ = A
    simp only [A, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hD]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_assoc]
  have hnorm : ‖A‖ ≤ r := by
    calc ‖A‖ ≤ ∑ i, ∑ j, ‖E i * D i j * (E j)ᴴ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _i : ι, ∑ _j : ι, δ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          calc _ ≤ ‖E i * D i j‖ * ‖(E j)ᴴ‖ := l2_opNorm_mul _ _
            _ ≤ ‖E i‖ * ‖D i j‖ * ‖E j‖ := by
              rw [l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
            _ ≤ 1 * ‖D i j‖ * 1 := by
              gcongr <;> exact norm_blockInclusion_le _
            _ ≤ δ := by simpa using hδ i j
      _ ≤ r := by simpa using hr
  have hps := posSemidef_smul_one_sub_of_norm_le hA hnorm
  let B := cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) (r • (1 : Matrix (ι × κ) (ι × κ) ℂ) - A)
  have hBh : Bᴴ = B := cfc_predicate (fun x : ℝ => x ^ (1 / 2 : ℝ))
    (r • (1 : Matrix (ι × κ) (ι × κ) ℂ) - A)
  have hBB : B * B = r • 1 - A := cfc_rpow_half_mul_self hps
  refine ⟨fun i => B * E i, fun i j => ?_⟩
  have hE : ∀ i j, (E i)ᴴ * E j = if i = j then 1 else 0 := blockInclusion_mul
  have hblock : (E i)ᴴ * A * E j = D i j := by
    simp only [A, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc, hE, ite_mul,
      Matrix.one_mul, Matrix.zero_mul]
    simp only [Matrix.mul_assoc, hE, mul_ite, Matrix.mul_one, Matrix.mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [conjTranspose_mul, hBh, ← Matrix.mul_assoc, Matrix.mul_assoc _ B B, hBB,
    Matrix.mul_sub, Matrix.sub_mul, hblock, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hE]

end

end B0189

end
