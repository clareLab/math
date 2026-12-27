module

public import B0098.Classification.Basic
public import B0098.Matrix.Kraus

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem star_dotProduct_vecMulVec_mulVec (a b : ι × κ → ℂ) :
    star a ⬝ᵥ (vecMulVec b (star b) *ᵥ a) = (star a ⬝ᵥ b) * star (star a ⬝ᵥ b) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem exists_lift (A : Matrix ι κ ℂ) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (k₀ : κ) :
    ∃ σ' : Matrix (ι × κ) (ι × κ) ℂ, σ'.PosSemidef ∧
      (fun i i' => ∑ k, σ' (i, k) (i', k)) = σ ∧
      traceNorm ((posSemidef_self_mul_conjTranspose A).1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) ^ 2 ≤
        (star (fun p : ι × κ => A p.1 p.2) ⬝ᵥ (σ' *ᵥ fun p => A p.1 p.2)).re := by
  have hτ := posSemidef_self_mul_conjTranspose A
  obtain ⟨W, hW, -, htr⟩ := exists_polar (hτ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt)
    (posSemidef_conjTranspose_mul_self _)
  obtain ⟨-, hG⟩ := factor_through_sqrt hτ (C := A) rfl
  have hGA : hτ.1.cfc pseudoInverseSqrt * A * Aᴴ = hτ.1.cfc Real.sqrt := by
    calc hτ.1.cfc pseudoInverseSqrt * A * Aᴴ = hτ.1.cfc pseudoInverseSqrt * (A * Aᴴ) :=
          Matrix.mul_assoc _ _ _
      _ = hτ.1.cfc pseudoInverseSqrt * hτ.1.cfc (fun x => x) := by rw [cfc_id_eq]
      _ = hτ.1.cfc Real.sqrt := by
          rw [cfc_mul_cfc]
          exact cfc_congr_eigenvalues _ fun k => by
            rw [mul_comm]
            exact mul_pseudoInverseSqrt (hτ.eigenvalues_nonneg k)
  generalize hτ.1.cfc pseudoInverseSqrt * A = G at hG hGA
  have h1 : (1 - W * (G * Gᴴ) * Wᴴ).PosSemidef := by
    have h := hW.add (hG.mul_mul_conjTranspose_same W)
    convert h using 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  have hR : (σ - hσ.1.cfc Real.sqrt * W * G * (hσ.1.cfc Real.sqrt * W * G)ᴴ).PosSemidef := by
    have h := h1.mul_mul_conjTranspose_same (hσ.1.cfc Real.sqrt)
    convert h using 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, cfc_sqrt_mul_conjTranspose hσ,
      conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hz0 : (Aᴴ * (hσ.1.cfc Real.sqrt * W * G)).trace =
      (traceNorm (hτ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) : ℂ) := by
    calc (Aᴴ * (hσ.1.cfc Real.sqrt * W * G)).trace =
          (hσ.1.cfc Real.sqrt * W * G * Aᴴ).trace := trace_mul_comm _ _
      _ = (hσ.1.cfc Real.sqrt * W * hτ.1.cfc Real.sqrt).trace := by
          rw [Matrix.mul_assoc (hσ.1.cfc Real.sqrt * W) G Aᴴ, hGA]
      _ = (hτ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt * W).trace := trace_mul_cycle _ _ _
      _ = _ := htr
  generalize hσ.1.cfc Real.sqrt * W * G = B at hR hz0
  have hz : star (fun p : ι × κ => A p.1 p.2) ⬝ᵥ (fun p => B p.1 p.2) =
      (traceNorm (hτ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) : ℂ) := by
    rw [← hz0]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_comm
  have hE := posSemidef_vecMulVec_self_star (fun k : κ => if k = k₀ then (1 : ℂ) else 0)
  refine ⟨vecMulVec (fun p : ι × κ => B p.1 p.2) (star fun p : ι × κ => B p.1 p.2) +
      (σ - B * Bᴴ) ⊗ₖ vecMulVec (fun k : κ => if k = k₀ then (1 : ℂ) else 0)
        (star fun k : κ => if k = k₀ then (1 : ℂ) else 0),
    (posSemidef_vecMulVec_self_star _).add (hR.kronecker hE), ?_, ?_⟩
  · funext i i'
    have hsum : ∑ k : κ, (if k = k₀ then (1 : ℂ) else 0) * star (if k = k₀ then (1 : ℂ) else 0) =
        1 := by simp
    simp only [Matrix.add_apply, vecMulVec_apply, kroneckerMap_apply, Pi.star_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one, Matrix.sub_apply,
      Matrix.mul_apply, conjTranspose_apply]
    ring
  · have hpos := (hR.kronecker hE).dotProduct_mulVec_nonneg (fun p : ι × κ => A p.1 p.2)
    have h0 := (Complex.le_def.mp hpos).1
    rw [Complex.zero_re] at h0
    rw [add_mulVec, dotProduct_add, Complex.add_re, star_dotProduct_vecMulVec_mulVec, hz]
    generalize traceNorm (hτ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) = t
    have hst : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [hst, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    linarith

theorem purification_lift : PurificationLift := by
  intro ι κ _ _ _ _ _ ψ σ hσ
  have hA : (Matrix.of fun i k => ψ (i, k)) * (Matrix.of fun i k => ψ (i, k))ᴴ =
      Matrix.of fun i i' => ∑ k, ψ (i, k) * star (ψ (i', k)) := by
    ext i i'
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
  obtain ⟨σ', h1, h2, h3⟩ := exists_lift (Matrix.of fun i k => ψ (i, k)) hσ
    (Classical.arbitrary κ)
  refine ⟨σ', h1, h2, ?_⟩
  rw [← hA, sqrt_eq_cfc (posSemidef_self_mul_conjTranspose _), sqrt_eq_cfc hσ]
  exact h3

end B0098
