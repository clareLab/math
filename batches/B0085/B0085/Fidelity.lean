module

public import B0085.Matrix.Support
public import B0085.Statements.Main

@[expose] public section

namespace B0085

open Matrix Statements
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posSemidef_sqrt_mul_mul {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (hρ.1.cfc Real.sqrt * σ * hρ.1.cfc Real.sqrt).PosSemidef := by
  have h := hσ.mul_mul_conjTranspose_same (hρ.1.cfc Real.sqrt)
  rwa [conjTranspose_cfc] at h

theorem fidelity_eq {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ = ((posSemidef_sqrt_mul_mul hρ hσ).1.cfc Real.sqrt).trace.re := by
  unfold fidelity
  rw [hρ.1.cfc_eq Real.sqrt, (posSemidef_sqrt_mul_mul hρ hσ).1.cfc_eq Real.sqrt]

theorem fidelity_nonneg {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ fidelity ρ σ := by
  rw [fidelity_eq hρ hσ, ← sum_eigenvalues_eq_re_trace]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem sqrt_mul_sqrt_mul_conjTranspose {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt * (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt)ᴴ =
      hρ.1.cfc Real.sqrt * σ * hρ.1.cfc Real.sqrt := by
  rw [conjTranspose_mul, conjTranspose_cfc, conjTranspose_cfc]
  calc _ = hρ.1.cfc Real.sqrt * (hσ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) *
        hρ.1.cfc Real.sqrt := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [cfc_sqrt_mul_self hσ]

theorem fidelity_eq_swap {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ = ((posSemidef_sqrt_mul_mul hσ hρ).1.cfc Real.sqrt).trace.re := by
  set Y := hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt with hY
  have h₁ := (posSemidef_self_mul_conjTranspose Y).1
  have h₂ := (posSemidef_conjTranspose_mul_self Y).1
  have e₁ : Y * Yᴴ = hρ.1.cfc Real.sqrt * σ * hρ.1.cfc Real.sqrt :=
    sqrt_mul_sqrt_mul_conjTranspose hρ hσ
  have e₂ : Yᴴ * Y = hσ.1.cfc Real.sqrt * ρ * hσ.1.cfc Real.sqrt := by
    have h := sqrt_mul_sqrt_mul_conjTranspose hσ hρ
    rw [hY]
    rw [conjTranspose_mul, conjTranspose_cfc, conjTranspose_cfc] at h ⊢
    exact h
  rw [fidelity_eq hρ hσ, ← cfc_congr_matrix e₁ h₁, ← cfc_congr_matrix e₂ h₂,
    ← sum_eigenvalues_eq_re_trace, ← sum_eigenvalues_eq_re_trace]
  exact sum_eigenvalues_mul_conjTranspose Y h₁ h₂ Real.sqrt_zero

theorem norm_trace_le_fidelity {K : Type} [Fintype K] {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) {A B : Matrix ι K ℂ} (hA : A * Aᴴ = ρ) (hB : B * Bᴴ = σ) :
    ‖(Aᴴ * B).trace‖ ≤ fidelity ρ σ := by
  obtain ⟨hVA, hV⟩ := factor_through_sqrt hρ hA
  obtain ⟨hWB, hW⟩ := factor_through_sqrt hσ hB
  generalize hρ.1.cfc pseudoInverseSqrt * A = V at hVA hV
  generalize hσ.1.cfc pseudoInverseSqrt * B = W at hWB hW
  have hN : ((hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) *
      (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt)ᴴ).PosSemidef :=
    posSemidef_self_mul_conjTranspose _
  obtain ⟨hZY, hZ⟩ := factor_through_sqrt hN rfl
  generalize hN.1.cfc pseudoInverseSqrt * (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) = Z
    at hZY hZ
  have hRR : hN.1.cfc (fun x => Real.sqrt (Real.sqrt x)) *
      hN.1.cfc (fun x => Real.sqrt (Real.sqrt x)) = hN.1.cfc Real.sqrt := by
    rw [cfc_mul_cfc]
    exact cfc_congr_eigenvalues _ fun k => Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hRh := conjTranspose_cfc hN.1 (fun x => Real.sqrt (Real.sqrt x))
  generalize hN.1.cfc (fun x => Real.sqrt (Real.sqrt x)) = R at hRR hRh
  have hRZ : R * R * Z = hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt := by rw [hRR, hZY]
  have htr : (Aᴴ * B).trace = ((Vᴴ * R) * (R * Z * W)).trace := by
    rw [← hVA, ← hWB, conjTranspose_mul, conjTranspose_cfc]
    calc (Vᴴ * hρ.1.cfc Real.sqrt * (hσ.1.cfc Real.sqrt * W)).trace
        = (Vᴴ * (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) * W).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (R * R * Z) * W).trace := by rw [hRZ]
      _ = ((Vᴴ * R) * (R * Z * W)).trace := by simp only [Matrix.mul_assoc]
  have h1 : frobeniusNorm (Vᴴ * R) ≤ frobeniusNorm R :=
    frobeniusNorm_mul_le_left (C := Vᴴ) (by rw [conjTranspose_conjTranspose]; exact hV) R
  have h2 : frobeniusNorm (R * Z * W) ≤ frobeniusNorm R :=
    (frobeniusNorm_mul_le_right hW (R * Z)).trans (frobeniusNorm_mul_le_right hZ R)
  have hF : frobeniusNorm R * frobeniusNorm R = fidelity ρ σ := by
    rw [← sq, frobeniusNorm_sq_eq_re_trace, hRh, hRR, fidelity_eq hρ hσ,
      cfc_congr_matrix (sqrt_mul_sqrt_mul_conjTranspose hρ hσ) hN.1
        (posSemidef_sqrt_mul_mul hρ hσ).1]
  calc ‖(Aᴴ * B).trace‖ = ‖((Vᴴ * R) * (R * Z * W)).trace‖ := by rw [htr]
    _ ≤ frobeniusNorm (Vᴴ * R) * frobeniusNorm (R * Z * W) := norm_trace_mul_le _ _
    _ ≤ frobeniusNorm R * frobeniusNorm R :=
        mul_le_mul h1 h2 (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)
    _ = fidelity ρ σ := hF

theorem exists_trace_eq_fidelity {D : Type} [Fintype D] {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (M : Matrix ι D ℂ) :
    ∃ T : Matrix ι D ℂ, (σ - hσ.1.cfc Real.sqrt * T * (hσ.1.cfc Real.sqrt * T)ᴴ).PosSemidef ∧
      (Mᴴ * hσ.1.cfc Real.sqrt * T).trace = (fidelity (M * Mᴴ) σ : ℂ) := by
  set X := Mᴴ * hσ.1.cfc Real.sqrt with hX
  have hQ : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  obtain ⟨-, hT⟩ := factor_through_sqrt hQ (C := Xᴴ) (by rw [conjTranspose_conjTranspose])
  refine ⟨hQ.1.cfc pseudoInverseSqrt * Xᴴ, ?_, ?_⟩
  · have h := posSemidef_sub_congr hT (hσ.1.cfc Real.sqrt)
    rw [Matrix.mul_one, cfc_sqrt_mul_conjTranspose hσ] at h
    convert h using 2
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hMM : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  have eQ : Xᴴ * X = hσ.1.cfc Real.sqrt * (M * Mᴴ) * hσ.1.cfc Real.sqrt := by
    rw [hX, conjTranspose_mul, conjTranspose_cfc, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have h1 : (X * (hQ.1.cfc pseudoInverseSqrt * Xᴴ)).trace = (hQ.1.cfc Real.sqrt).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    calc (Xᴴ * X * hQ.1.cfc pseudoInverseSqrt).trace
        = (hQ.1.cfc (fun x => x) * hQ.1.cfc pseudoInverseSqrt).trace := by rw [cfc_id_eq]
      _ = (hQ.1.cfc Real.sqrt).trace := by
          rw [cfc_mul_cfc]
          congr 1
          exact cfc_congr_eigenvalues _ fun k =>
            mul_pseudoInverseSqrt (hQ.eigenvalues_nonneg k)
  rw [h1, trace_cfc_eq_ofReal, fidelity_eq_swap hMM hσ,
    cfc_congr_matrix eQ hQ.1 (posSemidef_sqrt_mul_mul hσ hMM).1]

theorem fidelity_sq_le {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ^ 2 ≤ ρ.trace.re * σ.trace.re := by
  obtain ⟨T, hT, htr⟩ := exists_trace_eq_fidelity hσ (hρ.1.cfc Real.sqrt)
  rw [cfc_sqrt_mul_conjTranspose hρ] at htr
  have h0 := fidelity_nonneg hρ hσ
  have h1 : fidelity ρ σ ≤ frobeniusNorm (hρ.1.cfc Real.sqrt)ᴴ *
      frobeniusNorm (hσ.1.cfc Real.sqrt * T) := by
    have h := norm_trace_mul_le (hρ.1.cfc Real.sqrt)ᴴ (hσ.1.cfc Real.sqrt * T)
    rwa [← Matrix.mul_assoc, htr, Complex.norm_real, Real.norm_of_nonneg h0] at h
  have h2 : frobeniusNorm (hρ.1.cfc Real.sqrt)ᴴ ^ 2 = ρ.trace.re := by
    rw [frobeniusNorm_sq_eq_re_trace, conjTranspose_conjTranspose, cfc_sqrt_mul_conjTranspose hρ]
  have h3 : frobeniusNorm (hσ.1.cfc Real.sqrt * T) ^ 2 ≤ σ.trace.re := by
    rw [frobeniusNorm_sq_eq_re_trace']
    exact re_trace_le_of_posSemidef_sub hT
  have h4 := frobeniusNorm_nonneg (hρ.1.cfc Real.sqrt)ᴴ
  have h5 := frobeniusNorm_nonneg (hσ.1.cfc Real.sqrt * T)
  calc fidelity ρ σ ^ 2 ≤ (frobeniusNorm (hρ.1.cfc Real.sqrt)ᴴ *
        frobeniusNorm (hσ.1.cfc Real.sqrt * T)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = frobeniusNorm (hρ.1.cfc Real.sqrt)ᴴ ^ 2 * frobeniusNorm (hσ.1.cfc Real.sqrt * T) ^ 2 := by
        ring
    _ ≤ ρ.trace.re * σ.trace.re := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h3 (re_trace_nonneg hρ)

theorem trace_le_fidelity_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ρ.trace.re ≤ fidelity ρ ρ := by
  have h := norm_trace_le_fidelity hρ hρ (cfc_sqrt_mul_conjTranspose hρ)
    (cfc_sqrt_mul_conjTranspose hρ)
  rw [conjTranspose_cfc, cfc_sqrt_mul_self hρ] at h
  exact (Complex.re_le_norm _).trans h

theorem fidelity_submatrix {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity (ρ.submatrix e e) (σ.submatrix e e) = fidelity ρ σ := by
  have hρ' := (posSemidef_submatrix_equiv e).mpr hρ
  have hσ' := (posSemidef_submatrix_equiv e).mpr hσ
  rw [fidelity_eq hρ' hσ', fidelity_eq hρ hσ]
  have e1 : hρ'.1.cfc Real.sqrt * σ.submatrix e e * hρ'.1.cfc Real.sqrt =
      (hρ.1.cfc Real.sqrt * σ * hρ.1.cfc Real.sqrt).submatrix e e := by
    rw [cfc_submatrix e hρ.1 hρ'.1, submatrix_mul_equiv, submatrix_mul_equiv]
  have hX := (posSemidef_sqrt_mul_mul hρ hσ).1
  rw [cfc_congr_matrix e1 _ ((posSemidef_submatrix_equiv e).mpr (posSemidef_sqrt_mul_mul hρ hσ)).1,
    cfc_submatrix e hX, trace_submatrix_equiv]

end B0085
