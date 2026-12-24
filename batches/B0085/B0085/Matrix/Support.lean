module

public import B0085.Matrix.Frobenius

@[expose] public section

namespace B0085

open Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem cfc_sqrt_mul_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    hρ.1.cfc Real.sqrt * hρ.1.cfc Real.sqrt = ρ := by
  rw [cfc_mul_cfc]
  exact (cfc_congr_eigenvalues _ fun k => Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)).trans
    (cfc_id_eq _)

theorem posSemidef_cfc_sqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (hρ.1.cfc Real.sqrt).PosSemidef :=
  posSemidef_cfc hρ.1 fun _ => Real.sqrt_nonneg _

theorem cfc_sqrt_mul_conjTranspose {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    hρ.1.cfc Real.sqrt * (hρ.1.cfc Real.sqrt)ᴴ = ρ := by
  rw [conjTranspose_cfc, cfc_sqrt_mul_self hρ]

theorem posSemidef_one_sub_cfc_heaviside {R : Matrix ι ι ℂ} (hR : R.IsHermitian) :
    (1 - hR.cfc heaviside).PosSemidef := by
  rw [← cfc_const_one hR]
  exact posSemidef_cfc_sub hR fun k => heaviside_le_one _

theorem cfc_heaviside_mul_eq {R : Matrix ι ι ℂ} (hR : R.PosSemidef) {C : Matrix ι κ ℂ}
    (h : (R - C * Cᴴ).PosSemidef) : hR.1.cfc heaviside * C = C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = hR.1.cfc (fun x => 1 - heaviside x) := ⟨_, rfl⟩
  have hQR : Q * R * Qᴴ = 0 := by
    rw [hQ, conjTranspose_cfc]
    calc hR.1.cfc (fun x => 1 - heaviside x) * R * hR.1.cfc (fun x => 1 - heaviside x)
        = hR.1.cfc (fun x => 1 - heaviside x) * hR.1.cfc (fun x => x) *
            hR.1.cfc (fun x => 1 - heaviside x) := by rw [cfc_id_eq]
      _ = hR.1.cfc (fun x => (1 - heaviside x) * x * (1 - heaviside x)) := by
          rw [cfc_mul_cfc, cfc_mul_cfc]
      _ = hR.1.cfc (fun _ => 0) := cfc_congr_eigenvalues _ fun k => by
          rw [sub_mul, one_mul, heaviside_mul_self (hR.eigenvalues_nonneg k), sub_self, zero_mul]
      _ = 0 := by
          rw [cfc_eq_conj]
          simp
  have h1 := posSemidef_sub_congr h Q
  rw [hQR, zero_sub] at h1
  have hX : (Q * C) * (Q * C)ᴴ = 0 := by
    refine eq_zero_of_posSemidef_of_neg (posSemidef_self_mul_conjTranspose _) ?_
    convert h1 using 2
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hX0 : Q * C = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hX, trace_zero])
  have hQ' : Q = 1 - hR.1.cfc heaviside := by
    rw [hQ, cfc_sub, cfc_const_one]
  rw [hQ', Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hX0
  exact hX0.symm

theorem cfc_pseudoInverseSqrt_conj {R : Matrix ι ι ℂ} (hR : R.PosSemidef) :
    hR.1.cfc pseudoInverseSqrt * R * hR.1.cfc pseudoInverseSqrt = hR.1.cfc heaviside := by
  calc hR.1.cfc pseudoInverseSqrt * R * hR.1.cfc pseudoInverseSqrt
      = hR.1.cfc pseudoInverseSqrt * hR.1.cfc (fun x => x) * hR.1.cfc pseudoInverseSqrt := by
        rw [cfc_id_eq]
    _ = hR.1.cfc heaviside := by
        rw [cfc_mul_cfc, cfc_mul_cfc]
        exact cfc_congr_eigenvalues _ fun k => pseudoInverseSqrt_mul_mul _

theorem factor_through_sqrt {R : Matrix ι ι ℂ} (hR : R.PosSemidef) {C : Matrix ι κ ℂ}
    (h : C * Cᴴ = R) :
    hR.1.cfc Real.sqrt * (hR.1.cfc pseudoInverseSqrt * C) = C ∧
      (1 - (hR.1.cfc pseudoInverseSqrt * C) * (hR.1.cfc pseudoInverseSqrt * C)ᴴ).PosSemidef := by
  constructor
  · rw [← Matrix.mul_assoc, cfc_mul_cfc,
      cfc_congr_eigenvalues hR.1 (g := heaviside) fun k =>
        sqrt_mul_pseudoInverseSqrt (hR.eigenvalues_nonneg k)]
    exact cfc_heaviside_mul_eq hR (by rw [h, sub_self]; exact PosSemidef.zero)
  · have e : (hR.1.cfc pseudoInverseSqrt * C) * (hR.1.cfc pseudoInverseSqrt * C)ᴴ =
        hR.1.cfc heaviside := by
      rw [conjTranspose_mul, conjTranspose_cfc]
      calc hR.1.cfc pseudoInverseSqrt * C * (Cᴴ * hR.1.cfc pseudoInverseSqrt)
          = hR.1.cfc pseudoInverseSqrt * (C * Cᴴ) * hR.1.cfc pseudoInverseSqrt := by
            simp only [Matrix.mul_assoc]
        _ = hR.1.cfc heaviside := by rw [h, cfc_pseudoInverseSqrt_conj hR]
    rw [e]
    exact posSemidef_one_sub_cfc_heaviside hR.1

end B0085
