module

public import B0149.Qutrit.Merge
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace B0149

open Matrix B0059
open scoped ComplexOrder

noncomputable section

theorem trace_gram_mul_eq_sum {ι n : Type} [Fintype ι] [Fintype n] (W : Matrix ι n ℂ)
    (Q : Matrix n n ℂ) :
    (Wᴴ * W * Q).trace =
      ∑ k, star (fun j => star (W k j)) ⬝ᵥ (Q *ᵥ fun j => star (W k j)) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, dotProduct,
    mulVec, Pi.star_apply, star_star]

theorem quadratic_form_conj {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (l : n → ℝ) (y : n → ℂ) :
    star y ⬝ᵥ ((U * diagonal (fun m => (l m : ℂ)) * star U) *ᵥ y) =
      ((∑ m, l m * ‖(star U *ᵥ y) m‖ ^ 2 : ℝ) : ℂ) := by
  have hs : star y ᵥ* U = star (star U *ᵥ y) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hs, Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul, ← star_mul_self_eq]
  ring

theorem sum_norm_mulVec_unitary {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U * star U = 1) (y : n → ℂ) :
    ∑ m, ‖(star U *ᵥ y) m‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
  have hU' : (star U)ᴴ * star U = 1 := by
    rw [← star_eq_conjTranspose, star_star]
    exact hU
  have h1 := dotProduct_gram (star U) y
  have h2 := dotProduct_gram (1 : Matrix n n ℂ) y
  rw [hU', one_mulVec] at h1
  simp only [conjTranspose_one, Matrix.mul_one, one_mulVec] at h2
  exact Complex.ofReal_injective (h1.symm.trans h2)

theorem sum_quadratic_le {ι : Type} [Fintype ι] (U : Matrix (Fin 3) (Fin 3) ℂ) (l : Fin 3 → ℝ)
    (hl : ∀ m, 0 ≤ l m) (c : ℝ)
    (hz : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → ∑ m, l m * ‖(star U *ᵥ z) m‖ ^ 2 ≤ c)
    (y : ι → Fin 3 → ℂ) (hcol : ∀ j, ∑ k, ‖y k j‖ ^ 2 ≤ 1) :
    ∑ k, ∑ m, l m * ‖(star U *ᵥ y k) m‖ ^ 2 ≤ c := by
  classical
  have e : ∀ r : Fin 3 → ℂ, rowForm Finset.univ
      (fun m j => ((Real.sqrt (l m) : ℝ) : ℂ) * star (U j m)) r =
      ∑ m, l m * ‖(star U *ᵥ r) m‖ ^ 2 := by
    intro r
    refine Finset.sum_congr rfl fun m _ => ?_
    have h : ∑ j, r j * (((Real.sqrt (l m) : ℝ) : ℂ) * star (U j m)) =
        ((Real.sqrt (l m) : ℝ) : ℂ) * (star U *ᵥ r) m := by
      simp only [mulVec, dotProduct, Matrix.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hl m)]
  have h := sum_rowForm_le Finset.univ
    (fun m j => ((Real.sqrt (l m) : ℝ) : ℂ) * star (U j m)) c
    (fun z hz' => by rw [e]; exact hz z hz') Finset.univ y hcol
  simpa only [e] using h

theorem trace_bound_of_eq {ι : Type} [Fintype ι] (W : Matrix ι (Fin 3) ℂ)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (l : Fin 3 → ℝ) (hl : ∀ m, 0 ≤ l m) (c : ℝ)
    (hz : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → ∑ m, l m * ‖(star U *ᵥ z) m‖ ^ 2 ≤ c)
    (hcol : ∀ j, ∑ k, ‖W k j‖ ^ 2 ≤ 1) :
    (Wᴴ * W * (U * diagonal (fun m => (l m : ℂ)) * star U)).trace.re ≤ c := by
  rw [trace_gram_mul_eq_sum, Complex.re_sum]
  simp only [quadratic_form_conj, Complex.ofReal_re]
  exact sum_quadratic_le U l hl c hz (fun k j => star (W k j)) fun j => by
    simpa only [norm_star] using hcol j

theorem exists_spectral_eq {Q : Matrix (Fin 3) (Fin 3) ℂ} (hQ : Q.IsHermitian) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U * star U = 1 ∧
      Q = U * diagonal (fun m => (hQ.eigenvalues m : ℂ)) * star U := by
  refine ⟨_, Unitary.coe_mul_star_self hQ.eigenvectorUnitary, ?_⟩
  have h := hQ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem correlation_bound_posSemidef {ι : Type} [Fintype ι] (W : Matrix ι (Fin 3) ℂ)
    (Q : Matrix (Fin 3) (Fin 3) ℂ) (c : ℝ)
    (hz : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → (star z ⬝ᵥ (Q *ᵥ z)).re ≤ c)
    (hQ : Q.PosSemidef) (hcol : ∀ j, ∑ k, ‖W k j‖ ^ 2 ≤ 1) : (Wᴴ * W * Q).trace.re ≤ c := by
  obtain ⟨U, -, hQU⟩ := exists_spectral_eq hQ.isHermitian
  rw [hQU] at hz ⊢
  refine trace_bound_of_eq W U _ hQ.eigenvalues_nonneg c (fun z hz' => ?_) hcol
  have h := hz z hz'
  rwa [quadratic_form_conj, Complex.ofReal_re] at h

theorem correlation_bound_isHermitian {ι : Type} [Fintype ι] (W : Matrix ι (Fin 3) ℂ)
    (Q : Matrix (Fin 3) (Fin 3) ℂ) (c : ℝ)
    (hz : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → (star z ⬝ᵥ (Q *ᵥ z)).re ≤ c)
    (hQ : Q.IsHermitian) (hcol : ∀ j, ∑ k, ‖W k j‖ ^ 2 = 1) : (Wᴴ * W * Q).trace.re ≤ c := by
  obtain ⟨U, hU, hQU⟩ := exists_spectral_eq hQ
  set l := hQ.eigenvalues
  rw [hQU] at hz ⊢
  set μ := ∑ m, |l m|
  have hl : ∀ m, 0 ≤ l m + μ := by
    intro m
    have h1 : |l m| ≤ μ := Finset.single_le_sum (f := fun m => |l m|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    have h2 := neg_abs_le (l m)
    linarith
  have hshift : ∀ y : Fin 3 → ℂ, ∑ m, (l m + μ) * ‖(star U *ᵥ y) m‖ ^ 2 =
      ∑ m, l m * ‖(star U *ᵥ y) m‖ ^ 2 + μ * ∑ j, ‖y j‖ ^ 2 := by
    intro y
    rw [← sum_norm_mulVec_unitary U hU y, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hz3 : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) →
      ∑ m, (l m + μ) * ‖(star U *ᵥ z) m‖ ^ 2 ≤ c + 3 * μ := by
    intro z hz'
    have h1 := hz z hz'
    rw [quadratic_form_conj, Complex.ofReal_re] at h1
    have h3 : ∑ j, ‖z j‖ ^ 2 = 3 := by
      rw [Fin.sum_univ_three, hz' 0, hz' 1, hz' 2]
      norm_num
    rw [hshift, h3]
    linarith
  have h := trace_bound_of_eq W U (fun m => l m + μ) hl (c + 3 * μ) hz3 fun j => (hcol j).le
  rw [trace_gram_mul_eq_sum, Complex.re_sum] at h ⊢
  simp only [quadratic_form_conj, Complex.ofReal_re] at h ⊢
  simp only [hshift, Finset.sum_add_distrib, ← Finset.mul_sum, norm_star] at h
  have h4 : ∑ k, ∑ j, ‖W k j‖ ^ 2 = 3 := by
    rw [Finset.sum_comm, Fin.sum_univ_three, hcol 0, hcol 1, hcol 2]
    norm_num
  rw [h4] at h
  linarith

end

end B0149
