module

public import B0077.Spectral.Hellinger

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

section Vectors

variable {α β : Type*} [Fintype α] [Fintype β]

theorem euclideanNorm_sq (v : α → ℂ) : euclideanNorm v ^ 2 = ∑ k, ‖v k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem euclideanNorm_nonneg (v : α → ℂ) : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _

theorem star_dotProduct_self_eq (v : α → ℂ) : star v ⬝ᵥ v = ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => star_mul_self_eq (v k)

theorem euclideanNorm_sq_eq_re (v : α → ℂ) : euclideanNorm v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [euclideanNorm_sq, star_dotProduct_self_eq, Complex.ofReal_re]

theorem norm_dotProduct_le (u w : α → ℂ) :
    ‖star u ⬝ᵥ w‖ ≤ euclideanNorm u * euclideanNorm w := by
  have h1 : ‖star u ⬝ᵥ w‖ ≤ ∑ k, ‖u k‖ * ‖w k‖ := by
    rw [dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
  have h2 : (∑ k, ‖u k‖ * ‖w k‖) ^ 2 ≤ (∑ k, ‖u k‖ ^ 2) * ∑ k, ‖w k‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))

theorem dotProduct_conjTranspose_mulVec (G : Matrix α β ℂ) (v : α → ℂ) (u : β → ℂ) :
    star (Gᴴ *ᵥ v) ⬝ᵥ u = star v ⬝ᵥ (G *ᵥ u) := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem norm_conjTranspose_mulVec_le (G : Matrix α β ℂ)
    (hG : ∀ w, euclideanNorm (G *ᵥ w) ≤ euclideanNorm w) (v : α → ℂ) :
    euclideanNorm (Gᴴ *ᵥ v) ≤ euclideanNorm v := by
  set u := Gᴴ *ᵥ v
  have h1 : euclideanNorm u ^ 2 ≤ euclideanNorm v * euclideanNorm u := by
    rw [euclideanNorm_sq_eq_re]
    calc (star u ⬝ᵥ u).re ≤ ‖star u ⬝ᵥ u‖ := Complex.re_le_norm _
      _ = ‖star v ⬝ᵥ (G *ᵥ u)‖ := by rw [dotProduct_conjTranspose_mulVec]
      _ ≤ euclideanNorm v * euclideanNorm (G *ᵥ u) := norm_dotProduct_le _ _
      _ ≤ euclideanNorm v * euclideanNorm u :=
          mul_le_mul_of_nonneg_left (hG u) (euclideanNorm_nonneg v)
  rcases (euclideanNorm_nonneg u).eq_or_lt with h | h
  · rw [← h]
    exact euclideanNorm_nonneg v
  · nlinarith

end Vectors

section Calculus

variable {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}

theorem re_dotProduct_cfc_mulVec_le (hσ : σ.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ k, f (hσ.eigenvalues k) ≤ 1) (w : n → ℂ) :
    (star w ⬝ᵥ (hσ.cfc f *ᵥ w)).re ≤ euclideanNorm w ^ 2 := by
  have hUU := eigenvectorUnitary_mul_conjTranspose hσ
  have hy : star ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ w) ⬝ᵥ
      ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ w) = star w ⬝ᵥ w := by
    rw [dotProduct_conjTranspose_mulVec, mulVec_mulVec, hUU, one_mulVec]
  have h1 : star w ⬝ᵥ (hσ.cfc f *ᵥ w) = ∑ k, ((f (hσ.eigenvalues k) : ℂ) *
      (star (((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ w) k) *
        ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ w) k)) := by
    rw [cfc_eq_conj, ← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_conjTranspose_mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_diagonal, Pi.star_apply]
    ring
  rw [h1, euclideanNorm_sq_eq_re, ← hy, dotProduct, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Pi.star_apply, star_mul_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  exact mul_le_of_le_one_left (sq_nonneg _) (hf k)

end Calculus

noncomputable def pseudoInverseSqrt (x : ℝ) : ℝ := if 0 < x then (Real.sqrt x)⁻¹ else 0

theorem pseudoInverseSqrt_mul_mul (x : ℝ) :
    pseudoInverseSqrt x * x * pseudoInverseSqrt x = if 0 < x then 1 else 0 := by
  unfold pseudoInverseSqrt
  split_ifs with h
  · have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h.le
    have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    linarith
  · ring

theorem mul_pseudoInverseSqrt {x : ℝ} (hx : 0 ≤ x) : x * pseudoInverseSqrt x = Real.sqrt x := by
  unfold pseudoInverseSqrt
  split_ifs with h
  · have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    linarith
  · have : x = 0 := le_antisymm (not_lt.mp h) hx
    simp [this]

section Contraction

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem norm_mulVec_le_of_mul_cfc (M : Matrix α β ℂ) (h : (Mᴴ * M).PosSemidef) (w : β → ℂ) :
    euclideanNorm ((M * h.1.cfc pseudoInverseSqrt) *ᵥ w) ≤ euclideanNorm w := by
  have hPP : (h.1.cfc pseudoInverseSqrt)ᴴ * (Mᴴ * M) * h.1.cfc pseudoInverseSqrt =
      h.1.cfc (fun x => if 0 < x then 1 else 0) := by
    rw [IsHermitian.isHermitian_cfc]
    calc h.1.cfc pseudoInverseSqrt * (Mᴴ * M) * h.1.cfc pseudoInverseSqrt
        = h.1.cfc pseudoInverseSqrt * h.1.cfc (fun x => x) * h.1.cfc pseudoInverseSqrt := by
          rw [cfc_id_eq h.1]
      _ = h.1.cfc (fun x => pseudoInverseSqrt x * x * pseudoInverseSqrt x) := by
          rw [cfc_mul_cfc, cfc_mul_cfc]
      _ = _ := cfc_congr_eigenvalues h.1 fun k => pseudoInverseSqrt_mul_mul _
  have e1 : star ((M * h.1.cfc pseudoInverseSqrt) *ᵥ w) ⬝ᵥ
      ((M * h.1.cfc pseudoInverseSqrt) *ᵥ w) =
      star w ⬝ᵥ (((h.1.cfc pseudoInverseSqrt)ᴴ * (Mᴴ * M) * h.1.cfc pseudoInverseSqrt) *ᵥ w) := by
    have h2 := dotProduct_conjTranspose_mulVec (M * h.1.cfc pseudoInverseSqrt)ᴴ w
      ((M * h.1.cfc pseudoInverseSqrt) *ᵥ w)
    rw [conjTranspose_conjTranspose] at h2
    rw [h2, mulVec_mulVec, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h1 : euclideanNorm ((M * h.1.cfc pseudoInverseSqrt) *ᵥ w) ^ 2 ≤ euclideanNorm w ^ 2 := by
    rw [euclideanNorm_sq_eq_re, e1, hPP]
    exact re_dotProduct_cfc_mulVec_le h.1 (fun k => by split_ifs <;> norm_num) w
  nlinarith [euclideanNorm_nonneg ((M * h.1.cfc pseudoInverseSqrt) *ᵥ w), euclideanNorm_nonneg w]

theorem conjTranspose_mul_mul_cfc (M : Matrix α β ℂ) (h : (Mᴴ * M).PosSemidef) :
    Mᴴ * (M * h.1.cfc pseudoInverseSqrt) = h.1.cfc Real.sqrt := by
  calc Mᴴ * (M * h.1.cfc pseudoInverseSqrt)
      = h.1.cfc (fun x => x) * h.1.cfc pseudoInverseSqrt := by
        rw [cfc_id_eq h.1, Matrix.mul_assoc]
    _ = h.1.cfc (fun x => x * pseudoInverseSqrt x) := cfc_mul_cfc _ _ _
    _ = h.1.cfc Real.sqrt :=
        cfc_congr_eigenvalues _ fun k => mul_pseudoInverseSqrt (h.eigenvalues_nonneg k)

theorem exists_contraction_trace_eq (M₁ M₂ : Matrix α β ℂ) (h₁ : (M₁ᴴ * M₁).PosSemidef)
    (h₂ : (M₂ᴴ * M₂).PosSemidef) :
    ∃ K : Matrix α α ℂ, IsContraction K ∧
      (K * (M₁ * M₂ᴴ)).trace = (h₂.1.cfc Real.sqrt * h₁.1.cfc Real.sqrt).trace := by
  refine ⟨(M₂ * h₂.1.cfc pseudoInverseSqrt) * (M₁ * h₁.1.cfc pseudoInverseSqrt)ᴴ,
    fun v => ⟨?_, ?_⟩, ?_⟩
  · rw [← mulVec_mulVec]
    exact (norm_mulVec_le_of_mul_cfc M₂ h₂ _).trans
      (norm_conjTranspose_mulVec_le _ (norm_mulVec_le_of_mul_cfc M₁ h₁) v)
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec]
    exact (norm_mulVec_le_of_mul_cfc M₁ h₁ _).trans
      (norm_conjTranspose_mulVec_le _ (norm_mulVec_le_of_mul_cfc M₂ h₂) v)
  · have e2 : (M₁ * h₁.1.cfc pseudoInverseSqrt)ᴴ * M₁ = h₁.1.cfc Real.sqrt := by
      rw [conjTranspose_mul, IsHermitian.isHermitian_cfc, Matrix.mul_assoc]
      calc h₁.1.cfc pseudoInverseSqrt * (M₁ᴴ * M₁)
          = h₁.1.cfc pseudoInverseSqrt * h₁.1.cfc (fun x => x) := by rw [cfc_id_eq h₁.1]
        _ = h₁.1.cfc (fun x => pseudoInverseSqrt x * x) := cfc_mul_cfc _ _ _
        _ = _ := cfc_congr_eigenvalues _ fun k => by
            rw [mul_comm]
            exact mul_pseudoInverseSqrt (h₁.eigenvalues_nonneg k)
    rw [show M₂ * h₂.1.cfc pseudoInverseSqrt * (M₁ * h₁.1.cfc pseudoInverseSqrt)ᴴ *
        (M₁ * M₂ᴴ) = (M₂ * h₂.1.cfc pseudoInverseSqrt *
          ((M₁ * h₁.1.cfc pseudoInverseSqrt)ᴴ * M₁)) * M₂ᴴ by simp only [Matrix.mul_assoc],
      trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_mul_cfc M₂ h₂, e2]

end Contraction

section Transpose

variable {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}

theorem affinity_eq_re_trace (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    affinity hX hY = (hX.cfc Real.sqrt * hY.cfc Real.sqrt).trace.re := by
  rw [trace_cfc_mul_cfc, Complex.re_sum]
  simp only [Complex.re_sum, Complex.ofReal_re, affinity]

theorem affinity_transpose (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    affinity hX.transpose hY.transpose = affinity hX hY := by
  rw [affinity_eq_re_trace, affinity_eq_re_trace, cfc_transpose, cfc_transpose, ← transpose_mul,
    trace_transpose, trace_mul_comm]

end Transpose

end B0077
