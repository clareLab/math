module

public import B0110.HolderBounds

@[expose] public section

namespace B0110

open Matrix Complex B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Parseval

variable {T ι : Type} [Fintype T] [DecidableEq T] [Fintype ι]

omit [DecidableEq T] [Fintype ι] in
theorem star_dotProduct_comm (a b : T → ℂ) : star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by
  rw [← star_dotProduct_star, star_star]

theorem sum_norm_sq_dotProduct {g : ι → T → ℂ}
    (hg : ∀ u u', ∑ i, g i u * star (g i u') = if u = u' then 1 else 0) (x : T → ℂ) :
    ∑ i, ‖star (g i) ⬝ᵥ x‖ ^ 2 = sqNorm x := by
  have h := congrArg (fun v => star x ⬝ᵥ v) (sum_dotProduct_smul hg x)
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at h
  rw [star_dotProduct_self_eq] at h
  have h2 : ∑ i, (star (g i) ⬝ᵥ x) * (star x ⬝ᵥ g i) = ((∑ i, ‖star (g i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_dotProduct_comm x (g i), Complex.ofReal_pow]
    exact Complex.mul_conj' _
  rw [h2] at h
  exact_mod_cast h

omit [DecidableEq T] [Fintype ι] in
theorem norm_sum_mul_star_sq_le (a b : T → ℂ) :
    ‖∑ v, a v * star (b v)‖ ^ 2 ≤ (∑ v, ‖a v‖ ^ 2) * ∑ v, ‖b v‖ ^ 2 := by
  have h1 : ‖∑ v, a v * star (b v)‖ ≤ ∑ v, ‖a v‖ * ‖b v‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => by rw [norm_mul, norm_star])
  calc ‖∑ v, a v * star (b v)‖ ^ 2 ≤ (∑ v, ‖a v‖ * ‖b v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ v, ‖a v‖ ^ 2) * ∑ v, ‖b v‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => ‖a v‖) (fun v => ‖b v‖)

theorem sum_norm_sq_dotProduct_mulVec {b : ι → T → ℂ} {g : ι → T → ℂ}
    (hb : ∀ u u', ∑ i, b i u * star (b i u') = if u = u' then 1 else 0)
    (hg : ∀ u u', ∑ i, g i u * star (g i u') = if u = u' then 1 else 0) (D : Matrix T T ℂ) :
    ∑ j, ∑ i, ‖star (b j) ⬝ᵥ (D *ᵥ g i)‖ ^ 2 = ∑ a, ∑ c, ‖D a c‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [sum_norm_sq_dotProduct hb]
  have hrow : ∀ i a, ‖(D *ᵥ g i) a‖ = ‖star (g i) ⬝ᵥ (fun c => star (D a c))‖ := by
    intro i a
    rw [show (fun c => star (D a c)) = star (fun c => D a c) from rfl, star_dotProduct_star,
      norm_star]
    rfl
  calc ∑ i, sqNorm (D *ᵥ g i) = ∑ i, ∑ a, ‖(D *ᵥ g i) a‖ ^ 2 := rfl
    _ = ∑ a, ∑ i, ‖star (g i) ⬝ᵥ (fun c => star (D a c))‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [hrow]
    _ = ∑ a, ∑ c, ‖D a c‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_norm_sq_dotProduct hg]
        simp only [sqNorm, norm_star]

end Parseval

section Frobenius

variable {V T₃ T₄ : Type} [Fintype V] [Fintype T₃] [DecidableEq T₃] [Fintype T₄]

omit [DecidableEq T₃] in
theorem sum_cut (eY : T₃ × T₄ ≃ V) (f : V → ℝ) : ∑ a, ∑ v, f (eY (a, v)) = ∑ x, f x :=
  (Fintype.sum_prod_type' fun a v => f (eY (a, v))).symm.trans (Equiv.sum_comp eY f)

omit [DecidableEq T₃] in
theorem sum_norm_sq_reducedMat_sub_le (eY : T₃ × T₄ ≃ V) {φ ψ : V → ℂ} (hφ : sqNorm φ = 1)
    (hψ : sqNorm ψ = 1) :
    ∑ a, ∑ c, ‖(reducedMat eY φ - reducedMat eY ψ) a c‖ ^ 2 ≤ 4 * sqNorm (φ - ψ) := by
  set N : T₃ → T₄ → ℂ := fun a v => φ (eY (a, v)) with hN
  set M : T₃ → T₄ → ℂ := fun a v => ψ (eY (a, v)) with hM
  set Dl : T₃ → T₄ → ℂ := fun a v => φ (eY (a, v)) - ψ (eY (a, v)) with hDl
  have hNn : ∑ a, ∑ v, ‖N a v‖ ^ 2 = 1 := by
    rw [hN, sum_cut eY (fun x => ‖φ x‖ ^ 2)]
    exact hφ
  have hMn : ∑ a, ∑ v, ‖M a v‖ ^ 2 = 1 := by
    rw [hM, sum_cut eY (fun x => ‖ψ x‖ ^ 2)]
    exact hψ
  have hDn : ∑ a, ∑ v, ‖Dl a v‖ ^ 2 = sqNorm (φ - ψ) := by
    rw [hDl, sum_cut eY (fun x => ‖φ x - ψ x‖ ^ 2)]
    rfl
  have hentry : ∀ a c, (reducedMat eY φ - reducedMat eY ψ) a c =
      ∑ v, N a v * star (Dl c v) + ∑ v, Dl a v * star (M c v) := by
    intro a c
    simp only [Matrix.sub_apply, reducedMat, reshapeMat, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hN, hM, hDl, star_sub, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hterm : ∀ a c, ‖(reducedMat eY φ - reducedMat eY ψ) a c‖ ^ 2 ≤
      2 * ((∑ v, ‖N a v‖ ^ 2) * ∑ v, ‖Dl c v‖ ^ 2) +
        2 * ((∑ v, ‖Dl a v‖ ^ 2) * ∑ v, ‖M c v‖ ^ 2) := by
    intro a c
    rw [hentry]
    have h1 := norm_sum_mul_star_sq_le (N a) (Dl c)
    have h2 := norm_sum_mul_star_sq_le (Dl a) (M c)
    have h3 := norm_add_le (∑ v, N a v * star (Dl c v)) (∑ v, Dl a v * star (M c v))
    have h4 : ‖∑ v, N a v * star (Dl c v) + ∑ v, Dl a v * star (M c v)‖ ^ 2 ≤
        (‖∑ v, N a v * star (Dl c v)‖ + ‖∑ v, Dl a v * star (M c v)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖∑ v, N a v * star (Dl c v)‖ - ‖∑ v, Dl a v * star (M c v)‖)]
  calc ∑ a, ∑ c, ‖(reducedMat eY φ - reducedMat eY ψ) a c‖ ^ 2
      ≤ ∑ a, ∑ c, (2 * ((∑ v, ‖N a v‖ ^ 2) * ∑ v, ‖Dl c v‖ ^ 2) +
          2 * ((∑ v, ‖Dl a v‖ ^ 2) * ∑ v, ‖M c v‖ ^ 2)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hterm a c
    _ = 2 * ((∑ a, ∑ v, ‖N a v‖ ^ 2) * ∑ c, ∑ v, ‖Dl c v‖ ^ 2) +
          2 * ((∑ a, ∑ v, ‖Dl a v‖ ^ 2) * ∑ c, ∑ v, ‖M c v‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 4 * sqNorm (φ - ψ) := by
        rw [hNn, hMn, hDn]
        ring

end Frobenius

end

end B0110
