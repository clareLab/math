module

public import B0155.Chain.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S]

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_transitionMatrix_mulVec_apply (L : Matrix S S ℝ) (r : S → ℝ) (x : S)
    (s : ℝ) :
    HasDerivAt (fun u => (transitionMatrix L u *ᵥ r) x)
      (-(L *ᵥ (transitionMatrix L s *ᵥ r)) x) s := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-L) s
  let ℓ : Matrix S S ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M *ᵥ r) x
      map_add' := fun M N => by simp [Matrix.add_mulVec]
      map_smul' := fun a M => by simp [Matrix.smul_mulVec] }
  have h2 := HasFDerivAt.comp_hasDerivAt s (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt h1
  have e : ∀ u : ℝ, transitionMatrix L u = NormedSpace.exp (u • -L) := fun u => by
    rw [transitionMatrix, smul_neg, neg_smul]
  simp only [e]
  convert h2 using 1
  · rfl
  · show _ = ((-L * NormedSpace.exp (s • -L)) *ᵥ r) x
    rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Pi.neg_apply]

theorem sum_sq_transitionMatrix_mulVec_le (L : Matrix S S ℝ) (r : S → ℝ) {c : ℝ}
    (h : ∀ s : ℝ, c * ∑ x, (transitionMatrix L s *ᵥ r) x ^ 2 ≤
      ∑ x, (transitionMatrix L s *ᵥ r) x * (L *ᵥ (transitionMatrix L s *ᵥ r)) x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, (transitionMatrix L t *ᵥ r) x ^ 2 ≤ Real.exp (-(2 * c) * t) * ∑ x, r x ^ 2 := by
  set f : ℝ → S → ℝ := fun s => transitionMatrix L s *ᵥ r with hf
  set φ : ℝ → ℝ := fun s => ∑ x, f s x ^ 2 with hφdef
  have hφ : ∀ s, HasDerivAt φ (∑ x, 2 * f s x * (-(L *ᵥ f s) x)) s := by
    intro s
    have h1 := HasDerivAt.fun_sum (u := univ) fun x _ =>
      HasDerivAt.fun_pow (hasDerivAt_transitionMatrix_mulVec_apply L r x s) 2
    convert h1 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [f]
    push_cast
    ring
  set ψ : ℝ → ℝ := fun s => Real.exp (2 * c * s) * φ s with hψdef
  have hψ : ∀ s, HasDerivAt ψ (Real.exp (2 * c * s) * (2 * c) * φ s +
      Real.exp (2 * c * s) * ∑ x, 2 * f s x * (-(L *ᵥ f s) x)) s := by
    intro s
    have he : HasDerivAt (fun u => Real.exp (2 * c * u)) (Real.exp (2 * c * s) * (2 * c)) s := by
      have := HasDerivAt.exp (HasDerivAt.const_mul (2 * c) (hasDerivAt_id s))
      simpa using this
    exact HasDerivAt.mul he (hφ s)
  have hneg : ∀ s, deriv ψ s ≤ 0 := by
    intro s
    rw [HasDerivAt.deriv (hψ s)]
    have hs := h s
    have e : ∑ x, 2 * f s x * (-(L *ᵥ f s) x) = -(2 * ∑ x, f s x * (L *ᵥ f s) x) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    have hpos := Real.exp_pos (2 * c * s)
    have : 2 * c * φ s - 2 * ∑ x, f s x * (L *ᵥ f s) x ≤ 0 := by
      simp only [φ, f]
      linarith
    nlinarith
  have hanti := antitone_of_deriv_nonpos (fun s => HasDerivAt.differentiableAt (hψ s)) hneg
  have h0 : ψ 0 = ∑ x, r x ^ 2 := by
    simp [ψ, φ, f, transitionMatrix_zero]
  have hle : ψ t ≤ ψ 0 := hanti ht
  rw [h0] at hle
  have hφt : φ t = Real.exp (-(2 * c) * t) * ψ t := by
    simp only [ψ]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  calc ∑ x, (transitionMatrix L t *ᵥ r) x ^ 2 = φ t := rfl
    _ = Real.exp (-(2 * c) * t) * ψ t := hφt
    _ ≤ Real.exp (-(2 * c) * t) * ∑ x, r x ^ 2 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

omit [DecidableEq S] in
theorem sum_mulVec_mul_of_isSymm {P : Matrix S S ℝ} (hP : P.IsSymm) (r g : S → ℝ) :
    ∑ x, (P *ᵥ r) x * g x = ∑ x, r x * (P *ᵥ g) x := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hP.apply x y]
  ring

end

end B0155
