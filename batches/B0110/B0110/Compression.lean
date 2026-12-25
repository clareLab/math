module

public import B0110.Spectral
public import B0031.PSD
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section TraceNorm

variable {T : Type} [Fintype T] [DecidableEq T]

theorem trace_matrixSqrt_conjTranspose_mul_self (A : Matrix T T ℂ) :
    (matrixSqrt (Aᴴ * A)).trace = (matrixSqrt (A * Aᴴ)).trace := by
  have h1 : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have h2 : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  have h := sum_eigenvalues_eq_of_charpoly_eq h1 h2 (charpoly_mul_comm Aᴴ A) Real.sqrt
  unfold matrixSqrt
  simp only [trace_matrixFunction _ h1, trace_matrixFunction _ h2]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, h]

theorem fidelity_nonneg (τ ω : Matrix T T ℂ) : 0 ≤ fidelity τ ω :=
  (B0031.trace_real (posSemidef_matrixSqrt _)).2

theorem traceNorm_eq_fidelity (τ : Matrix T T ℂ) {ω : Matrix T T ℂ} (hω : ω.PosSemidef) :
    traceNorm (matrixSqrt τ * matrixSqrt ω) = fidelity τ ω := by
  have h : matrixSqrt τ * matrixSqrt ω * (matrixSqrt τ * matrixSqrt ω)ᴴ =
      matrixSqrt τ * ω * matrixSqrt τ := by
    rw [conjTranspose_mul, (isHermitian_matrixSqrt ω).eq, (isHermitian_matrixSqrt τ).eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (matrixSqrt ω), matrixSqrt_mul_self hω,
      ← Matrix.mul_assoc]
  unfold traceNorm fidelity
  rw [trace_matrixSqrt_conjTranspose_mul_self, h]

theorem matrixSqrt_mul_self_of_posSemidef {M : Matrix T T ℂ} (hM : M.PosSemidef) :
    matrixSqrt (M * M) = M := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hM.isHermitian
  have hMM : (M * M).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, hM.isHermitian.eq]
  have he2 : IsOrthonormalEigenbasis (M * M) (fun j => ⇑(hM.isHermitian.eigenvectorBasis j))
      (fun j => hM.isHermitian.eigenvalues j * hM.isHermitian.eigenvalues j) :=
    { orth := he.orth
      compl := he.compl
      eigen := fun j => by
        show (M * M) *ᵥ _ = ((hM.isHermitian.eigenvalues j *
          hM.isHermitian.eigenvalues j : ℝ) : ℂ) • _
        rw [← mulVec_mulVec, he.eigen j, mulVec_smul, he.eigen j, smul_smul,
          Complex.ofReal_mul] }
  unfold matrixSqrt
  rw [matrixFunction_eq_of_eigenbasis _ hMM he2]
  conv_rhs => rw [eq_sum_eigen he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.sqrt_mul_self (hM.eigenvalues_nonneg j)]

theorem fidelity_compression {R Q : Matrix T T ℂ} (hR : R.PosSemidef) (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) : fidelity R (Q * R * Q) = (Q * R).trace.re := by
  set S := matrixSqrt R with hS_def
  have hS : S * S = R := matrixSqrt_mul_self hR
  have hSh : Sᴴ = S := (isHermitian_matrixSqrt R).eq
  have hM : (S * Q * S).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (Q * S)
    rwa [conjTranspose_mul, hSh, hQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, hQQ,
      ← Matrix.mul_assoc] at h
  have hsq : S * (Q * R * Q) * S = (S * Q * S) * (S * Q * S) := by
    rw [← hS]
    simp only [Matrix.mul_assoc]
  unfold fidelity
  rw [← hS_def, hsq, matrixSqrt_mul_self_of_posSemidef hM, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, hS]

omit [DecidableEq T] in
theorem posSemidef_compression {R Q : Matrix T T ℂ} (hR : R.PosSemidef) (hQ : Q.IsHermitian) :
    (Q * R * Q).PosSemidef := by
  have h := hR.mul_mul_conjTranspose_same Q
  rwa [hQ.eq] at h

omit [DecidableEq T] in
theorem trace_compression (R : Matrix T T ℂ) {Q : Matrix T T ℂ} (hQQ : Q * Q = Q) :
    (Q * R * Q).trace = (Q * R).trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQQ]

theorem generalizedFidelity_eq_fidelity {τ ω : Matrix T T ℂ} (hτ1 : τ.trace = 1)
    (hω : ω.PosSemidef) : generalizedFidelity τ ω = fidelity τ ω := by
  unfold generalizedFidelity
  rw [traceNorm_eq_fidelity τ hω, hτ1, Complex.one_re, sub_self, zero_mul, Real.sqrt_zero,
    add_zero]

theorem purifiedDistance_le_of_fidelity {τ ω : Matrix T T ℂ} (hτ1 : τ.trace = 1)
    (hω : ω.PosSemidef) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpε : p ≤ ε ^ 2 / 2)
    (hε : 0 ≤ ε) (hF : 1 - p ≤ fidelity τ ω) : purifiedDistance τ ω ≤ ε := by
  unfold purifiedDistance
  rw [generalizedFidelity_eq_fidelity hτ1 hω]
  have h1 : (1 - p) ^ 2 ≤ fidelity τ ω ^ 2 := pow_le_pow_left₀ (by linarith) hF 2
  calc Real.sqrt (1 - fidelity τ ω ^ 2) ≤ Real.sqrt (ε ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = ε := Real.sqrt_sq hε

theorem fidelity_ge_of_purifiedDistance {τ ω : Matrix T T ℂ} (hτ1 : τ.trace = 1)
    (hω : ω.PosSemidef) {g : ℝ} (h : purifiedDistance τ ω ≤ g) :
    Real.sqrt (1 - g ^ 2) ≤ fidelity τ ω := by
  have hF0 := fidelity_nonneg τ ω
  unfold purifiedDistance at h
  rw [generalizedFidelity_eq_fidelity hτ1 hω] at h
  have h2 : 1 - fidelity τ ω ^ 2 ≤ g ^ 2 := by
    by_cases h1 : 1 - fidelity τ ω ^ 2 ≤ 0
    · exact h1.trans (sq_nonneg g)
    · calc 1 - fidelity τ ω ^ 2 = Real.sqrt (1 - fidelity τ ω ^ 2) ^ 2 :=
            (Real.sq_sqrt (le_of_not_ge h1)).symm
        _ ≤ g ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  calc Real.sqrt (1 - g ^ 2) ≤ Real.sqrt (fidelity τ ω ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = fidelity τ ω := Real.sqrt_sq hF0

end TraceNorm

section Lift

variable {V T₁ T₂ : Type} [Fintype V] [DecidableEq V] [Fintype T₁] [DecidableEq T₁]
  [Fintype T₂] [DecidableEq T₂]

def liftLeft (e : T₁ × T₂ ≃ V) (P : Matrix T₁ T₁ ℂ) : Matrix V V ℂ := fun x y =>
  if (e.symm x).2 = (e.symm y).2 then P (e.symm x).1 (e.symm y).1 else 0

omit [DecidableEq V] [DecidableEq T₁] in
theorem liftLeft_mul_apply (e : T₁ × T₂ ≃ V) (P : Matrix T₁ T₁ ℂ) (M : Matrix V V ℂ)
    (x y : V) :
    (liftLeft e P * M) x y = ∑ a, P (e.symm x).1 a * M (e (a, (e.symm x).2)) y := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (e.symm x).2]
  · simp [liftLeft]
  · intro c _ hc
    simp [liftLeft, Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq V] [DecidableEq T₁] in
theorem mul_liftLeft_apply (e : T₁ × T₂ ≃ V) (P : Matrix T₁ T₁ ℂ) (M : Matrix V V ℂ)
    (x y : V) :
    (M * liftLeft e P) x y = ∑ a, M x (e (a, (e.symm y).2)) * P a (e.symm y).1 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (e.symm y).2]
  · simp [liftLeft]
  · intro c _ hc
    simp [liftLeft, hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype V] [DecidableEq V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂] in
theorem isHermitian_liftLeft (e : T₁ × T₂ ≃ V) {P : Matrix T₁ T₁ ℂ} (hP : P.IsHermitian) :
    (liftLeft e P).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, liftLeft]
  by_cases h : (e.symm x).2 = (e.symm y).2
  · rw [ite_eq_left h.symm, ite_eq_left h, ← conjTranspose_apply, hP.eq]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

omit [DecidableEq V] [DecidableEq T₁] in
theorem liftLeft_mul_self (e : T₁ × T₂ ≃ V) {P : Matrix T₁ T₁ ℂ} (hP : P * P = P) :
    liftLeft e P * liftLeft e P = liftLeft e P := by
  ext x y
  rw [liftLeft_mul_apply]
  by_cases h : (e.symm x).2 = (e.symm y).2
  · have h2 : ∀ a, liftLeft e P (e (a, (e.symm x).2)) y = P a (e.symm y).1 := by
      intro a
      simp [liftLeft, h]
    simp only [h2]
    rw [← Matrix.mul_apply, hP]
    simp [liftLeft, h]
  · have h2 : ∀ a, liftLeft e P (e (a, (e.symm x).2)) y = 0 := by
      intro a
      simp [liftLeft, h]
    simp only [h2, mul_zero, Finset.sum_const_zero]
    simp [liftLeft, h]

omit [DecidableEq V] [DecidableEq T₁] in
theorem margOf_liftLeft (e : T₁ × T₂ ≃ V) (P : Matrix T₁ T₁ ℂ) (R : Matrix V V ℂ) :
    B0031.margOf e (liftLeft e P * R * liftLeft e P) = P * B0031.margOf e R * P := by
  ext a a'
  have hl : B0031.margOf e (liftLeft e P * R * liftLeft e P) a a' =
      ∑ c, ∑ a₂, ∑ a₁, P a a₁ * R (e (a₁, c)) (e (a₂, c)) * P a₂ a' := by
    simp only [B0031.margOf, mul_liftLeft_apply, liftLeft_mul_apply, Equiv.symm_apply_apply,
      Finset.sum_mul]
  have hr : (P * B0031.margOf e R * P) a a' =
      ∑ a₂, ∑ a₁, ∑ c, P a a₁ * R (e (a₁, c)) (e (a₂, c)) * P a₂ a' := by
    simp only [Matrix.mul_apply, B0031.margOf, Finset.sum_mul, Finset.mul_sum]
  rw [hl, hr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm

end Lift

section Marginal

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem marginal_tensorPower (S : Finset κ) (ρ : Matrix (Idx d) (Idx d) ℂ) (n : ℕ) :
    marginal S (tensorPower ρ n) = tensorPower (reducedMatrix S ρ) n := by
  ext u u'
  simp only [marginal, tensorPower, reducedMatrix]
  exact (Fintype.prod_sum fun k w => ρ (join S (u k) w) (join S (u' k) w)).symm

theorem trace_marginal (S : Finset κ) {n : ℕ} (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    (marginal S σ).trace = σ.trace := by
  rw [marginal_eq]
  exact B0031.trace_margOf _ σ

theorem marginal_liftLeft (S : Finset κ) {n : ℕ} (P : Matrix (Fin n → IdxIn d S)
    (Fin n → IdxIn d S) ℂ) (R : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    marginal S (liftLeft (piProdEquiv (idxEquiv S) n) P * R *
        liftLeft (piProdEquiv (idxEquiv S) n) P) = P * marginal S R * P := by
  rw [marginal_eq, marginal_eq]
  exact margOf_liftLeft _ P R

end Marginal

end

end B0110
