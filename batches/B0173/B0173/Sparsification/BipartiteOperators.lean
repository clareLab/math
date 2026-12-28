module

public import B0173.Qubit.SchmidtForm

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

def sideUnitary (L : Finset (Fin n)) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun x => if x ∈ L then U else V

theorem sideUnitary_mul {L : Finset (Fin n)} {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) (x : Fin n) :
    sideUnitary L U V x * (sideUnitary L U V x)ᴴ = 1 := by
  unfold sideUnitary
  split_ifs
  · exact hU
  · exact hV

theorem sideUnitary_mul' {L : Finset (Fin n)} {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (x : Fin n) :
    (sideUnitary L U V x)ᴴ * sideUnitary L U V x = 1 := by
  unfold sideUnitary
  split_ifs
  · exact hU
  · exact hV

theorem pairOperator_schmidt {U V : Matrix (Fin 2) (Fin 2) ℂ} {u : Fin 2 × Fin 2 → ℂ} {a b : ℝ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1)
    (h : (U ⊗ₖ V) *ᵥ u = -biasedVector a b) {L : Finset (Fin n)} {i j : Fin n} (hi : i ∈ L)
    (hj : j ∉ L) :
    pairOperator (vecMulVec u (star u)) i j =
      (productOperator (sideUnitary L U V))ᴴ * biasedPairOperator (sideField L a b) i j *
        productOperator (sideUnitary L U V) := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  rw [pairOperator_eq_conj (sideUnitary_mul hU1 hV1) (sideUnitary_mul' hU2 hV2) _ hij]
  have hUi : sideUnitary L U V i = U := ite_eq_left hi
  have hVj : sideUnitary L U V j = V := ite_eq_right hj
  have hai : sideField L a b i = a := ite_eq_left hi
  have hbj : sideField L a b j = b := ite_eq_right hj
  rw [hUi, hVj, kronecker_mul_vecMulVec_mul h, biasedPairOperator, hai, hbj]

theorem dotProduct_mulVec_conj {m : Type} [Fintype m] (P X : Matrix m m ℂ) (ψ : m → ℂ) :
    star ψ ⬝ᵥ ((Pᴴ * X * P) *ᵥ ψ) = star (P *ᵥ ψ) ⬝ᵥ (X *ᵥ (P *ᵥ ψ)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

theorem dotProduct_mulVec_hamiltonian_schmidt {U V : Matrix (Fin 2) (Fin 2) ℂ}
    {u : Fin 2 × Fin 2 → ℂ} {a b : ℝ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1) (h : (U ⊗ₖ V) *ᵥ u = -biasedVector a b)
    {L : Finset (Fin n)} {v : Matrix (Fin n) (Fin n) ℝ} (hv : ∀ i j, v i j ≠ 0 → i ∈ L ∧ j ∉ L)
    (ψ : (Fin n → Fin 2) → ℂ) :
    star ψ ⬝ᵥ (hamiltonian (vecMulVec u (star u)) v *ᵥ ψ) =
      ((bipartiteEnergy (sideField L a b) v (productOperator (sideUnitary L U V) *ᵥ ψ) : ℝ) :
        ℂ) := by
  rw [dotProduct_mulVec_hamiltonian, bipartiteEnergy, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h0 : v i j = 0
  · rw [h0, zero_mul, Complex.ofReal_zero, zero_mul, ite_self]
  · obtain ⟨hi, hj⟩ := hv i j h0
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    rw [ite_eq_left hij, pairOperator_schmidt hU1 hU2 hV1 hV2 h hi hj, dotProduct_mulVec_conj,
      dotProduct_mulVec_biasedPairOperator _ hij, Complex.ofReal_mul]

theorem biasedEnergy_mul_field (r : ℝ) (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    biasedEnergy (fun x => r * s x) ψ i j = r ^ 2 * biasedEnergy s ψ i j := by
  unfold biasedEnergy
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · have e : ((r * s i : ℝ) : ℂ) * ψ c - ((r * s j : ℝ) : ℂ) * ψ (c ∘ Equiv.swap i j) =
        (r : ℂ) * ((s i : ℂ) * ψ c - (s j : ℂ) * ψ (c ∘ Equiv.swap i j)) := by
      push_cast
      ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [mul_zero]

theorem sideField_eq_mul (L : Finset (Fin n)) {μ : ℝ} (hμ : μ ≠ 0) (a b : ℝ) :
    sideField L a b = fun x => μ * sideField L (a / μ) (b / μ) x := by
  funext x
  unfold sideField
  split_ifs <;> field_simp

theorem bipartiteEnergy_sideField (L : Finset (Fin n)) {μ : ℝ} (hμ : μ ≠ 0) (a b : ℝ)
    (v : Matrix (Fin n) (Fin n) ℝ) (φ : (Fin n → Fin 2) → ℂ) :
    bipartiteEnergy (sideField L a b) v φ =
      μ ^ 2 * bipartiteEnergy (sideField L (a / μ) (b / μ)) v φ := by
  unfold bipartiteEnergy
  rw [sideField_eq_mul L hμ a b, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [biasedEnergy_mul_field]
  ring

end

end B0173
