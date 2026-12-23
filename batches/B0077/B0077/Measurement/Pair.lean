module

public import B0077.States.Pair
public import B0077.Spectral.Ensemble
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

theorem star_ofReal (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

section Ensemble

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hellingerDistance_congr {X X' Y Y' : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (hX' : X'.IsHermitian) (hY' : Y'.IsHermitian) (h₁ : X = X')
    (h₂ : Y = Y') : hellingerDistance hX hY = hellingerDistance hX' hY' := by
  subst h₁ h₂
  rfl

theorem affinity_congr {X X' Y Y' : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (hX' : X'.IsHermitian) (hY' : Y'.IsHermitian) (h₁ : X = X')
    (h₂ : Y = Y') : affinity hX hY = affinity hX' hY' := by
  subst h₁ h₂
  rfl

theorem sum_eigenvalues_eq_one {X : Matrix n n ℂ} (hX : X.IsHermitian) (h : X.trace = 1) :
    ∑ k, hX.eigenvalues k = 1 := by
  rw [← re_trace_eq_sum_eigenvalues hX, h, Complex.one_re]

theorem sum_mul_hellingerDistance_sq_le_mul_vonNeumannEntropy {Z : Type*} [Fintype Z]
    (ρ : Z → Matrix n n ℂ) (hρ : ∀ z, (ρ z).PosSemidef) (htr : ∀ z, (ρ z).trace = 1)
    (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1) {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) (hbar : ∑ z, (p z : ℂ) • ρ z = σ) :
    ∑ z, p z * hellingerDistance (hρ z).1 hσ ^ 2 ≤
      Real.log 2 * (vonNeumannEntropy σ - ∑ z, p z * vonNeumannEntropy (ρ z)) := by
  subst hbar
  have hb : (∑ z, (p z : ℂ) • ρ z).PosSemidef :=
    posSemidef_sum _ fun z _ => (hρ z).smul (Complex.zero_le_real.mpr (hp z))
  have h := sum_mul_hellingerDistance_sq_le ρ hρ
    (fun z => sum_eigenvalues_eq_one (hρ z).1 (htr z)) p hp hsum hb
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have e : ∀ {X : Matrix n n ℂ} (hX : X.IsHermitian),
      Real.log 2 * vonNeumannEntropy X = ∑ k, Real.negMulLog (hX.eigenvalues k) := by
    intro X hX
    rw [vonNeumannEntropy_eq hX, ← Finset.sum_div, mul_div_cancel₀ _ hl]
  rw [mul_sub, e hσ, Finset.mul_sum]
  convert h using 2
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_left_comm, e (hρ z).1]

end Ensemble

section Vectors

variable {κ : Type*} [Fintype κ]

theorem star_dotProduct_self_eq_re (y : κ → ℂ) :
    star y ⬝ᵥ y = (((star y ⬝ᵥ y).re : ℝ) : ℂ) := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]

theorem re_star_dotProduct_self_nonneg (y : κ → ℂ) : 0 ≤ (star y ⬝ᵥ y).re := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]
  positivity

theorem star_dotProduct_add_smul {v₁ v₂ : κ → ℂ} (h₁ : star v₁ ⬝ᵥ v₁ = 1)
    (h₂ : star v₂ ⬝ᵥ v₂ = 1) (h₁₂ : star v₂ ⬝ᵥ v₁ = 0) (α β : ℂ) :
    star (α • v₁ + β • v₂) ⬝ᵥ (α • v₁ + β • v₂) = star α * α + star β * β := by
  have h₂₁ : star v₁ ⬝ᵥ v₂ = 0 := by rw [star_dotProduct, h₁₂, star_zero]
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, h₁, h₂, h₁₂, h₂₁, smul_eq_mul]
  ring

end Vectors

section Normalized

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

noncomputable def normalizedReducedState (y : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    Matrix (∀ i : {i // i ∈ A}, Fin (D i)) (∀ i : {i // i ∈ A}, Fin (D i)) ℂ :=
  (((star y ⬝ᵥ y).re⁻¹ : ℝ) : ℂ) • reducedState y A

theorem posSemidef_normalizedReducedState (y : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    (normalizedReducedState y A).PosSemidef :=
  (posSemidef_reducedState y A).smul
    (Complex.zero_le_real.mpr (inv_nonneg.mpr (re_star_dotProduct_self_nonneg y)))

theorem trace_normalizedReducedState {y : (∀ i, Fin (D i)) → ℂ} (hy : (star y ⬝ᵥ y).re ≠ 0)
    (A : Finset ι) : (normalizedReducedState y A).trace = 1 := by
  rw [normalizedReducedState, trace_smul, trace_reducedState, smul_eq_mul,
    star_dotProduct_self_eq_re y, ← Complex.ofReal_mul, Complex.ofReal_re,
    inv_mul_cancel₀ hy, Complex.ofReal_one]

theorem smul_normalizedReducedState {y : (∀ i, Fin (D i)) → ℂ} (hy : (star y ⬝ᵥ y).re ≠ 0)
    (A : Finset ι) :
    (((star y ⬝ᵥ y).re : ℝ) : ℂ) • normalizedReducedState y A = reducedState y A := by
  rw [normalizedReducedState, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy,
    Complex.ofReal_one, one_smul]

theorem reducedState_smul (c : ℂ) (u : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    reducedState (c • u) A = (star c * c) • reducedState u A := by
  ext x y
  simp only [reducedState, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum,
    star_mul']
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem star_smul_dotProduct_smul (c : ℂ) (u : (∀ i, Fin (D i)) → ℂ) :
    star (c • u) ⬝ᵥ (c • u) = ((‖c‖ ^ 2 * (star u ⬝ᵥ u).re : ℝ) : ℂ) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    star_mul_self_eq, star_dotProduct_self_eq_re u, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem normalizedReducedState_smul {c : ℂ} (hc : c ≠ 0) (u : (∀ i, Fin (D i)) → ℂ)
    (A : Finset ι) : normalizedReducedState (c • u) A = normalizedReducedState u A := by
  rw [normalizedReducedState, normalizedReducedState, reducedState_smul, smul_smul,
    star_smul_dotProduct_smul, Complex.ofReal_re, star_mul_self_eq, ← Complex.ofReal_mul]
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc', one_mul]

theorem normalizedReducedState_of_unit {u : (∀ i, Fin (D i)) → ℂ} (hu : star u ⬝ᵥ u = 1)
    (A : Finset ι) : normalizedReducedState u A = reducedState u A := by
  rw [normalizedReducedState, hu, Complex.one_re, inv_one, Complex.ofReal_one, one_smul]

end Normalized

section PairBases

def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem phase_zero : phase 0 = 1 := rfl

theorem phase_one : phase 1 = Complex.I := rfl

theorem phase_two : phase 2 = -1 := rfl

theorem phase_three : phase 3 = -Complex.I := rfl

theorem star_I : star Complex.I = -Complex.I := Complex.conj_I

theorem star_phase_mul_phase (k : Fin 4) : star (phase k) * phase k = 1 := by
  fin_cases k <;> simp [phase, star_I]

noncomputable def pairBasis (s t : ℝ) : Option (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ
  | none => 1
  | some k => !![(t : ℂ), s; phase k * s, -(phase k * t)]

def pairWeight (s t : ℝ) : Option (Fin 4) → Fin 2 → ℝ
  | none => ![s ^ 2, t ^ 2]
  | some _ => ![2 * s ^ 2 * t ^ 2, s ^ 4 + t ^ 4]

variable {s t : ℝ}

theorem pairBasis_mul_conjTranspose (hst : s ^ 2 + t ^ 2 = 1) (β : Option (Fin 4)) :
    pairBasis s t β * (pairBasis s t β)ᴴ = 1 := by
  rcases β with _ | k
  · simp [pairBasis]
  · have hst' : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hst
    have hp : (starRingEnd ℂ) (phase k) * phase k = 1 := star_phase_mul_phase k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairBasis, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | ring1
        | linear_combination hst'
        | linear_combination (s : ℂ) ^ 2 * hp + (t : ℂ) ^ 2 * hp + hst'

theorem pairWeight_nonneg (β : Option (Fin 4)) (k : Fin 2) : 0 ≤ pairWeight s t β k := by
  rcases β with _ | _ <;> fin_cases k <;> simp [pairWeight] <;> positivity

theorem sum_pairWeight (hst : s ^ 2 + t ^ 2 = 1) (β : Option (Fin 4)) :
    ∑ k, pairWeight s t β k = 1 := by
  rcases β with _ | _ <;> simp [pairWeight, Fin.sum_univ_two]
  · exact hst
  · linear_combination (s ^ 2 + t ^ 2 + 1) * hst

theorem pairWeight_pos (hs : 0 < s) (ht : 0 < t) (β : Option (Fin 4)) (k : Fin 2) :
    0 < pairWeight s t β k := by
  rcases β with _ | _ <;> fin_cases k <;> simp [pairWeight] <;> positivity

theorem exists_sub_le_pairWeight (hst : s ^ 2 + t ^ 2 = 1) (β : Option (Fin 4)) :
    ∃ k, s ^ 2 - t ^ 2 ≤ pairWeight s t β k := by
  rcases β with _ | _
  · exact ⟨0, by simp only [pairWeight, Matrix.cons_val_zero]; nlinarith [sq_nonneg t]⟩
  · refine ⟨1, ?_⟩
    simp only [pairWeight, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (t ^ 2)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

noncomputable def pairOutcome (C : Matrix (Fin 2) (Fin 2) ℂ) (s t : ℝ)
    (v₁ v₂ : (∀ i, Fin (D i)) → ℂ) (k : Fin 2) : (∀ i, Fin (D i)) → ℂ :=
  (star (C 0 k) * s) • v₁ + (star (C 1 k) * t) • v₂

noncomputable def mixture (s t : ℝ) (v₁ v₂ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    Matrix (∀ i : {i // i ∈ A}, Fin (D i)) (∀ i : {i // i ∈ A}, Fin (D i)) ℂ :=
  ((s ^ 2 : ℝ) : ℂ) • reducedState v₁ A + ((t ^ 2 : ℝ) : ℂ) • reducedState v₂ A

theorem posSemidef_mixture (s t : ℝ) (v₁ v₂ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    (mixture s t v₁ v₂ A).PosSemidef :=
  ((posSemidef_reducedState v₁ A).smul (Complex.zero_le_real.mpr (sq_nonneg s))).add
    ((posSemidef_reducedState v₂ A).smul (Complex.zero_le_real.mpr (sq_nonneg t)))

theorem sum_reducedState_pairOutcome (C : Matrix (Fin 2) (Fin 2) ℂ) (hC : C * Cᴴ = 1)
    (s t : ℝ) (v₁ v₂ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    ∑ k, reducedState (pairOutcome C s t v₁ v₂ k) A = mixture s t v₁ v₂ A := by
  have e : ∀ i j, C i 0 * star (C j 0) + C i 1 * star (C j 1) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    intro i j
    rw [← hC, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  have e00 := e 0 0
  have e11 := e 1 1
  have e01 := e 0 1
  have e10 := e 1 0
  rw [Matrix.one_apply_eq] at e00 e11
  rw [Matrix.one_apply_ne (by decide)] at e01 e10
  simp only [pairOutcome, mixture, reducedState_add_smul, Fin.sum_univ_two]
  push_cast
  match_scalars <;> simp only [star_mul', star_star, star_ofReal] <;>
    first
      | linear_combination (s : ℂ) ^ 2 * e00
      | linear_combination (t : ℂ) ^ 2 * e11
      | linear_combination (s : ℂ) * t * e10
      | linear_combination (s : ℂ) * t * e01

variable {v₁ v₂ : (∀ i, Fin (D i)) → ℂ}

theorem star_pairOutcome_dotProduct (h₁ : star v₁ ⬝ᵥ v₁ = 1) (h₂ : star v₂ ⬝ᵥ v₂ = 1)
    (h₁₂ : star v₂ ⬝ᵥ v₁ = 0) (β : Option (Fin 4)) (k : Fin 2) :
    star (pairOutcome (pairBasis s t β) s t v₁ v₂ k) ⬝ᵥ
      pairOutcome (pairBasis s t β) s t v₁ v₂ k = (pairWeight s t β k : ℂ) := by
  rw [pairOutcome, star_dotProduct_add_smul h₁ h₂ h₁₂]
  rcases β with _ | k'
  · fin_cases k <;> simp [pairBasis, pairWeight, Matrix.one_apply, sq]
  · have hp : (starRingEnd ℂ) (phase k') * phase k' = 1 := star_phase_mul_phase k'
    fin_cases k <;> simp [pairBasis, pairWeight] <;>
      first
        | linear_combination ((t : ℂ) ^ 2 * (s : ℂ) ^ 2) * hp
        | linear_combination (t : ℂ) ^ 4 * hp

theorem re_star_pairOutcome_dotProduct (h₁ : star v₁ ⬝ᵥ v₁ = 1) (h₂ : star v₂ ⬝ᵥ v₂ = 1)
    (h₁₂ : star v₂ ⬝ᵥ v₁ = 0) (β : Option (Fin 4)) (k : Fin 2) :
    (star (pairOutcome (pairBasis s t β) s t v₁ v₂ k) ⬝ᵥ
      pairOutcome (pairBasis s t β) s t v₁ v₂ k).re = pairWeight s t β k := by
  rw [star_pairOutcome_dotProduct h₁ h₂ h₁₂, Complex.ofReal_re]

omit [Fintype ι] [DecidableEq ι] in
theorem pairOutcome_none_zero :
    pairOutcome (pairBasis s t none) s t v₁ v₂ 0 = (s : ℂ) • v₁ := by
  simp [pairOutcome, pairBasis]

omit [Fintype ι] [DecidableEq ι] in
theorem pairOutcome_none_one :
    pairOutcome (pairBasis s t none) s t v₁ v₂ 1 = (t : ℂ) • v₂ := by
  simp [pairOutcome, pairBasis]

theorem normalizedReducedState_pairOutcome_some (h₁ : star v₁ ⬝ᵥ v₁ = 1)
    (h₂ : star v₂ ⬝ᵥ v₂ = 1) (h₁₂ : star v₂ ⬝ᵥ v₁ = 0) (hs : 0 < s) (ht : 0 < t)
    (k : Fin 4) (A : Finset ι) :
    normalizedReducedState (pairOutcome (pairBasis s t (some k)) s t v₁ v₂ 0) A =
      (1 / 2 : ℂ) • reducedState v₁ A + (1 / 2 : ℂ) • reducedState v₂ A +
        (phase k / 2) • (matricization v₁ A * (matricization v₂ A)ᴴ) +
          (star (phase k) / 2) • (matricization v₂ A * (matricization v₁ A)ᴴ) := by
  rw [normalizedReducedState, re_star_pairOutcome_dotProduct h₁ h₂ h₁₂, pairOutcome,
    reducedState_add_smul]
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = (((pairWeight s t (some k) 0)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hwdef]
  have hw : w * (2 * (s : ℂ) ^ 2 * (t : ℂ) ^ 2) = 1 := by
    have h : (pairWeight s t (some k) 0)⁻¹ * (2 * s ^ 2 * t ^ 2) = 1 :=
      inv_mul_cancel₀ (pairWeight_pos hs ht (some k) 0).ne'
    rw [hwdef]
    exact_mod_cast h
  have hp : (starRingEnd ℂ) (phase k) * phase k = 1 := star_phase_mul_phase k
  simp only [smul_add, smul_smul]
  match_scalars <;> simp [pairBasis] <;>
    first
      | linear_combination (1 / 2 : ℂ) * hw
      | linear_combination w * (s : ℂ) ^ 2 * (t : ℂ) ^ 2 * hp + (1 / 2 : ℂ) * hw
      | linear_combination (phase k / 2) * hw
      | linear_combination ((starRingEnd ℂ) (phase k) / 2) * hw

end PairBases

section Contraction

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_trace_mul_le_sum_hellingerDistance {K X ψ : Matrix n n ℂ} (hK : IsContraction K)
    {τ : Fin 4 → Matrix n n ℂ} (hτ : ∀ k, (τ k).PosSemidef) (htr : ∀ k, (τ k).trace = 1)
    (hψ : ψ.IsHermitian) (hX : (2 : ℂ) • X = (τ 0 - τ 2) - Complex.I • (τ 1 - τ 3)) :
    ‖(K * X).trace‖ ≤ ∑ k, hellingerDistance (hτ k).1 hψ := by
  have he := fun k => sum_eigenvalues_eq_one (hτ k).1 (htr k)
  have e : (2 : ℂ) * (K * X).trace =
      (K * (τ 0 - τ 2)).trace - Complex.I * (K * (τ 1 - τ 3)).trace := by
    rw [← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul, hX, Matrix.mul_sub, Matrix.mul_smul,
      trace_sub, trace_smul, smul_eq_mul]
  have h02 := norm_trace_contraction_mul_sub_le hK (hτ 0) (hτ 2) (he 0) (he 2)
  have h13 := norm_trace_contraction_mul_sub_le hK (hτ 1) (hτ 3) (he 1) (he 3)
  have t02 := hellingerDistance_triangle (hτ 0).1 hψ (hτ 2).1
  have t13 := hellingerDistance_triangle (hτ 1).1 hψ (hτ 3).1
  rw [hellingerDistance_comm hψ (hτ 2).1] at t02
  rw [hellingerDistance_comm hψ (hτ 3).1] at t13
  have hn : ‖(2 : ℂ) * (K * X).trace‖ ≤
      ‖(K * (τ 0 - τ 2)).trace‖ + ‖(K * (τ 1 - τ 3)).trace‖ := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [norm_mul, Complex.norm_two] at hn
  rw [Fin.sum_univ_four]
  linarith

end Contraction

section Complement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

theorem affinity_reducedState_compl (v w : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    affinity (posSemidef_reducedState v Aᶜ).1 (posSemidef_reducedState w Aᶜ).1 =
      affinity (posSemidef_conjTranspose_mul_self (matricization v A)).1
        (posSemidef_conjTranspose_mul_self (matricization w A)).1 := by
  let e := subtypeConfigEquiv (D := D) (p := fun i => i ∈ Aᶜ) (q := fun i => i ∉ A)
    (fun _ => Finset.mem_compl)
  rw [affinity_congr _ _
    ((posSemidef_conjTranspose_mul_self (matricization v A)).1.transpose.submatrix e)
    ((posSemidef_conjTranspose_mul_self (matricization w A)).1.transpose.submatrix e)
    (reducedState_compl_eq v A) (reducedState_compl_eq w A), affinity_submatrix,
    affinity_transpose]
  all_goals exact (posSemidef_conjTranspose_mul_self _).1.transpose

end Complement

section Holevo

variable {s t : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {v₁ v₂ : (∀ i, Fin (D i)) → ℂ}

noncomputable def meanSquaredHellingerDistance (s t : ℝ) (β : Option (Fin 4))
    (v₁ v₂ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) : ℝ :=
  ∑ k, pairWeight s t β k * hellingerDistance
    (posSemidef_normalizedReducedState (pairOutcome (pairBasis s t β) s t v₁ v₂ k) A).1
    (posSemidef_mixture s t v₁ v₂ A).1 ^ 2

noncomputable def holevoQuantity (s t : ℝ) (β : Option (Fin 4))
    (v₁ v₂ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) : ℝ :=
  vonNeumannEntropy (mixture s t v₁ v₂ A) - ∑ k, pairWeight s t β k *
    vonNeumannEntropy (normalizedReducedState (pairOutcome (pairBasis s t β) s t v₁ v₂ k) A)

theorem meanSquaredHellingerDistance_nonneg (β : Option (Fin 4)) (A : Finset ι) :
    0 ≤ meanSquaredHellingerDistance s t β v₁ v₂ A :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pairWeight_nonneg β k) (sq_nonneg _)

theorem meanSquaredHellingerDistance_le (h₁ : star v₁ ⬝ᵥ v₁ = 1) (h₂ : star v₂ ⬝ᵥ v₂ = 1)
    (h₁₂ : star v₂ ⬝ᵥ v₁ = 0) (hs : 0 < s) (ht : 0 < t) (hst : s ^ 2 + t ^ 2 = 1)
    (β : Option (Fin 4)) (A : Finset ι) :
    meanSquaredHellingerDistance s t β v₁ v₂ A ≤
      Real.log 2 * holevoQuantity s t β v₁ v₂ A := by
  have hw := re_star_pairOutcome_dotProduct (s := s) (t := t) h₁ h₂ h₁₂ β
  have hne : ∀ k, (star (pairOutcome (pairBasis s t β) s t v₁ v₂ k) ⬝ᵥ
      pairOutcome (pairBasis s t β) s t v₁ v₂ k).re ≠ 0 := fun k => by
    rw [hw k]
    exact (pairWeight_pos hs ht β k).ne'
  unfold meanSquaredHellingerDistance holevoQuantity
  refine sum_mul_hellingerDistance_sq_le_mul_vonNeumannEntropy _
    (fun k => posSemidef_normalizedReducedState _ A)
    (fun k => trace_normalizedReducedState (hne k) A) _ (pairWeight_nonneg β)
    (sum_pairWeight hst β) _ ?_
  rw [← sum_reducedState_pairOutcome _ (pairBasis_mul_conjTranspose hst β)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hw k]
  exact smul_normalizedReducedState (hne k) A

theorem mul_sq_div_nine_le (h₁ : star v₁ ⬝ᵥ v₁ = 1) (h₂ : star v₂ ⬝ᵥ v₂ = 1)
    (h₁₂ : star v₂ ⬝ᵥ v₁ = 0) (hs : 0 < s) (ht : 0 < t) (hst : s ^ 2 + t ^ 2 = 1)
    (A : Finset ι) :
    s ^ 2 * t ^ 2 / 9 ≤ ∑ β, (meanSquaredHellingerDistance s t β v₁ v₂ A +
      meanSquaredHellingerDistance s t β v₁ v₂ Aᶜ) := by
  have hρ := fun (v : (∀ i, Fin (D i)) → ℂ) (C : Finset ι) => posSemidef_reducedState v C
  have hψ := fun (C : Finset ι) => posSemidef_mixture s t v₁ v₂ C
  have hN₁ : ∀ C : Finset ι, normalizedReducedState
      (pairOutcome (pairBasis s t none) s t v₁ v₂ 0) C = reducedState v₁ C := fun C => by
    rw [pairOutcome_none_zero, normalizedReducedState_smul (by exact_mod_cast hs.ne'),
      normalizedReducedState_of_unit h₁]
  have hN₂ : ∀ C : Finset ι, normalizedReducedState
      (pairOutcome (pairBasis s t none) s t v₁ v₂ 1) C = reducedState v₂ C := fun C => by
    rw [pairOutcome_none_one, normalizedReducedState_smul (by exact_mod_cast ht.ne'),
      normalizedReducedState_of_unit h₂]
  have key₁ : s ^ 2 * t ^ 2 * hellingerDistance (hρ v₁ Aᶜ).1 (hρ v₂ Aᶜ).1 ^ 2 ≤
      meanSquaredHellingerDistance s t none v₁ v₂ Aᶜ := by
    rw [meanSquaredHellingerDistance, Fin.sum_univ_two,
      hellingerDistance_congr _ _ (hρ v₁ Aᶜ).1 (hψ Aᶜ).1 (hN₁ Aᶜ) rfl,
      hellingerDistance_congr _ _ (hρ v₂ Aᶜ).1 (hψ Aᶜ).1 (hN₂ Aᶜ) rfl]
    have htri := hellingerDistance_triangle (hρ v₁ Aᶜ).1 (hψ Aᶜ).1 (hρ v₂ Aᶜ).1
    rw [hellingerDistance_comm (hψ Aᶜ).1 (hρ v₂ Aᶜ).1] at htri
    have hm := mul_sq_add_mul_sq_ge (s ^ 2) (t ^ 2)
      (hellingerDistance (hρ v₁ Aᶜ).1 (hψ Aᶜ).1) (hellingerDistance (hρ v₂ Aᶜ).1 (hψ Aᶜ).1) hst
    have h0 : 0 ≤ hellingerDistance (hρ v₁ Aᶜ).1 (hρ v₂ Aᶜ).1 := frobeniusNorm_nonneg _
    have hsq := pow_le_pow_left₀ h0 htri 2
    have hst0 : 0 ≤ s ^ 2 * t ^ 2 := by positivity
    calc s ^ 2 * t ^ 2 * hellingerDistance (hρ v₁ Aᶜ).1 (hρ v₂ Aᶜ).1 ^ 2
        ≤ s ^ 2 * t ^ 2 * (hellingerDistance (hρ v₁ Aᶜ).1 (hψ Aᶜ).1 +
          hellingerDistance (hρ v₂ Aᶜ).1 (hψ Aᶜ).1) ^ 2 := mul_le_mul_of_nonneg_left hsq hst0
      _ ≤ _ := hm
  have hsome : ∀ k, 2 * s ^ 2 * t ^ 2 * hellingerDistance (posSemidef_normalizedReducedState
      (pairOutcome (pairBasis s t (some k)) s t v₁ v₂ 0) A).1 (hψ A).1 ^ 2 ≤
        meanSquaredHellingerDistance s t (some k) v₁ v₂ A := fun k => by
    rw [meanSquaredHellingerDistance, Fin.sum_univ_two]
    exact le_add_of_le_of_nonneg le_rfl (mul_nonneg (pairWeight_nonneg _ _) (sq_nonneg _))
  have key₂ : hellingerDistance (hρ v₁ Aᶜ).1 (hρ v₂ Aᶜ).1 ^ 2 < 1 / 9 →
      s ^ 2 * t ^ 2 / 9 ≤ ∑ k, meanSquaredHellingerDistance s t (some k) v₁ v₂ A := by
    intro hx
    have hσ₁ := posSemidef_conjTranspose_mul_self (matricization v₁ A)
    have hσ₂ := posSemidef_conjTranspose_mul_self (matricization v₂ A)
    have he₁ := sum_eigenvalues_eq_one (hρ v₁ Aᶜ).1 (by rw [trace_reducedState, h₁])
    have he₂ := sum_eigenvalues_eq_one (hρ v₂ Aᶜ).1 (by rw [trace_reducedState, h₂])
    have hx' := two_sub_two_mul_affinity (hρ v₁ Aᶜ) (hρ v₂ Aᶜ) he₁ he₂
    rw [affinity_reducedState_compl] at hx'
    obtain ⟨K, hK, hKtr⟩ :=
      exists_contraction_trace_eq (matricization v₁ A) (matricization v₂ A) hσ₁ hσ₂
    have hF : affinity hσ₁.1 hσ₂.1 ≤
        ‖(K * (matricization v₁ A * (matricization v₂ A)ᴴ)).trace‖ := by
      rw [affinity_eq_re_trace, ← trace_mul_comm, ← hKtr]
      exact Complex.re_le_norm _
    have hne : ∀ k, (star (pairOutcome (pairBasis s t (some k)) s t v₁ v₂ 0) ⬝ᵥ
        pairOutcome (pairBasis s t (some k)) s t v₁ v₂ 0).re ≠ 0 := fun k => by
      rw [re_star_pairOutcome_dotProduct h₁ h₂ h₁₂]
      exact (pairWeight_pos hs ht _ 0).ne'
    have h2X : (2 : ℂ) • (matricization v₁ A * (matricization v₂ A)ᴴ) =
        (normalizedReducedState (pairOutcome (pairBasis s t (some 0)) s t v₁ v₂ 0) A -
          normalizedReducedState (pairOutcome (pairBasis s t (some 2)) s t v₁ v₂ 0) A) -
        Complex.I •
          (normalizedReducedState (pairOutcome (pairBasis s t (some 1)) s t v₁ v₂ 0) A -
            normalizedReducedState (pairOutcome (pairBasis s t (some 3)) s t v₁ v₂ 0) A) := by
      simp only [normalizedReducedState_pairOutcome_some h₁ h₂ h₁₂ hs ht, phase_zero,
        phase_one, phase_two, phase_three, star_one, star_neg, star_I]
      match_scalars <;>
        first
          | ring1
          | linear_combination Complex.I_mul_I
          | linear_combination (-1 : ℂ) * Complex.I_mul_I
    have hsum := norm_trace_mul_le_sum_hellingerDistance hK
      (τ := fun k => normalizedReducedState (pairOutcome (pairBasis s t (some k)) s t v₁ v₂ 0) A)
      (fun k => posSemidef_normalizedReducedState
        (pairOutcome (pairBasis s t (some k)) s t v₁ v₂ 0) A)
      (fun k => trace_normalizedReducedState (hne k) A) (hψ A).1 h2X
    rw [Fin.sum_univ_four] at hsum ⊢
    have h0 := hsome 0
    have h1 := hsome 1
    have h2 := hsome 2
    have h3 := hsome 3
    set H₀ := hellingerDistance (posSemidef_normalizedReducedState
      (pairOutcome (pairBasis s t (some 0)) s t v₁ v₂ 0) A).1 (hψ A).1
    set H₁ := hellingerDistance (posSemidef_normalizedReducedState
      (pairOutcome (pairBasis s t (some 1)) s t v₁ v₂ 0) A).1 (hψ A).1
    set H₂ := hellingerDistance (posSemidef_normalizedReducedState
      (pairOutcome (pairBasis s t (some 2)) s t v₁ v₂ 0) A).1 (hψ A).1
    set H₃ := hellingerDistance (posSemidef_normalizedReducedState
      (pairOutcome (pairBasis s t (some 3)) s t v₁ v₂ 0) A).1 (hψ A).1
    have hge : (17 / 18 : ℝ) ≤ H₀ + H₁ + H₂ + H₃ := by linarith only [hx, hx', hF, hsum]
    have hsq := pow_le_pow_left₀ (by norm_num) hge 2
    have hcs : (H₀ + H₁ + H₂ + H₃) ^ 2 ≤ 4 * (H₀ ^ 2 + H₁ ^ 2 + H₂ ^ 2 + H₃ ^ 2) := by
      nlinarith [sq_nonneg (H₀ - H₁), sq_nonneg (H₀ - H₂), sq_nonneg (H₀ - H₃),
        sq_nonneg (H₁ - H₂), sq_nonneg (H₁ - H₃), sq_nonneg (H₂ - H₃)]
    have hH : 1 / 18 ≤ H₀ ^ 2 + H₁ ^ 2 + H₂ ^ 2 + H₃ ^ 2 := by nlinarith
    have hst0 : 0 ≤ s ^ 2 * t ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hH hst0]
  rw [Fintype.sum_option, Fin.sum_univ_four]
  have n0 := meanSquaredHellingerDistance_nonneg (s := s) (t := t) (v₁ := v₁) (v₂ := v₂)
  rw [Fin.sum_univ_four] at key₂
  by_cases hx : hellingerDistance (hρ v₁ Aᶜ).1 (hρ v₂ Aᶜ).1 ^ 2 < 1 / 9
  · have := key₂ hx
    linarith [n0 none A, n0 none Aᶜ, n0 (some 0) Aᶜ, n0 (some 1) Aᶜ, n0 (some 2) Aᶜ,
      n0 (some 3) Aᶜ]
  · replace hx := not_lt.mp hx
    have hst0 : 0 ≤ s ^ 2 * t ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hx hst0
    linarith [n0 none A, n0 (some 0) A, n0 (some 1) A, n0 (some 2) A, n0 (some 3) A,
      n0 (some 0) Aᶜ, n0 (some 1) Aᶜ, n0 (some 2) Aᶜ, n0 (some 3) Aᶜ]

theorem exists_pairBasis_holevoQuantity (h₁ : star v₁ ⬝ᵥ v₁ = 1) (h₂ : star v₂ ⬝ᵥ v₂ = 1)
    (h₁₂ : star v₂ ⬝ᵥ v₁ = 0) (hs : 0 < s) (ht : 0 < t) (hst : s ^ 2 + t ^ 2 = 1) :
    ∃ β, 2 ^ Fintype.card ι * (s ^ 2 * t ^ 2) / 90 ≤
      Real.log 2 * ∑ A : Finset ι, holevoQuantity s t β v₁ v₂ A := by
  have hcompl : ∀ β, ∑ A : Finset ι, meanSquaredHellingerDistance s t β v₁ v₂ Aᶜ =
      ∑ A : Finset ι, meanSquaredHellingerDistance s t β v₁ v₂ A := fun β =>
    Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun _ => rfl
  have hsum : (2 : ℝ) ^ Fintype.card ι * (s ^ 2 * t ^ 2 / 9) ≤
      ∑ β, 2 * ∑ A : Finset ι, meanSquaredHellingerDistance s t β v₁ v₂ A := by
    calc (2 : ℝ) ^ Fintype.card ι * (s ^ 2 * t ^ 2 / 9)
        = ∑ _A : Finset ι, s ^ 2 * t ^ 2 / 9 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ A : Finset ι, ∑ β, (meanSquaredHellingerDistance s t β v₁ v₂ A +
          meanSquaredHellingerDistance s t β v₁ v₂ Aᶜ) :=
          Finset.sum_le_sum fun A _ => mul_sq_div_nine_le h₁ h₂ h₁₂ hs ht hst A
      _ = ∑ β, 2 * ∑ A : Finset ι, meanSquaredHellingerDistance s t β v₁ v₂ A := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_add_distrib, hcompl]
          ring
  by_contra! hcon
  have hlt : ∑ β, 2 * ∑ A : Finset ι, meanSquaredHellingerDistance s t β v₁ v₂ A <
      ∑ _β : Option (Fin 4), 2 * (2 ^ Fintype.card ι * (s ^ 2 * t ^ 2) / 90) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => ?_
    have h := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) =>
      meanSquaredHellingerDistance_le h₁ h₂ h₁₂ hs ht hst β A
    rw [← Finset.mul_sum] at h
    linarith [hcon β]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul] at hlt
  push_cast at hlt
  linarith

end Holevo

end B0077
