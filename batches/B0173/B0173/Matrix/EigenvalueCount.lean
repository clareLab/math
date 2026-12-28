module

public import B0173.Matrix.SpectralFunction
public import B0173.Matrix.ExtremeEigenvalues
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

def eigenvalueCount {A : Matrix m m ℂ} (hA : A.IsHermitian) (r : ℝ) : ℕ :=
  (univ.filter fun k => hA.eigenvalues k ≤ r).card

def eigenCoefficients {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : m → ℂ) : m → ℂ :=
  (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ v

omit [DecidableEq m] in
theorem dotProduct_mulVec_conjTranspose_conj (P X : Matrix m m ℂ) (ψ : m → ℂ) :
    star ψ ⬝ᵥ ((P * X * Pᴴ) *ᵥ ψ) = star (Pᴴ *ᵥ ψ) ⬝ᵥ (X *ᵥ (Pᴴ *ᵥ ψ)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    conjTranspose_conjTranspose]

theorem star_dotProduct_diagonal (d : m → ℝ) (w : m → ℂ) :
    star w ⬝ᵥ (diagonal (fun k => (d k : ℂ)) *ᵥ w) = ((∑ k, d k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec_diagonal]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
  ring

theorem dotProduct_mulVec_eq_sum {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : m → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) =
      ((∑ k, hA.eigenvalues k * ‖eigenCoefficients hA v k‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [eq_diagonal_eigenvalues hA]
  rw [dotProduct_mulVec_conjTranspose_conj]
  exact star_dotProduct_diagonal _ _

theorem dotProduct_self_eq_sum {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : m → ℂ) :
    star v ⬝ᵥ v = ((∑ k, ‖eigenCoefficients hA v k‖ ^ 2 : ℝ) : ℂ) := by
  have h := dotProduct_mulVec_conjTranspose_conj (hA.eigenvectorUnitary : Matrix m m ℂ) 1 v
  rw [Matrix.mul_one, unitary_mul_conjTranspose, one_mulVec, one_mulVec] at h
  rw [h]
  have := star_dotProduct_diagonal (fun _ => (1 : ℝ)) (eigenCoefficients hA v)
  simp only [Complex.ofReal_one, one_mul] at this
  rw [← this, diagonal_one, one_mulVec]
  rfl

theorem eigenvalueCount_le_of_posSemidef_sub {A B : Matrix m m ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {c : ℝ} (hc : 0 < c) (hAB : (A - (c : ℂ) • B).PosSemidef) (r : ℝ) :
    eigenvalueCount hA r ≤ eigenvalueCount hB (r / c) := by
  classical
  by_contra hlt
  push Not at hlt
  set SA := {k // r < hA.eigenvalues k}
  set SB := {k // hB.eigenvalues k ≤ r / c}
  set R : Matrix (SA ⊕ SB) m ℂ := Matrix.of (Sum.elim
    (fun k : SA => (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ k.1)
    (fun k : SB => (hB.eigenvectorUnitary : Matrix m m ℂ)ᴴ k.1)) with hR
  have hcard : Fintype.card (SA ⊕ SB) < Fintype.card m := by
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset m))
      (fun k => hA.eigenvalues k ≤ r)
    have h2 : (univ.filter fun k => r < hA.eigenvalues k) =
        univ.filter fun k => ¬ hA.eigenvalues k ≤ r := filter_congr fun k _ => by
      rw [not_le]
    rw [h2]
    unfold eigenvalueCount at hlt
    rw [card_univ] at h1
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.toLin' R) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact hcard)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
  have hcA : ∀ k, r < hA.eigenvalues k → eigenCoefficients hA v k = 0 := by
    intro k hk
    have := congrFun hv (Sum.inl ⟨k, hk⟩)
    simpa [mulVec, hR, eigenCoefficients] using this
  have hcB : ∀ k, hB.eigenvalues k ≤ r / c → eigenCoefficients hB v k = 0 := by
    intro k hk
    have := congrFun hv (Sum.inr ⟨k, hk⟩)
    simpa [mulVec, hR, eigenCoefficients] using this
  have hAq : (∑ k, hA.eigenvalues k * ‖eigenCoefficients hA v k‖ ^ 2) ≤
      r * ∑ k, ‖eigenCoefficients hA v k‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : r < hA.eigenvalues k
    · rw [hcA k hk]
      simp
    · exact mul_le_mul_of_nonneg_right (not_lt.1 hk) (by positivity)
  have hnorm : (∑ k, ‖eigenCoefficients hA v k‖ ^ 2) = ∑ k, ‖eigenCoefficients hB v k‖ ^ 2 := by
    have h1 := dotProduct_self_eq_sum hA v
    rw [dotProduct_self_eq_sum hB v] at h1
    exact_mod_cast h1.symm
  have hpos : ∃ k, eigenCoefficients hB v k ≠ 0 := by
    by_contra h'
    push Not at h'
    apply hv0
    have h1 := dotProduct_self_eq_sum hB v
    simp only [h', norm_zero] at h1
    norm_num at h1
    exact h1
  have hBq : r / c * ∑ k, ‖eigenCoefficients hB v k‖ ^ 2 <
      ∑ k, hB.eigenvalues k * ‖eigenCoefficients hB v k‖ ^ 2 := by
    rw [mul_sum]
    obtain ⟨k₀, hk₀⟩ := hpos
    refine sum_lt_sum (fun k _ => ?_) ⟨k₀, mem_univ _, ?_⟩
    · by_cases hk : hB.eigenvalues k ≤ r / c
      · rw [hcB k hk]
        simp
      · exact mul_le_mul_of_nonneg_right (not_le.1 hk).le (by positivity)
    · have hk : r / c < hB.eigenvalues k₀ := by
        by_contra h'
        exact hk₀ (hcB k₀ (not_lt.1 h'))
      exact mul_lt_mul_of_pos_right hk (by positivity)
  have hq := hAB.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, dotProduct_mulVec_eq_sum hA,
    dotProduct_mulVec_eq_sum hB, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.zero_le_real] at hq
  rw [hnorm] at hAq
  have h3 := mul_lt_mul_of_pos_left hBq hc
  rw [← mul_assoc, mul_div_cancel₀ r hc.ne'] at h3
  linarith

theorem eigenvalueCount_mono {A : Matrix m m ℂ} (hA : A.IsHermitian) {r r' : ℝ} (h : r ≤ r') :
    eigenvalueCount hA r ≤ eigenvalueCount hA r' :=
  card_le_card fun _k hk => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2.trans h⟩

end

end B0173
