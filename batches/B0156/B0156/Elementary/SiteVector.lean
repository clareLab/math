module

public import B0156.Elementary.PairFamily
public import B0156.Elementary.ProductAbove

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

def siteVector (φ : Fin n → Fin 2 → ℂ) : Config n → ℂ := fun U => ∏ k, φ k (bit U k)

lemma siteVector_eq_productVector (φ : Fin n → Fin 2 → ℂ) {i j : Fin n} (hij : i ≠ j) :
    siteVector φ = productVector (i := i) (j := j) (kronVector (φ i) (φ j))
      (fun R => ∏ k ∈ (univ.erase i).erase j, φ k (bit R k)) := by
  funext U
  simp only [siteVector, productVector, kronVector]
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩), mul_assoc]
  congr 2
  refine prod_congr rfl fun k hk => ?_
  have hkj : k ≠ j := ne_of_mem_erase hk
  have hki : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
  rw [bit_sdiff_pair hki hkj]

lemma siteVector_ne_zero (φ : Fin n → Fin 2 → ℂ) (hφ : ∀ k, φ k ≠ 0) : siteVector φ ≠ 0 := by
  have hx : ∀ k, ∃ x, φ k x ≠ 0 := fun k => by
    by_contra h
    push Not at h
    exact hφ k (funext h)
  choose x hx using hx
  let U : Config n := univ.filter fun k => x k = 1
  have hU : ∀ k, bit U k = x k := by
    intro k
    unfold bit
    have : k ∈ U ↔ x k = 1 := by simp [U]
    simp only [this]
    exact fin_two_ite _
  intro h
  have h0 := congrFun h U
  simp only [siteVector, hU, Pi.zero_apply] at h0
  exact prod_ne_zero_iff.mpr (fun k _ => hx k) h0

lemma expectation_siteVector_eigen (M : TwoQubitMatrix) (φ : Fin n → Fin 2 → ℂ)
    (hφ : ∀ k, φ k ≠ 0) {i j : Fin n} (hij : i ≠ j) {μ : ℝ}
    (hM : M *ᵥ kronVector (φ i) (φ j) = (μ : ℂ) • kronVector (φ i) (φ j)) :
    expectation (localTerm M i j) (siteVector φ) = μ * expectation 1 (siteVector φ) := by
  have e := expectation_productVector M hij (kronVector (φ i) (φ j))
    (fun R => ∏ k ∈ (univ.erase i).erase j, φ k (bit R k))
  rw [← siteVector_eq_productVector φ hij, re_dotProduct_eigen hM] at e
  have hp := re_dotProduct_star_self_pos (kronVector_ne_zero (hφ i) (hφ j))
  exact mul_right_cancel₀ hp.ne' (by rw [e]; ring)

lemma nonneg_of_posSemidef_of_eigen {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) {a : ℝ} {v : ι → ℂ} (hv : v ≠ 0) (h : X *ᵥ v = (a : ℂ) • v) : 0 ≤ a := by
  have h0 := hX.dotProduct_mulVec_nonneg v
  rw [h, dotProduct_smul, smul_eq_mul] at h0
  have h1 := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.re_ofReal_mul] at h1
  have := re_dotProduct_star_self_pos hv
  by_contra hneg
  push Not at hneg
  nlinarith

lemma vecMulVec_mulVec_self (p : Fin 2 → ℂ) :
    vecMulVec p (star p) *ᵥ p = (((star p ⬝ᵥ p).re : ℝ) : ℂ) • p := by
  have him : (star p ⬝ᵥ p).im = 0 := by
    rw [dotProduct, Complex.im_sum]
    refine sum_eq_zero fun x _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have e : (((star p ⬝ᵥ p).re : ℝ) : ℂ) = star p ⬝ᵥ p :=
    Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im, him])
  rw [e]
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  ring

lemma sum_ite_finset {κ : Type*} (R : Finset κ) (P : κ → Prop) [DecidablePred P] (x y : ℝ) :
    ∑ k ∈ R, (if P k then x else y) =
      x * (R.filter P).card + y * (R.card - (R.filter P).card) := by
  have hc := card_filter_add_card_filter_not (s := R) P
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e : ((R.filter fun k => ¬ P k).card : ℝ) = R.card - (R.filter P).card := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast hc
  rw [e]
  ring

end B0156
