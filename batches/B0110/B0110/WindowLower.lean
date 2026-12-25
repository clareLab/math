module

public import B0110.Frobenius
public import B0110.Lines
public import B0110.CrossEntropy
public import B0110.Typical
import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0110

open Matrix Complex B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Bregman

theorem rpow_le_bregman {μ ν r : ℝ} (hμ : 0 ≤ μ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) :
    μ ^ r ≤ ν ^ r + r * ν ^ (r - 1) * (μ - ν) + (r - 1) * (μ - ν) ^ 2 / ν := by
  have hν : ν ≠ 0 := hν0.ne'
  set x := μ / ν with hx_def
  have hx : 0 ≤ x := div_nonneg hμ hν0.le
  have hx1 : ν * x = μ := by
    rw [hx_def]
    field_simp
  have hxr : x ^ r ≤ (2 - r) * x + (r - 1) * x ^ 2 := by
    rcases hx.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : r ≠ 0)]
      simp
    · have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 - r) (w₂ := r - 1) (p₁ := x)
        (p₂ := x ^ 2) (by linarith) (by linarith) hx (sq_nonneg x) (by ring)
      have e : x ^ (2 - r) * (x ^ 2) ^ (r - 1) = x ^ r := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, ← Real.rpow_add hpos]
        congr 1
        push_cast
        ring
      rw [e] at h
      exact h
  have hA : ν ^ (r - 1) = ν ^ (r - 2) * ν := by
    have h := Real.rpow_add hν0 (r - 2) 1
    rw [show r - 2 + 1 = r - 1 by ring, Real.rpow_one] at h
    exact h
  have hB : ν ^ r = ν ^ (r - 2) * ν ^ 2 := by
    have h := Real.rpow_add hν0 (r - 2) 2
    rw [show r - 2 + 2 = r by ring, Real.rpow_two] at h
    exact h
  have hAle : ν ^ (r - 2) ≤ ν⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_ge hν0 hν1 (show (-1 : ℝ) ≤ r - 2 by linarith)
    rw [Real.rpow_neg hν0.le, Real.rpow_one] at h
    exact h
  have hA0 : 0 ≤ ν ^ (r - 2) := Real.rpow_nonneg hν0.le _
  have hμr : μ ^ r = ν ^ r * x ^ r := by rw [← Real.mul_rpow hν0.le hx, hx1]
  have key : (r - 1) * (μ - ν) ^ 2 * ν ^ (r - 2) ≤ (r - 1) * (μ - ν) ^ 2 / ν := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hAle (mul_nonneg (by linarith) (sq_nonneg _))
  have iden : ν ^ (r - 2) * ((2 - r) * μ * ν + (r - 1) * μ ^ 2) =
      ν ^ (r - 2) * ν ^ 2 + r * (ν ^ (r - 2) * ν) * (μ - ν) +
        (r - 1) * (μ - ν) ^ 2 * ν ^ (r - 2) := by ring
  calc μ ^ r = ν ^ r * x ^ r := hμr
    _ ≤ ν ^ r * ((2 - r) * x + (r - 1) * x ^ 2) :=
        mul_le_mul_of_nonneg_left hxr (Real.rpow_nonneg hν0.le _)
    _ = ν ^ (r - 2) * ((2 - r) * μ * ν + (r - 1) * μ ^ 2) := by
        rw [hB, ← hx1]
        ring
    _ ≤ ν ^ r + r * ν ^ (r - 1) * (μ - ν) + (r - 1) * (μ - ν) ^ 2 / ν := by
        rw [hB, hA]
        linarith

theorem rpow_le_self_of_le_one {μ r : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hr : 1 ≤ r) :
    μ ^ r ≤ μ := by
  rcases hμ0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith : r ≠ 0)]
  · calc μ ^ r ≤ μ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hμ1 hr
      _ = μ := Real.rpow_one μ

end Bregman

section CoefQuad

variable {V T₁ T₂ : Type} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]

omit [Fintype V] [DecidableEq T₁] in
theorem sqNorm_coef_eq_re_quad (e : T₁ × T₂ ≃ V) (b : T₁ → T₁ → ℂ) (φ : V → ℂ) (j : T₁) :
    sqNorm (coef e b φ j) = (star (b j) ⬝ᵥ (reducedMat e φ *ᵥ b j)).re := by
  have hc : coef e b φ j = star (b j) ᵥ* reshapeMat e φ := rfl
  have h : star (coef e b φ j) ⬝ᵥ coef e b φ j = star (b j) ⬝ᵥ (reducedMat e φ *ᵥ b j) := by
    rw [hc, Matrix.star_vecMul, star_star, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← reducedMat]
  rw [← h, star_dotProduct_self_eq, Complex.ofReal_re]

end CoefQuad

section EntropyIncrease

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem sum_rpow_eig_flow_le (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K L : ℝ}
    (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (hL0 : 0 ≤ L)
    (hLabs : ∀ j, |Real.log (eig (idxEquiv Y) ψ j)| ≤ L) {r t : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (ht : K * |t| ≤ 1) :
    ∑ i, eig (idxEquiv Y) (complexModularFlow (idxEquiv X) ψ (t * I)) i ^ r ≤
      1 - (r - 1) * (entropy Y ψ + r * t * (modularCommutator X Y ψ).re -
        r * K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) - (r - 1) * (1 + r) * L ^ 2 / 2 -
        2 * Real.exp L * K ^ 2 * t ^ 2) := by
  have hcross := cross_entropy_ge X Y hψ hK hL0 hLabs t ht
  have hψs : sqNorm ψ = 1 := by
    have h := star_dotProduct_self_eq ψ
    rw [hψ] at h
    exact_mod_cast h.symm
  have hφs := sqNorm_complexModularFlow_I (idxEquiv X) hψ t
  have hφn : star (complexModularFlow (idxEquiv X) ψ (t * I)) ⬝ᵥ
      complexModularFlow (idxEquiv X) ψ (t * I) = 1 := by
    rw [star_dotProduct_self_eq, hφs, Complex.ofReal_one]
  have hdev0 := sqNorm_complexModularFlow_I_sub_self (idxEquiv X) hψ hK t
  have hfrob := sum_norm_sq_reducedMat_sub_le (idxEquiv Y) hφs hψs
  have hbo := isONB_eigv (idxEquiv Y) ψ
  have hgo := isONB_eigv (idxEquiv Y) (complexModularFlow (idxEquiv X) ψ (t * I))
  have htwo := sum_norm_sq_dotProduct_mulVec hbo.compl hgo.compl
    (reducedMat (idxEquiv Y) (complexModularFlow (idxEquiv X) ψ (t * I)) -
      reducedMat (idxEquiv Y) ψ)
  have heφ := isOrthonormalEigenbasis_eigenvectorBasis
    (reducedMat_isHermitian (idxEquiv Y) (complexModularFlow (idxEquiv X) ψ (t * I)))
  have heψ := isOrthonormalEigenbasis_eigenvectorBasis (reducedMat_isHermitian (idxEquiv Y) ψ)
  have hp1 : ∑ j, bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ)
      (complexModularFlow (idxEquiv X) ψ (t * I)) j = 1 := by
    show ∑ j, sqNorm (coef (idxEquiv Y) (eigv (idxEquiv Y) ψ)
      (complexModularFlow (idxEquiv X) ψ (t * I)) j) = 1
    rw [sum_sqNorm_coef hbo, hφs]
  have hent : ∑ j, eig (idxEquiv Y) ψ j * -Real.log (eig (idxEquiv Y) ψ j) = entropy Y ψ := by
    rw [entropy_eq, vnEntropy]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.negMulLog]; ring
  have hν1 := sum_eig (idxEquiv Y) hψ
  have hμ1 := sum_eig (idxEquiv Y) hφn
  set φ := complexModularFlow (idxEquiv X) ψ (t * I) with hφ_def
  set ν := eig (idxEquiv Y) ψ with hν_def
  set μ := eig (idxEquiv Y) φ with hμ_def
  set b := eigv (idxEquiv Y) ψ with hb_def
  set g := eigv (idxEquiv Y) φ with hg_def
  set p := bornProb (idxEquiv Y) b φ with hp_def
  set h := entropy Y ψ with hh_def
  set J := (modularCommutator X Y ψ).re with hJ_def
  set DX : ℝ := (Fintype.card (IdxIn d X) : ℝ) with hDX_def
  have hν0 : ∀ j, 0 ≤ ν j := eig_nonneg _ ψ
  have hνle : ∀ j, ν j ≤ 1 := eig_le_one _ hψ
  have hμ0 : ∀ i, 0 ≤ μ i := eig_nonneg _ φ
  have hμle : ∀ i, μ i ≤ 1 := eig_le_one _ hφn
  have hbunit : ∀ j, sqNorm (b j) = 1 := fun j => by
    have h1 := hbo.orth j j
    rw [ite_eq_left rfl, star_dotProduct_self_eq] at h1
    exact_mod_cast h1
  have hgunit : ∀ i, sqNorm (g i) = 1 := fun i => by
    have h1 := hgo.orth i i
    rw [ite_eq_left rfl, star_dotProduct_self_eq] at h1
    exact_mod_cast h1
  have hrow : ∀ j, ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 = 1 := fun j => by
    simp only [norm_star_dotProduct_comm (b j)]
    rw [sum_norm_sq_dotProduct hgo.compl (b j), hbunit j]
  have hcol : ∀ i, ∑ j, ‖star (b j) ⬝ᵥ g i‖ ^ 2 = 1 := fun i => by
    rw [sum_norm_sq_dotProduct hbo.compl (g i), hgunit i]
  have hp : ∀ j, p j = ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * μ i := fun j => by
    show sqNorm (coef (idxEquiv Y) b φ j) = _
    rw [sqNorm_coef_eq_re_quad, re_quad_eq_sum (reducedMat_isHermitian (idxEquiv Y) φ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_star_dotProduct_comm
      (⇑((reducedMat_isHermitian (idxEquiv Y) φ).eigenvectorBasis i)) (b j)]
    exact mul_comm _ _
  have hgeig : ∀ i, reducedMat (idxEquiv Y) φ *ᵥ g i = ((μ i : ℝ) : ℂ) • g i :=
    fun i => heφ.eigen i
  have hbeig : ∀ j, reducedMat (idxEquiv Y) ψ *ᵥ b j = ((ν j : ℝ) : ℂ) • b j :=
    fun j => heψ.eigen j
  have hkey : ∀ j i, ‖star (b j) ⬝ᵥ ((reducedMat (idxEquiv Y) φ - reducedMat (idxEquiv Y) ψ) *ᵥ
      g i)‖ ^ 2 = ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2 := by
    intro j i
    rw [sub_mulVec, dotProduct_sub, hgeig i,
      star_dotProduct_mulVec_of_isHermitian (reducedMat_isHermitian (idxEquiv Y) ψ),
      hbeig j, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hdev : ∑ j, ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2 ≤ 2 * K ^ 2 * t ^ 2 := by
    simp only [← hkey]
    rw [htwo]
    linarith
  have hS0 : ∀ j, 0 ≤ ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2 := fun j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpj0 : ∀ j, 0 ≤ p j := fun j => sqNorm_nonneg _
  have hB : ∀ j, ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * μ i ^ r ≤
      ν j - (r - 1) * (ν j * -Real.log (ν j)) + ((r - 1) ^ 2 * L ^ 2 / 2) * ν j +
        r * (p j - ν j) - r * (r - 1) * (-Real.log (ν j) * p j - -Real.log (ν j) * ν j) +
        (r * (r - 1) ^ 2 * L ^ 2 / 2) * p j +
        (r - 1) * Real.exp L * ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2 := by
    intro j
    have hS := hS0 j
    by_cases hνj : ν j = 0
    · have h1 : ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * μ i ^ r ≤ p j := by
        rw [hp j]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (rpow_le_self_of_le_one (hμ0 i) (hμle i) hr1.le)
            (sq_nonneg _)
      have h2 : p j ≤ r * p j := by
        have := mul_le_mul_of_nonneg_right hr1.le (hpj0 j)
        linarith
      have h3 : 0 ≤ (r * (r - 1) ^ 2 * L ^ 2 / 2) * p j :=
        mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
          (by norm_num)) (hpj0 j)
      have h4 : 0 ≤ (r - 1) * Real.exp L *
          ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hS
      rw [hνj, Real.log_zero] at *
      linarith
    · have hνpos : 0 < ν j := lt_of_le_of_ne (hν0 j) (Ne.symm hνj)
      have hlog0 : Real.log (ν j) ≤ 0 := Real.log_nonpos (hν0 j) (hνle j)
      have hℓ0 : 0 ≤ -Real.log (ν j) := by linarith
      have hℓL : -Real.log (ν j) ≤ L := (neg_le_abs _).trans (hLabs j)
      have hinv : 1 / ν j ≤ Real.exp L := by
        have h1 : Real.exp (-L) ≤ ν j := by
          rw [← Real.exp_log hνpos]
          exact Real.exp_le_exp.2 (by linarith)
        calc 1 / ν j ≤ 1 / Real.exp (-L) := one_div_le_one_div_of_le (Real.exp_pos _) h1
          _ = Real.exp L := by rw [Real.exp_neg, one_div, inv_inv]
      have hW : ∀ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * μ i ^ r ≤
          ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (ν j ^ r + r * ν j ^ (r - 1) * (μ i - ν j) +
            (r - 1) * (μ i - ν j) ^ 2 / ν j) := fun i =>
        mul_le_mul_of_nonneg_left (rpow_le_bregman (hμ0 i) hνpos (hνle j) hr1.le hr2)
          (sq_nonneg _)
      have hexpand : ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (ν j ^ r + r * ν j ^ (r - 1) * (μ i - ν j) +
            (r - 1) * (μ i - ν j) ^ 2 / ν j) =
          ν j ^ r * (∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2) +
            r * ν j ^ (r - 1) * (∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * μ i) -
            r * ν j ^ (r - 1) * ν j * (∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2) +
            (r - 1) / ν j * (∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hsumW := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hW i).trans_eq hexpand
      rw [hrow j, ← hp j] at hsumW
      set E := Real.exp (-((r - 1) * -Real.log (ν j))) with hE_def
      have hνr1 : ν j ^ (r - 1) = E := by
        rw [Real.rpow_def_of_pos hνpos, hE_def]
        congr 1
        ring
      have hνr : ν j ^ r = ν j * E := by
        have h1 := Real.rpow_add hνpos 1 (r - 1)
        rw [show 1 + (r - 1) = r by ring, Real.rpow_one] at h1
        rw [h1, hνr1]
      have hw0 : 0 ≤ (r - 1) * -Real.log (ν j) := mul_nonneg (by linarith) hℓ0
      have hE1 := exp_neg_le_quadratic hw0
      have hE2 := Real.one_sub_le_exp_neg ((r - 1) * -Real.log (ν j))
      rw [← hE_def] at hE1 hE2
      have hw2 : ((r - 1) * -Real.log (ν j)) ^ 2 ≤ (r - 1) ^ 2 * L ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓL 2) (sq_nonneg _)
      have ha := mul_le_mul_of_nonneg_left hE1 (hν0 j)
      have hb' := mul_le_mul_of_nonneg_left hE1 (mul_nonneg (by linarith : (0 : ℝ) ≤ r) (hpj0 j))
      have hc := mul_le_mul_of_nonneg_left hE2 (mul_nonneg (by linarith : (0 : ℝ) ≤ r) (hν0 j))
      have hd := mul_le_mul_of_nonneg_left hw2 (hν0 j)
      have he := mul_le_mul_of_nonneg_left hw2
        (mul_nonneg (by linarith : (0 : ℝ) ≤ r) (hpj0 j))
      have hf : (r - 1) / ν j * ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2 ≤
          (r - 1) * Real.exp L * ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv (by linarith)
      rw [hνr, hνr1] at hsumW
      linarith
  have hsum : ∑ i, μ i ^ r ≤ ∑ j, (ν j - (r - 1) * (ν j * -Real.log (ν j)) +
      ((r - 1) ^ 2 * L ^ 2 / 2) * ν j + r * (p j - ν j) -
      r * (r - 1) * (-Real.log (ν j) * p j - -Real.log (ν j) * ν j) +
      (r * (r - 1) ^ 2 * L ^ 2 / 2) * p j +
      (r - 1) * Real.exp L * ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * (μ i - ν j) ^ 2) := by
    calc ∑ i, μ i ^ r = ∑ i, (∑ j, ‖star (b j) ⬝ᵥ g i‖ ^ 2) * μ i ^ r :=
          Finset.sum_congr rfl fun i _ => by rw [hcol i, one_mul]
      _ = ∑ j, ∑ i, ‖star (b j) ⬝ᵥ g i‖ ^ 2 * μ i ^ r := by
          simp only [Finset.sum_mul]
          exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun j _ => hB j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hent2 : ∑ j, -Real.log (ν j) * ν j = h := by
    rw [← hent]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hr0 : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
  have hc1 := mul_le_mul_of_nonneg_left hcross hr0
  have hc2 := mul_le_mul_of_nonneg_left hdev
    (mul_nonneg (by linarith : (0 : ℝ) ≤ r - 1) (Real.exp_pos L).le)
  rw [hν1, hp1, hent, hent2] at hsum
  linarith

theorem sum_rpow_eig_flow_window (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {K L : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (hL0 : 0 ≤ L)
    (hLabs : ∀ j, |Real.log (eig (idxEquiv Y) ψ j)| ≤ L) {θ s tw t : ℝ} (hθ : 0 < θ)
    (hθK : θ ≤ 1 / (2 * K))
    (hθJ : θ ≤ |(modularCommutator X Y ψ).re| /
      (18 * K ^ 2 * (L * Fintype.card (IdxIn d X) + Real.exp L)))
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 8)
    (hsJ : s ≤ θ * |(modularCommutator X Y ψ).re| / (50 * (1 + L ^ 2)))
    (htw : |tw| = θ) (htwJ : tw * (modularCommutator X Y ψ).re = θ * |(modularCommutator X Y ψ).re|)
    (ht : |t - tw| ≤ θ / 2) :
    ∑ i, eig (idxEquiv Y) (complexModularFlow (idxEquiv X) ψ (t * I)) i ^ (1 / (1 - 2 * s)) ≤
      Real.exp (-((1 / (1 - 2 * s) - 1) *
        (entropy Y ψ + 3 * θ * |(modularCommutator X Y ψ).re| / 16))) := by
  set J := (modularCommutator X Y ψ).re with hJ_def
  set DX : ℝ := (Fintype.card (IdxIn d X) : ℝ) with hDX_def
  set r := 1 / (1 - 2 * s) with hr_def
  have h12 : 3 / 4 ≤ 1 - 2 * s := by linarith
  have h12p : 0 < 1 - 2 * s := by linarith
  have hr1 : 1 < r := by
    rw [hr_def, lt_div_iff₀ h12p]
    linarith
  have hr43 : r ≤ 4 / 3 := by
    rw [hr_def, div_le_iff₀ h12p]
    linarith
  have hrm1 : r - 1 ≤ 8 * s / 3 := by
    have : r - 1 = 2 * s / (1 - 2 * s) := by
      rw [hr_def]
      field_simp
      ring
    rw [this, div_le_iff₀ h12p]
    nlinarith [mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 1 - 8 * s)]
  have hJabs : 0 ≤ |J| := abs_nonneg J
  have htJ : θ * |J| / 2 ≤ t * J := by
    have h1 : |(t - tw) * J| ≤ θ / 2 * |J| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht hJabs
    have h2 : t * J = tw * J + (t - tw) * J := by ring
    have h3 := neg_abs_le ((t - tw) * J)
    linarith
  have htabs : |t| ≤ 3 * θ / 2 := by
    have h1 : |t| ≤ |t - tw| + |tw| := by
      calc |t| = |(t - tw) + tw| := by ring_nf
        _ ≤ |t - tw| + |tw| := abs_add_le _ _
    linarith
  have ht2 : t ^ 2 ≤ 9 * θ ^ 2 / 4 := by
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [h1]
    calc |t| ^ 2 ≤ (3 * θ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) htabs 2
      _ = 9 * θ ^ 2 / 4 := by ring
  have hKt : K * |t| ≤ 1 := by
    have h1 : K * θ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * K)] at hθK
      linarith
    have h2 := mul_le_mul_of_nonneg_left htabs hKpos.le
    linarith
  have hW2 := sum_rpow_eig_flow_le X Y hψ hK hL0 hLabs hr1 (by linarith) hKt
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hLD : 0 ≤ L * DX := mul_nonneg hL0 (Nat.cast_nonneg _)
  have hAp : 0 < L * DX + Real.exp L := by
    have := Real.exp_pos L
    linarith
  have hb1 : t * J ≤ r * t * J := by
    have h1 : 0 ≤ t * J := le_trans (div_nonneg (mul_nonneg hθ.le hJabs) (by norm_num)) htJ
    have h2 := mul_le_mul_of_nonneg_right hr1.le h1
    linarith
  have hb2 : r * K ^ 2 * t ^ 2 * (L * DX) ≤ 3 * K ^ 2 * θ ^ 2 * (L * DX) := by
    have h1 : r * t ^ 2 ≤ 4 / 3 * (9 * θ ^ 2 / 4) :=
      mul_le_mul hr43 ht2 (sq_nonneg t) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hK2 hLD)
    linarith
  have hb3 : 2 * Real.exp L * K ^ 2 * t ^ 2 ≤ 9 / 2 * Real.exp L * K ^ 2 * θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left ht2
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp L * K ^ 2)
    linarith
  have hb4 : K ^ 2 * θ * (L * DX + Real.exp L) ≤ |J| / 18 := by
    have hA : 0 < 18 * K ^ 2 * (L * DX + Real.exp L) :=
      mul_pos (mul_pos (by norm_num) (pow_pos hKpos 2)) hAp
    rw [le_div_iff₀ hA] at hθJ
    linarith
  have hb4' : 9 / 2 * K ^ 2 * θ ^ 2 * (L * DX + Real.exp L) ≤ θ * |J| / 4 := by
    have := mul_le_mul_of_nonneg_left hb4 (by linarith : (0 : ℝ) ≤ 9 / 2 * θ)
    linarith
  have hb5 : (r - 1) * (1 + r) * L ^ 2 / 2 ≤ θ * |J| / 16 := by
    have h1 : (r - 1) * (1 + r) ≤ 8 * s / 3 * (7 / 3) :=
      mul_le_mul hrm1 (by linarith) (by linarith) (by linarith)
    have h2 : s * (50 * (1 + L ^ 2)) ≤ θ * |J| := by
      rwa [le_div_iff₀ (by positivity)] at hsJ
    have h3 : s * L ^ 2 ≤ θ * |J| / 50 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
    have h5 : 0 ≤ θ * |J| := mul_nonneg hθ.le hJabs
    linarith
  have hbr : entropy Y ψ + 3 * θ * |J| / 16 ≤ entropy Y ψ + r * t * J -
      r * K ^ 2 * t ^ 2 * (L * DX) - (r - 1) * (1 + r) * L ^ 2 / 2 -
      2 * Real.exp L * K ^ 2 * t ^ 2 := by
    have h6 : 0 ≤ K ^ 2 * θ ^ 2 * (L * DX) := mul_nonneg (mul_nonneg hK2 (sq_nonneg θ)) hLD
    linarith
  have hr0 : 0 ≤ r - 1 := by linarith
  have hfin : ∑ i, eig (idxEquiv Y) (complexModularFlow (idxEquiv X) ψ (t * I)) i ^ r ≤
      1 - (r - 1) * (entropy Y ψ + 3 * θ * |J| / 16) := by
    have := mul_le_mul_of_nonneg_left hbr hr0
    linarith
  refine hfin.trans ?_
  have := Real.add_one_le_exp (-((r - 1) * (entropy Y ψ + 3 * θ * |J| / 16)))
  linarith

theorem norm_overlap_window_lower (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {K L : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (hL0 : 0 ≤ L)
    (hLabs : ∀ j, |Real.log (eig (idxEquiv Y) ψ j)| ≤ L) {θ s tw t δ : ℝ} (hθ : 0 < θ)
    (hθK : θ ≤ 1 / (2 * K))
    (hθJ : θ ≤ |(modularCommutator X Y ψ).re| /
      (18 * K ^ 2 * (L * Fintype.card (IdxIn d X) + Real.exp L)))
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 8)
    (hsJ : s ≤ θ * |(modularCommutator X Y ψ).re| / (50 * (1 + L ^ 2)))
    (htw : |tw| = θ) (htwJ : tw * (modularCommutator X Y ψ).re = θ * |(modularCommutator X Y ψ).re|)
    (ht : |t - tw| ≤ θ / 2) {n : ℕ} {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ}
    (hσ : σ.PosSemidef)
    (hY : ∑ i, eigenvalues (B0031.margOf (piProdEquiv (idxEquiv Y) n) σ) i ^ (1 / (1 + 2 * s)) ≤
      Real.exp ((1 - 1 / (1 + 2 * s)) * (n * (entropy Y ψ + δ))))
    (hδ : δ ≤ 3 * θ * |(modularCommutator X Y ψ).re| / 16 / 2) :
    ‖overlap (idxEquiv X) ψ σ (t * I)‖ ≤ Real.sqrt (overlap (idxEquiv X) ψ σ 0).re *
      Real.exp (-(n * (s * (3 * θ * |(modularCommutator X Y ψ).re| / 16) / 2))) := by
  have hW := sum_rpow_eig_flow_window X Y hψ hKpos hK hL0 hLabs hθ hθK hθJ hs0 hs1 hsJ htw htwJ
    ht
  set J := (modularCommutator X Y ψ).re with hJ_def
  set Δ₁ := 3 * θ * |J| / 16 with hΔ₁_def
  have hφs := sqNorm_complexModularFlow_I (idxEquiv X) hψ t
  have hφn : star (complexModularFlow (idxEquiv X) ψ (t * I)) ⬝ᵥ
      complexModularFlow (idxEquiv X) ψ (t * I) = 1 := by
    rw [star_dotProduct_self_eq, hφs, Complex.ofReal_one]
  set φ := complexModularFlow (idxEquiv X) ψ (t * I) with hφ_def
  obtain ⟨x₀⟩ := nonempty_of_unit hφn
  have hgo := isONB_eigv (idxEquiv Y) φ
  have h12 : 0 < 1 - 2 * s := by linarith
  have h12' : 0 < 1 + 2 * s := by linarith
  have hpq : Real.HolderConjugate (2 / (1 + 2 * s)) (2 / (1 - 2 * s)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; ring, div_pos two_pos h12', div_pos two_pos h12⟩
  have hq2 : 2 ≤ 2 / (1 - 2 * s) := by
    rw [le_div_iff₀ h12]
    linarith
  have hdec : ∀ u v, φ (idxEquiv Y (u, v)) = ∑ k, (Real.sqrt (eig (idxEquiv Y) φ k) : ℂ) *
      eigv (idxEquiv Y) φ k u *
        normalized ((idxEquiv Y).symm x₀).2 (coef (idxEquiv Y) (eigv (idxEquiv Y) φ) φ k) v := by
    intro u v
    rw [eq_sum_coef_normalized hgo (idxEquiv Y) φ ((idxEquiv Y).symm x₀).2 u v]
    simp only [← eig_eq_sqNorm]
  have hŵ : ∀ K' L' : Fin n → IdxIn d Y,
      (∏ k, (Real.sqrt (eig (idxEquiv Y) φ (K' k)) : ℂ)) ≠ 0 →
      (∏ k, (Real.sqrt (eig (idxEquiv Y) φ (L' k)) : ℂ)) ≠ 0 →
      star (fun v : Fin n → IdxOut d Y => ∏ k, normalized ((idxEquiv Y).symm x₀).2
          (coef (idxEquiv Y) (eigv (idxEquiv Y) φ) φ (K' k)) (v k)) ⬝ᵥ
        (fun v => ∏ k, normalized ((idxEquiv Y).symm x₀).2
          (coef (idxEquiv Y) (eigv (idxEquiv Y) φ) φ (L' k)) (v k)) =
        if K' = L' then 1 else 0 := by
    intro K' L' hK' hL'
    have hne : ∀ M : Fin n → IdxIn d Y, (∏ k, (Real.sqrt (eig (idxEquiv Y) φ (M k)) : ℂ)) ≠ 0 →
        ∀ k, eig (idxEquiv Y) φ (M k) ≠ 0 := by
      intro M hM k h0
      apply hM
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [h0, Real.sqrt_zero, Complex.ofReal_zero]
    rw [star_prod_dotProduct]
    by_cases hKL : K' = L'
    · subst hKL
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun k _ => normalized_unit _ _
    · rw [ite_eq_right hKL]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hKL
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [normalized_coef_orth (idxEquiv Y) φ _ (hne K' hK' k) (hne L' hL' k), ite_eq_right hk]
  have hkey := holder_cut_eigenbasis (ι := Fin n → IdxIn d Y) (piProdEquiv (idxEquiv Y) n) hσ
    (fun _ => ((idxEquiv Y).symm x₀).2)
    (fun K' u => ∏ k, eigv (idxEquiv Y) φ (K' k) (u k))
    (fun J' J'' => prod_orthonormal _ hgo.orth J' J'')
    (fun K' => ∏ k, (Real.sqrt (eig (idxEquiv Y) φ (K' k)) : ℂ))
    (fun K' v => ∏ k, normalized ((idxEquiv Y).symm x₀).2
      (coef (idxEquiv Y) (eigv (idxEquiv Y) φ) φ (K' k)) (v k)) hŵ
    (tpow φ n)
    (tpow_decomp (idxEquiv Y) φ (fun k => (Real.sqrt (eig (idxEquiv Y) φ k) : ℂ))
      (eigv (idxEquiv Y) φ)
      (fun k => normalized ((idxEquiv Y).symm x₀).2 (coef (idxEquiv Y) (eigv (idxEquiv Y) φ) φ k))
      hdec n) (tpow ψ n) hpq
    (div_pos two_pos h12') hq2
  have hnorm : ∀ k, ‖(Real.sqrt (eig (idxEquiv Y) φ k) : ℂ)‖ ^ (2 / (1 - 2 * s)) =
      eig (idxEquiv Y) φ k ^ (1 / (1 - 2 * s)) := fun k => by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (eig_nonneg _ _ _)]
    congr 1
    field_simp
  rw [show 2 / (1 + 2 * s) / 2 = 1 / (1 + 2 * s) by field_simp,
    show (1 : ℝ) / (2 / (1 + 2 * s)) = (1 + 2 * s) / 2 by rw [one_div_div],
    show (1 : ℝ) / (2 / (1 - 2 * s)) = (1 - 2 * s) / 2 by rw [one_div_div],
    sum_norm_prod_rpow (2 / (1 - 2 * s)) (fun k => (Real.sqrt (eig (idxEquiv Y) φ k) : ℂ)) n]
    at hkey
  simp only [hnorm] at hkey
  have hM := B0031.margOf_posSemidef (piProdEquiv (idxEquiv Y) n) hσ
  have hS0 : 0 ≤ ∑ i, eigenvalues (B0031.margOf (piProdEquiv (idxEquiv Y) n) σ) i ^
      (1 / (1 + 2 * s)) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (eigenvalues_nonneg_of_posSemidef hM i) _
  have hT0 : 0 ≤ ∑ k, eig (idxEquiv Y) φ k ^ (1 / (1 - 2 * s)) :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (eig_nonneg _ _ _) _
  have hF1 : (∑ i, eigenvalues (B0031.margOf (piProdEquiv (idxEquiv Y) n) σ) i ^
      (1 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2) ≤ Real.exp (n * s * (entropy Y ψ + δ)) := by
    refine (Real.rpow_le_rpow hS0 hY (by linarith)).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    field_simp
    ring
  have hF2 : ((∑ k, eig (idxEquiv Y) φ k ^ (1 / (1 - 2 * s))) ^ n) ^ ((1 - 2 * s) / 2) ≤
      Real.exp (-(n * s * (entropy Y ψ + Δ₁))) := by
    refine (Real.rpow_le_rpow (pow_nonneg hT0 n) (pow_le_pow_left₀ hT0 hW n)
      (by linarith)).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_mul]
    congr 1
    field_simp
    ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ‖overlap (idxEquiv X) ψ σ (t * I)‖
      ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          (∑ i, eigenvalues (B0031.margOf (piProdEquiv (idxEquiv Y) n) σ) i ^
            (1 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2) *
          ((∑ k, eig (idxEquiv Y) φ k ^ (1 / (1 - 2 * s))) ^ n) ^ ((1 - 2 * s) / 2) := hkey
    _ ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          Real.exp (n * s * (entropy Y ψ + δ)) * Real.exp (-(n * s * (entropy Y ψ + Δ₁))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF1 (Real.sqrt_nonneg _)) hF2
          (Real.rpow_nonneg (pow_nonneg hT0 n) _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ ≤ Real.sqrt (overlap (idxEquiv X) ψ σ 0).re * Real.exp (-(n * (s * Δ₁ / 2))) := by
        rw [overlap_zero, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
        have h1 : 0 ≤ n * s * (Δ₁ / 2 - δ) := mul_nonneg (mul_nonneg hn hs0.le) (by linarith)
        linarith

end EntropyIncrease

end

end B0110
