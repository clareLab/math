module

public import B0110.RenyiOrder
public import B0042.Bounds
import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Jensen

variable {ι T : Type} [Fintype ι] [Fintype T]

theorem rpow_weighted_sum_le {w y : T → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (hy : ∀ i, 0 ≤ y i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i, w i * y i) ^ r ≤ ∑ i, w i * y i ^ r := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hr w y hw hy
  have hW0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hA : (∑ i, w i) ^ (1 - r⁻¹) ≤ 1 :=
    Real.rpow_le_one hW0 hw1 (by have := inv_le_one_of_one_le₀ hr; linarith)
  have hB0 : 0 ≤ ∑ i, w i * y i ^ r :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hy i) r)
  have h2 : ∑ i, w i * y i ≤ (∑ i, w i * y i ^ r) ^ r⁻¹ :=
    h.trans (mul_le_of_le_one_left (Real.rpow_nonneg hB0 _) hA)
  have h0 : 0 ≤ ∑ i, w i * y i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hy i)
  calc (∑ i, w i * y i) ^ r ≤ ((∑ i, w i * y i ^ r) ^ r⁻¹) ^ r :=
        Real.rpow_le_rpow h0 h2 hr0.le
    _ = ∑ i, w i * y i ^ r := by
        rw [← Real.rpow_mul hB0, inv_mul_cancel₀ hr0.ne', Real.rpow_one]

theorem sum_rpow_le_of_substochastic {w : ι → T → ℝ} (hw : ∀ J i, 0 ≤ w J i)
    (hrow : ∀ J, ∑ i, w J i ≤ 1) (hcol : ∀ i, ∑ J, w J i ≤ 1) {y : T → ℝ}
    (hy : ∀ i, 0 ≤ y i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ J, (∑ i, w J i * y i) ^ r ≤ ∑ i, y i ^ r := by
  calc ∑ J, (∑ i, w J i * y i) ^ r ≤ ∑ J, ∑ i, w J i * y i ^ r :=
        Finset.sum_le_sum fun J _ => rpow_weighted_sum_le (hw J) (hrow J) hy hr
    _ = ∑ i, (∑ J, w J i) * y i ^ r := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ ∑ i, 1 * y i ^ r := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hcol i) (Real.rpow_nonneg (hy i) r)
    _ = ∑ i, y i ^ r := by simp only [one_mul]

end Jensen

section Majorization

variable {ι T₁ : Type} [Fintype ι] [DecidableEq ι] [Fintype T₁] [DecidableEq T₁]

omit [Fintype ι] [DecidableEq ι] [DecidableEq T₁] in
theorem norm_star_dotProduct_comm (a b : T₁ → ℂ) : ‖star a ⬝ᵥ b‖ = ‖star b ⬝ᵥ a‖ := by
  rw [← norm_star, ← star_dotProduct_star, star_star]

omit [Fintype ι] [DecidableEq ι] in
theorem re_quad_eq_sum {N : Matrix T₁ T₁ ℂ} (hN : N.IsHermitian) (x : T₁ → ℂ) :
    (star x ⬝ᵥ (N *ᵥ x)).re =
      ∑ i, hN.eigenvalues i * ‖star ⇑(hN.eigenvectorBasis i) ⬝ᵥ x‖ ^ 2 := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hN
  conv_lhs => rw [eq_sum_eigen he]
  rw [star_dotProduct_sum_smul_vecMulVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem sum_re_quad_rpow_le {N : Matrix T₁ T₁ ℂ} (hN : N.PosSemidef) (b : ι → T₁ → ℂ)
    (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0) {r : ℝ} (hr : 1 ≤ r) :
    ∑ J, (star (b J) ⬝ᵥ (N *ᵥ b J)).re ^ r ≤ ∑ i, hN.isHermitian.eigenvalues i ^ r := by
  have hf := isONB_eigenvectorBasis hN.isHermitian
  have hunit : ∀ J, ∑ a, ‖b J a‖ ^ 2 = 1 := fun J => by
    have h := congrArg Complex.re (hb J J)
    rw [ite_eq_left rfl, star_dotProduct_self_eq, Complex.ofReal_re, Complex.one_re] at h
    exact h
  have hfunit : ∀ i, ∑ a, ‖⇑(hN.isHermitian.eigenvectorBasis i) a‖ ^ 2 = 1 := fun i => by
    have h := congrArg Complex.re (hf.orth i i)
    rw [ite_eq_left rfl, star_dotProduct_self_eq, Complex.ofReal_re, Complex.one_re] at h
    exact h
  simp only [re_quad_eq_sum hN.isHermitian]
  have h := sum_rpow_le_of_substochastic
    (w := fun J i => ‖star ⇑(hN.isHermitian.eigenvectorBasis i) ⬝ᵥ b J‖ ^ 2)
    (fun J i => sq_nonneg _) (fun J => (bessel_sum _ hf.orth (b J)).trans (hunit J).le)
    (fun i => by
      simp only [norm_star_dotProduct_comm (⇑(hN.isHermitian.eigenvectorBasis i))]
      exact (bessel_sum b hb _).trans (hfunit i).le)
    hN.eigenvalues_nonneg hr
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Majorization

section Holder

variable {T₁ T₂ W ι : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
  [Fintype W] [Fintype ι] [DecidableEq ι]

omit [DecidableEq T₁] [DecidableEq T₂] [DecidableEq ι] in
theorem holder_cut (e : T₁ × T₂ ≃ W) {σ : Matrix W W ℂ} (hσ : σ.PosSemidef)
    (b : ι → T₁ → ℂ) (w : ι → T₂ → ℂ) (hw : ∀ J, star (w J) ⬝ᵥ w J = 1) (c : ι → ℂ)
    (φ : W → ℂ) (hφ : ∀ a v, φ (e (a, v)) = ∑ J, c J * b J a * w J v) (x : W → ℂ)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp0 : 0 < p) :
    ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re *
      (∑ J, (star (b J) ⬝ᵥ (B0031.margOf e σ *ᵥ b J)).re ^ (p / 2)) ^ (1 / p) *
      (∑ J, ‖c J‖ ^ q) ^ (1 / q) := by
  have hφ' : φ = ∑ J, c J • B0031.tensorOf e (b J) (w J) := by
    funext y
    obtain ⟨⟨a, v⟩, rfl⟩ := e.surjective y
    rw [hφ a v, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    show _ = c J * (b J (e.symm (e (a, v))).1 * w J (e.symm (e (a, v))).2)
    simp only [Equiv.symm_apply_apply]
    ring
  have hlin : star x ⬝ᵥ (σ *ᵥ φ) =
      ∑ J, c J * (star x ⬝ᵥ (σ *ᵥ B0031.tensorOf e (b J) (w J))) := by
    rw [hφ', Matrix.dotProduct_mulVec, _root_.dotProduct_sum]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [_root_.dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]
  set S := Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re with hS
  set q' : ι → ℝ := fun J =>
    (star (B0031.tensorOf e (b J) (w J)) ⬝ᵥ (σ *ᵥ B0031.tensorOf e (b J) (w J))).re with hq'
  set dJ : ι → ℝ := fun J => (star (b J) ⬝ᵥ (B0031.margOf e σ *ᵥ b J)).re with hdJ
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hq0 : ∀ J, 0 ≤ q' J := fun J => (B0031.quad_real hσ (B0031.tensorOf e (b J) (w J))).2
  have hqd : ∀ J, q' J ≤ dJ J := fun J => B0031.quad_tensor_le e hσ (b J) (w J) (hw J)
  have h2 : ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ ∑ J, ‖c J‖ * (S * Real.sqrt (q' J)) := by
    rw [hlin]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun J _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (B0031.psd_cauchy_schwarz hσ x _) (norm_nonneg _)
  have hH : ∑ J, Real.sqrt (q' J) * ‖c J‖ ≤
      (∑ J, Real.sqrt (q' J) ^ p) ^ (1 / p) * (∑ J, ‖c J‖ ^ q) ^ (1 / q) :=
    Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun J => Real.sqrt (q' J))
      (g := fun J => ‖c J‖) hpq (fun J _ => Real.sqrt_nonneg _) (fun J _ => norm_nonneg _)
  have hsq : ∀ J, Real.sqrt (q' J) ^ p ≤ dJ J ^ (p / 2) := fun J => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hq0 J), one_div_mul_eq_div]
    exact Real.rpow_le_rpow (hq0 J) (hqd J) (by linarith)
  have hroot : (∑ J, Real.sqrt (q' J) ^ p) ^ (1 / p) ≤ (∑ J, dJ J ^ (p / 2)) ^ (1 / p) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (Finset.sum_le_sum fun J _ => hsq J) (one_div_nonneg.2 hp0.le)
  have hK0 : 0 ≤ (∑ J, ‖c J‖ ^ q) ^ (1 / q) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (norm_nonneg _) _) _
  calc ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ ∑ J, ‖c J‖ * (S * Real.sqrt (q' J)) := h2
    _ = S * ∑ J, Real.sqrt (q' J) * ‖c J‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => by ring
    _ ≤ S * ((∑ J, Real.sqrt (q' J) ^ p) ^ (1 / p) * (∑ J, ‖c J‖ ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hH hS0
    _ ≤ S * ((∑ J, dJ J ^ (p / 2)) ^ (1 / p) * (∑ J, ‖c J‖ ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot hK0) hS0
    _ = _ := (mul_assoc _ _ _).symm

omit [DecidableEq T₂] in
theorem holder_cut_majorized (e : T₁ × T₂ ≃ W) {σ : Matrix W W ℂ} (hσ : σ.PosSemidef)
    (b : ι → T₁ → ℂ) (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0)
    (w : ι → T₂ → ℂ) (hw : ∀ J, star (w J) ⬝ᵥ w J = 1) (c : ι → ℂ)
    (φ : W → ℂ) (hφ : ∀ a v, φ (e (a, v)) = ∑ J, c J * b J a * w J v) (x : W → ℂ)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp2 : 2 ≤ p) :
    ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re *
      (∑ i, eigenvalues (B0031.margOf e σ) i ^ (p / 2)) ^ (1 / p) *
      (∑ J, ‖c J‖ ^ q) ^ (1 / q) := by
  have hM := B0031.margOf_posSemidef e hσ
  have hp0 : 0 < p := by linarith
  refine (holder_cut e hσ b w hw c φ hφ x hpq hp0).trans ?_
  have hmaj := sum_re_quad_rpow_le hM b hb (r := p / 2) (by linarith)
  rw [← eigenvalues_of_isHermitian hM.isHermitian] at hmaj
  have h0 : 0 ≤ ∑ J, (star (b J) ⬝ᵥ (B0031.margOf e σ *ᵥ b J)).re ^ (p / 2) :=
    Finset.sum_nonneg fun J _ => Real.rpow_nonneg (B0031.quad_real hM (b J)).2 _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (norm_nonneg _) _) _)
  exact Real.rpow_le_rpow h0 hmaj (one_div_nonneg.2 hp0.le)

omit [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂] [Fintype W] [DecidableEq ι] in
theorem coef_of_expansion (e : T₁ × T₂ ≃ W) (f : T₁ → T₁ → ℂ) (g : ι → T₁ → ℂ) (C : ι → ℂ)
    (ŵ : ι → T₂ → ℂ) (φ : W → ℂ) (hφ : ∀ a v, φ (e (a, v)) = ∑ K, C K * g K a * ŵ K v)
    (J : T₁) : coef e f φ J = ∑ K, (C K * (star (f J) ⬝ᵥ g K)) • ŵ K := by
  funext v
  simp only [coef, hφ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, dotProduct,
    Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun u _ => by ring

omit [DecidableEq T₂] [Fintype W] in
theorem sqNorm_sum_smul_of_orth (a : ι → ℂ) (ŵ : ι → T₂ → ℂ)
    (hŵ : ∀ K L, a K ≠ 0 → a L ≠ 0 → star (ŵ K) ⬝ᵥ ŵ L = if K = L then 1 else 0) :
    sqNorm (∑ K, a K • ŵ K) = ∑ K, ‖a K‖ ^ 2 := by
  have hd : star (∑ K, a K • ŵ K) ⬝ᵥ (∑ L, a L • ŵ L) = ∑ K, ((‖a K‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single K]
    · by_cases hK : a K = 0
      · simp [hK]
      · rw [star_smul, smul_dotProduct, dotProduct_smul, hŵ K K hK hK, ite_eq_left rfl, smul_eq_mul,
          smul_eq_mul, mul_one, Complex.ofReal_pow]
        exact Complex.conj_mul' (a K)
    · intro L _ hLK
      by_cases hK : a K = 0
      · simp [hK]
      by_cases hL : a L = 0
      · simp [hL]
      rw [star_smul, smul_dotProduct, dotProduct_smul, hŵ K L hK hL, ite_eq_right (Ne.symm hLK)]
      simp
    · intro h
      exact absurd (Finset.mem_univ K) h
  rw [star_dotProduct_self_eq, ← Complex.ofReal_sum] at hd
  exact_mod_cast hd

theorem holder_cut_eigenbasis (e : T₁ × T₂ ≃ W) {σ : Matrix W W ℂ} (hσ : σ.PosSemidef)
    (v₀ : T₂) (g : ι → T₁ → ℂ) (hg : ∀ J K, star (g J) ⬝ᵥ g K = if J = K then 1 else 0)
    (C : ι → ℂ) (ŵ : ι → T₂ → ℂ)
    (hŵ : ∀ K L, C K ≠ 0 → C L ≠ 0 → star (ŵ K) ⬝ᵥ ŵ L = if K = L then 1 else 0)
    (φ : W → ℂ) (hφ : ∀ a v, φ (e (a, v)) = ∑ K, C K * g K a * ŵ K v) (x : W → ℂ)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp0 : 0 < p) (hq2 : 2 ≤ q) :
    ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re *
      (∑ i, eigenvalues (B0031.margOf e σ) i ^ (p / 2)) ^ (1 / p) *
      (∑ K, ‖C K‖ ^ q) ^ (1 / q) := by
  have hM := B0031.margOf_posSemidef e hσ
  have he := isOrthonormalEigenbasis_eigenvectorBasis hM.isHermitian
  have hf := isONB_eigenvectorBasis hM.isHermitian
  set f : T₁ → T₁ → ℂ := fun j => ⇑(hM.isHermitian.eigenvectorBasis j) with hf_def
  have hexp := eq_sum_coef_normalized hf e φ v₀
  have h1 := holder_cut e hσ f (fun J => normalized v₀ (coef e f φ J))
    (fun J => normalized_unit _ _) (fun J => (Real.sqrt (sqNorm (coef e f φ J)) : ℂ)) φ hexp x
    hpq hp0
  have hd : ∀ J, (star (f J) ⬝ᵥ (B0031.margOf e σ *ᵥ f J)).re = eigenvalues (B0031.margOf e σ) J :=
    fun J => by
      rw [he.eigen J, dotProduct_smul, hf.orth J J, ite_eq_left rfl, smul_eq_mul, mul_one,
        Complex.ofReal_re, eigenvalues_of_isHermitian hM.isHermitian]
  simp only [hd] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (eigenvalues_nonneg_of_posSemidef hM i) _) _)))
  have hs : ∀ J, sqNorm (coef e f φ J) = ∑ K, ‖star (f J) ⬝ᵥ g K‖ ^ 2 * ‖C K‖ ^ 2 := by
    intro J
    rw [coef_of_expansion e f g C ŵ φ hφ J, sqNorm_sum_smul_of_orth]
    · refine Finset.sum_congr rfl fun K _ => ?_
      rw [norm_mul, mul_pow, mul_comm]
    · intro K L hK hL
      exact hŵ K L (left_ne_zero_of_mul hK) (left_ne_zero_of_mul hL)
  have hunit : ∀ K, ∑ a, ‖g K a‖ ^ 2 = 1 := fun K => by
    have h := congrArg Complex.re (hg K K)
    rw [ite_eq_left rfl, star_dotProduct_self_eq, Complex.ofReal_re, Complex.one_re] at h
    exact h
  have hfunit : ∀ J, ∑ a, ‖f J a‖ ^ 2 = 1 := fun J => by
    have h := congrArg Complex.re (hf.orth J J)
    rw [ite_eq_left rfl, star_dotProduct_self_eq, Complex.ofReal_re, Complex.one_re] at h
    exact h
  have hmaj := sum_rpow_le_of_substochastic (w := fun J K => ‖star (f J) ⬝ᵥ g K‖ ^ 2)
    (y := fun K => ‖C K‖ ^ 2) (fun J K => sq_nonneg _)
    (fun J => by
      simp only [norm_star_dotProduct_comm (f J)]
      exact (bessel_sum g hg (f J)).trans (hfunit J).le)
    (fun K => (bessel_sum f hf.orth (g K)).trans (hunit K).le) (fun K => sq_nonneg _)
    (r := q / 2) (by linarith)
  have hq0 : 0 < q := by linarith
  have hl : ∀ J, ‖(Real.sqrt (sqNorm (coef e f φ J)) : ℂ)‖ ^ q =
      (∑ K, ‖star (f J) ⬝ᵥ g K‖ ^ 2 * ‖C K‖ ^ 2) ^ (q / 2) := fun J => by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), hs J, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun K _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      one_div_mul_eq_div]
  have hr : ∀ K, (‖C K‖ ^ 2) ^ (q / 2) = ‖C K‖ ^ q := fun K => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp only [hl]
  simp only [hr] at hmaj
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun J _ => Real.rpow_nonneg
    (Finset.sum_nonneg fun K _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _) hmaj
    (one_div_nonneg.2 hq0.le)

end Holder

end

end B0110
