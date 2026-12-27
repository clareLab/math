module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Roots
public import B0156.Reduction.SchmidtDecomposition

@[expose] public section

namespace B0156

open Matrix Finset Polynomial
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma nonneg_of_pos_mul_nonneg {t z : ℂ} (ht : 0 < t) (h : 0 ≤ t * z) : 0 ≤ z := by
  rw [Complex.lt_def] at ht
  rw [Complex.le_def] at h ⊢
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im] at ht h ⊢
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨h3, h4⟩ := h
  rw [← h2] at h3 h4
  simp only [zero_mul, sub_zero, add_zero] at h3 h4
  constructor
  · nlinarith
  · rcases mul_eq_zero.mp h4.symm with h6 | h6
    · linarith
    · exact h6.symm

omit [DecidableEq ι] in
lemma mul_star_le_of_posSemidef {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x v : ι → ℂ) :
    (star x ⬝ᵥ M *ᵥ v) * star (star x ⬝ᵥ M *ᵥ v) ≤
      (star x ⬝ᵥ M *ᵥ x) * (star v ⬝ᵥ M *ᵥ v) := by
  have hst : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x :=
    hM.isHermitian.star_dotProduct_mulVec_comm x x
  have hvx : star v ⬝ᵥ M *ᵥ x = star (star x ⬝ᵥ M *ᵥ v) :=
    (hM.isHermitian.star_dotProduct_mulVec_comm x v).symm
  rcases (hM.dotProduct_mulVec_nonneg x).lt_or_eq with hpos | hzero
  · have h0 := hM.dotProduct_mulVec_nonneg
      ((star x ⬝ᵥ M *ᵥ x) • v - (star x ⬝ᵥ M *ᵥ v) • x)
    have e : star ((star x ⬝ᵥ M *ᵥ x) • v - (star x ⬝ᵥ M *ᵥ v) • x) ⬝ᵥ
        M *ᵥ ((star x ⬝ᵥ M *ᵥ x) • v - (star x ⬝ᵥ M *ᵥ v) • x) =
        (star x ⬝ᵥ M *ᵥ x) * ((star x ⬝ᵥ M *ᵥ x) * (star v ⬝ᵥ M *ᵥ v) -
          (star x ⬝ᵥ M *ᵥ v) * star (star x ⬝ᵥ M *ᵥ v)) := by
      simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hst, hvx]
      ring
    rw [e] at h0
    exact sub_nonneg.mp (nonneg_of_pos_mul_nonneg hpos h0)
  · have hMx : M *ᵥ x = 0 := hM.dotProduct_mulVec_zero_iff.mp hzero.symm
    rw [← hvx, hMx]
    simp

omit [DecidableEq ι] in
lemma posSemidef_smul_sub_vecMulVec {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x : ι → ℂ) :
    ((star x ⬝ᵥ M *ᵥ x) • M - vecMulVec (M *ᵥ x) (star (M *ᵥ x))).PosSemidef := by
  have hst : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x :=
    hM.isHermitian.star_dotProduct_mulVec_comm x x
  have hH : ((star x ⬝ᵥ M *ᵥ x) • M - vecMulVec (M *ᵥ x) (star (M *ᵥ x))).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, hst, hM.isHermitian.eq,
      conjTranspose_vecMulVec, star_star]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  rw [sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, star_mulVec,
    hM.isHermitian.eq, ← dotProduct_mulVec,
    (hM.isHermitian.star_dotProduct_mulVec_comm x v).symm]
  exact sub_nonneg.mpr (mul_star_le_of_posSemidef hM x v)

lemma det_toSquare_add_smul (F g : Fin 2 × Fin 2 → ℂ) (z : ℂ) :
    (toSquare (F + z • g)).det = (toSquare g).det * z ^ 2 +
      (F (0, 0) * g (1, 1) + g (0, 0) * F (1, 1) - F (0, 1) * g (1, 0) - g (0, 1) * F (1, 0)) * z +
      (toSquare F).det := by
  simp only [det_fin_two, toSquare_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma det_toSquare_smul_sub (F g : Fin 2 × Fin 2 → ℂ) (z : ℂ) :
    (toSquare (z • F - g)).det = (toSquare F).det * z ^ 2 +
      -(F (0, 0) * g (1, 1) + g (0, 0) * F (1, 1) - F (0, 1) * g (1, 0) - g (0, 1) * F (1, 0)) * z +
      (toSquare g).det := by
  simp only [det_fin_two, toSquare_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma det_toSquare_smul (c : ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    (toSquare (c • v)).det = c ^ 2 * (toSquare v).det := by
  simp only [det_fin_two, toSquare_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma exists_real_det_ne_zero (F g : Fin 2 × Fin 2 → ℂ) (hg : (toSquare g).det ≠ 0) :
    ∃ y : ℝ, (toSquare (F + (y : ℂ) • g)).det ≠ 0 ∧ (toSquare ((y : ℂ) • F - g)).det ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = F (0, 0) * g (1, 1) + g (0, 0) * F (1, 1) -
      F (0, 1) * g (1, 0) - g (0, 1) * F (1, 0) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ[X], p = C (toSquare g).det * X ^ 2 + C c * X + C (toSquare F).det :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], q = C (toSquare F).det * X ^ 2 + C (-c) * X + C (toSquare g).det :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => hg (by simpa [hp] using congrArg (fun r : ℂ[X] => r.coeff 2) h)
  have hq0 : q ≠ 0 := fun h => hg (by simpa [hq] using congrArg (fun r : ℂ[X] => r.coeff 0) h)
  have hpq : p * q ≠ 0 := mul_ne_zero hp0 hq0
  have hdeg : (p * q).natDegree ≤ 4 := by
    refine natDegree_mul_le.trans ?_
    rw [hp, hq]
    exact add_le_add natDegree_quadratic_le natDegree_quadratic_le
  have hR : (p * q).roots.toFinset.card <
      ((range 5).image (fun k : ℕ => ((k : ℝ) : ℂ))).card := by
    rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]
    calc (p * q).roots.toFinset.card ≤ Multiset.card (p * q).roots := Multiset.toFinset_card_le _
      _ ≤ (p * q).natDegree := card_roots' _
      _ < 5 := by omega
  obtain ⟨z, hz, hzr⟩ := exists_mem_notMem_of_card_lt_card hR
  obtain ⟨k, -, rfl⟩ := mem_image.mp hz
  have hev : (p * q).eval ((k : ℝ) : ℂ) ≠ 0 := fun h =>
    hzr (Multiset.mem_toFinset.mpr ((mem_roots hpq).mpr h))
  rw [eval_mul] at hev
  refine ⟨k, ?_, ?_⟩
  · rw [det_toSquare_add_smul, ← hc]
    simpa [hp] using left_ne_zero_of_mul hev
  · rw [det_toSquare_smul_sub, ← hc]
    simpa [hq] using right_ne_zero_of_mul hev

omit [Fintype ι] [DecidableEq ι] in
lemma vecMulVec_real_smul (c : ℝ) (v : ι → ℂ) :
    vecMulVec ((c : ℂ) • v) (star ((c : ℂ) • v)) = ((c * c : ℝ) : ℂ) • vecMulVec v (star v) := by
  ext a b
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma vecMulVec_mix (F g : ι → ℂ) (y : ℝ) :
    vecMulVec (F + (y : ℂ) • g) (star (F + (y : ℂ) • g)) +
        vecMulVec ((y : ℂ) • F - g) (star ((y : ℂ) • F - g)) =
      ((1 + y ^ 2 : ℝ) : ℂ) • (vecMulVec F (star F) + vecMulVec g (star g)) := by
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_sub, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  ring

lemma conj_diagonal_eq_sum (P : Matrix ι ι ℂ) (d : ι → ℝ) :
    P * diagonal (fun k => (d k : ℂ)) * star P =
      ∑ k, (d k : ℂ) • vecMulVec (fun a => P a k) (star fun a => P a k) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Pi.star_apply]
  ring

theorem exists_entangled_decomposition {M : TwoQubitMatrix} (hM : M.PosSemidef)
    (he : HasEntangledRange M) :
    ∃ a : (Fin 2 × Fin 2) × Fin 2 → Fin 2 × Fin 2 → ℂ, (∀ k, (toSquare (a k)).det ≠ 0) ∧
      M = ∑ k, vecMulVec (a k) (star (a k)) := by
  obtain ⟨x, hx⟩ := he
  have hu : (toSquare (M *ᵥ x)).det ≠ 0 := hx
  have hu0 : M *ᵥ x ≠ 0 := fun h => hu (by rw [h]; simp [det_fin_two, toSquare_apply])
  have ht0 : star x ⬝ᵥ M *ᵥ x ≠ 0 := fun h => hu0 (hM.dotProduct_mulVec_zero_iff.mp h)
  have htpos : 0 < star x ⬝ᵥ M *ᵥ x :=
    lt_of_le_of_ne (hM.dotProduct_mulVec_nonneg x) (Ne.symm ht0)
  obtain ⟨hre, him⟩ := Complex.lt_def.mp htpos
  have htr : star x ⬝ᵥ M *ᵥ x = ((star x ⬝ᵥ M *ᵥ x).re : ℂ) :=
    Complex.ext (by simp) (by simpa using him.symm)
  generalize hr : (star x ⬝ᵥ M *ᵥ x).re = r at htr hre
  have hrpos : 0 < r := by simpa using hre
  have hP := posSemidef_smul_sub_vecMulVec hM x
  rw [htr] at hP
  have hH := hP.isHermitian
  have hspec := (eq_conj_diagonal hH)
  rw [conj_diagonal_eq_sum] at hspec
  have hμ : ∀ k, 0 ≤ hH.eigenvalues k := hP.eigenvalues_nonneg
  set col : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ :=
    fun k a => (hH.eigenvectorUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) a k with hcol
  set F : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ :=
    fun k => (Real.sqrt (hH.eigenvalues k / r) : ℂ) • col k with hF
  set g : Fin 2 × Fin 2 → ℂ := (Real.sqrt (r⁻¹ / 4) : ℂ) • (M *ᵥ x) with hg
  have hsg : Real.sqrt (r⁻¹ / 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hgd : (toSquare g).det ≠ 0 := by
    rw [hg, det_toSquare_smul]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hsg)) hu
  have hy := fun k => exists_real_det_ne_zero (F k) g hgd
  choose y hy using hy
  set c : Fin 2 × Fin 2 → ℝ := fun k => Real.sqrt ((1 + y k ^ 2)⁻¹) with hcdef
  have hc0 : ∀ k, c k ≠ 0 := fun k => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : ∀ k, c k * c k * (1 + y k ^ 2) = 1 := fun k => by
    rw [hcdef, Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  refine ⟨fun p => (c p.1 : ℂ) • ![F p.1 + (y p.1 : ℂ) • g, (y p.1 : ℂ) • F p.1 - g] p.2,
    fun p => ?_, ?_⟩
  · dsimp only
    rw [det_toSquare_smul]
    refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hc0 p.1))) ?_
    obtain ⟨k, e⟩ := p
    fin_cases e
    · exact (hy k).1
    · exact (hy k).2
  · have hk : ∀ k, ∑ e : Fin 2, vecMulVec ((c k : ℂ) •
        ![F k + (y k : ℂ) • g, (y k : ℂ) • F k - g] e)
        (star ((c k : ℂ) • ![F k + (y k : ℂ) • g, (y k : ℂ) • F k - g] e)) =
        ((hH.eigenvalues k / r : ℝ) : ℂ) • vecMulVec (col k) (star (col k)) +
          ((r⁻¹ / 4 : ℝ) : ℂ) • vecMulVec (M *ᵥ x) (star (M *ᵥ x)) := fun k => by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [vecMulVec_real_smul, vecMulVec_real_smul, ← smul_add, vecMulVec_mix, smul_smul,
        ← Complex.ofReal_mul, hc k, Complex.ofReal_one, one_smul]
      simp only [hF, hg]
      rw [vecMulVec_real_smul, vecMulVec_real_smul,
        Real.mul_self_sqrt (div_nonneg (hμ k) hrpos.le), Real.mul_self_sqrt (by positivity)]
    simp only [Fintype.sum_prod_type]
    simp only [hk]
    have hM' : M = (r⁻¹ : ℂ) • (((r : ℂ) • M - vecMulVec (M *ᵥ x) (star (M *ᵥ x))) +
        vecMulVec (M *ᵥ x) (star (M *ᵥ x))) := by
      rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hrpos.ne'),
        one_smul]
    rw [hspec] at hM'
    conv_lhs => rw [hM']
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two, hcol]
    push_cast
    ring

end B0156
