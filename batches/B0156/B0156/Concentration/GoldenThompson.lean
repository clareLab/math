module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Lp.Matrix
public import B0156.Concentration.LieProduct
public import B0156.Concentration.MatrixExponential

@[expose] public section

namespace B0156

open Matrix Finset NormedSpace Filter InnerProductSpace
open scoped MatrixOrder ComplexOrder Topology InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_real_smul {a : Matrix ι ι ℂ} (ha : a.IsHermitian) (r : ℝ) :
    (r • a).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, ha.eq, star_trivial]

lemma smul_one_mulVec (c : ℂ) (v : ι → ℂ) : (c • (1 : Matrix ι ι ℂ)) *ᵥ v = c • v := by
  ext x
  rw [smul_one_eq_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]

lemma re_star_dotProduct_diagonal_mulVec (d : ι → ℝ) (g : ι → ℂ) :
    (star g ⬝ᵥ (diagonal (fun j => (d j : ℂ)) *ᵥ g)).re = ∑ j, d j * Complex.normSq (g j) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

lemma conj_pow_of_mul_eq_one {U V : Matrix ι ι ℂ} (hUV : U * V = 1) (hVU : V * U = 1)
    (D : Matrix ι ι ℂ) (k : ℕ) : (U * D * V) ^ k = U * D ^ k * V := by
  induction k with
  | zero => simp [hUV]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V U (D * V), hVU, Matrix.one_mul]

lemma re_quadratic_pow_le {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {f : ι → ℂ}
    (hf : star f ⬝ᵥ f = 1) (p : ℕ) :
    (star f ⬝ᵥ (Q *ᵥ f)).re ^ p ≤ (star f ⬝ᵥ ((Q ^ p) *ᵥ f)).re := by
  set U := (hQ.1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hQe : Q = U * diagonal (fun j => (hQ.1.eigenvalues j : ℂ)) * star U :=
    (eq_conj_diagonal hQ.1)
  have hU : U * star U = 1 := (unitary_mul_star hQ.1)
  have hU' : star U * U = 1 := (star_mul_unitary hQ.1)
  have hμ0 : ∀ j, 0 ≤ hQ.1.eigenvalues j := fun j => hQ.eigenvalues_nonneg j
  set μ := hQ.1.eigenvalues
  set g := star U *ᵥ f
  have key : ∀ d : ι → ℝ, (star f ⬝ᵥ ((U * diagonal (fun j => (d j : ℂ)) * star U) *ᵥ f)).re =
      ∑ j, d j * Complex.normSq (g j) := by
    intro d
    have hg : star f ᵥ* U = star g := by
      show star f ᵥ* U = star (star U *ᵥ f)
      rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hg]
    exact re_star_dotProduct_diagonal_mulVec d g
  have hsum : ∑ j, Complex.normSq (g j) = 1 := by
    have h1 := key fun _ => 1
    have e : U * diagonal (fun _ => ((1 : ℝ) : ℂ)) * star U = 1 := by
      rw [Complex.ofReal_one, diagonal_one, Matrix.mul_one, hU]
    rw [e, one_mulVec, hf, Complex.one_re] at h1
    simpa using h1.symm
  have hpow : Q ^ p = U * diagonal (fun j => ((μ j ^ p : ℝ) : ℂ)) * star U := by
    rw [hQe, conj_pow_of_mul_eq_one hU hU', diagonal_pow]
    congr 3
    funext j
    simp [Complex.ofReal_pow]
  rw [hpow, key, hQe, key]
  have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun j => Complex.normSq (g j))
    (fun j => μ j) (fun j _ => Complex.normSq_nonneg _) hsum (fun j _ => hμ0 j) p
  simpa only [mul_comm] using h

lemma trace_eq_sum_of_orthonormal {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (f : κ → ι → ℂ) (hf : ∀ k l, star (f k) ⬝ᵥ f l = if k = l then 1 else 0)
    (Z : Matrix ι ι ℂ) : Z.trace = ∑ k, star (f k) ⬝ᵥ (Z *ᵥ f k) := by
  set V : Matrix ι ι ℂ := Matrix.of fun i j => f (e.symm j) i
  have hV : star V * V = 1 := by
    ext j j'
    have h := hf (e.symm j) (e.symm j')
    simp only [dotProduct, Pi.star_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, V, Matrix.of_apply]
    rw [h]
    simp [e.symm.injective.eq_iff]
  have hV' : V * star V = 1 := mul_eq_one_comm.mp hV
  calc Z.trace = (Z * (V * star V)).trace := by rw [hV', Matrix.mul_one]
    _ = (star V * Z * V).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ j, star (f (e.symm j)) ⬝ᵥ (Z *ᵥ f (e.symm j)) := by
        rw [Matrix.trace]
        refine sum_congr rfl fun j _ => ?_
        simp only [diag_apply, Matrix.mul_apply, Matrix.star_apply, V, Matrix.of_apply,
          dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ k, star (f k) ⬝ᵥ (Z *ᵥ f k) :=
        Equiv.sum_comp e.symm fun k => star (f k) ⬝ᵥ (Z *ᵥ f k)

omit [DecidableEq ι] in
lemma sq_le_re_quadratic {R : Matrix ι ι ℂ} {f : ι → ℂ} {l : ℝ} (hf : star f ⬝ᵥ f = 1)
    (hR : star f ⬝ᵥ (R *ᵥ f) = l) : l ^ 2 ≤ (star f ⬝ᵥ ((Rᴴ * R) *ᵥ f)).re := by
  have h0 := re_dotProduct_star_self_nonneg (R *ᵥ f - (l : ℂ) • f)
  have e1 : star f ⬝ᵥ ((Rᴴ * R) *ᵥ f) = star (R *ᵥ f) ⬝ᵥ (R *ᵥ f) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  have e2 : star (R *ᵥ f) ⬝ᵥ f = l := by
    have : star (R *ᵥ f) ⬝ᵥ f = star (star f ⬝ᵥ (R *ᵥ f)) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [this, hR, Complex.star_def, Complex.conj_ofReal]
  have hs : star ((l : ℂ) • f) = (l : ℂ) • star f := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [star_sub, hs, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hR,
    e2, hf, smul_eq_mul, mul_one, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re] at h0
  rw [e1]
  nlinarith

lemma pow_succ_conj_eq (Y Z : Matrix ι ι ℂ) (p : ℕ) :
    (Y * Z * Y) ^ (p + 1) = Y * (Z * (Y * Y)) ^ p * Z * Y := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

lemma trace_pow_succ_conj (Y Z : Matrix ι ι ℂ) (p : ℕ) :
    ((Y * Z * Y) ^ (p + 1)).trace = ((Z * (Y * Y)) ^ (p + 1)).trace := by
  rw [pow_succ_conj_eq, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, pow_succ]
  simp only [Matrix.mul_assoc]

lemma exp_half_mul_self {a : Matrix ι ι ℂ} :
    exp ((1 / 2 : ℝ) • a) * exp ((1 / 2 : ℝ) • a) = exp a := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  norm_num

lemma exp_mul_exp_neg (a : Matrix ι ι ℂ) : exp a * exp (-a) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl a)), add_neg_cancel,
    exp_zero]

lemma exp_neg_mul_exp (a : Matrix ι ι ℂ) : exp (-a) * exp a = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl a)), neg_add_cancel,
    exp_zero]

theorem re_trace_exp_mul_exp_pow_le {a b : Matrix ι ι ℂ} (ha : a.IsHermitian)
    (hb : b.IsHermitian) {m : ℕ} (hm : 0 < m) :
    ((exp a * exp b) ^ (2 * m)).trace.re ≤
      ((exp a * exp a * (exp b * exp b)) ^ m).trace.re := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  set H := exp ((1 / 2 : ℝ) • a)
  set Hi := exp (-((1 / 2 : ℝ) • a))
  set G := exp ((1 / 2 : ℝ) • b)
  set X := exp a
  set Y := exp b
  have hHh : Hᴴ = H := (isHermitian_real_smul ha _).exp
  have hGh : Gᴴ = G := (isHermitian_real_smul hb _).exp
  have hXh : Xᴴ = X := ha.exp
  have hYh : Yᴴ = Y := hb.exp
  have hHH : H * H = X := exp_half_mul_self
  have hGG : G * G = Y := exp_half_mul_self
  have hHHi : H * Hi = 1 := exp_mul_exp_neg _
  have hHiH : Hi * H = 1 := exp_neg_mul_exp _
  set P := H * Y * H
  have hPe : P = (G * H)ᴴ * (G * H) := by
    rw [conjTranspose_mul, hHh, hGh]
    simp only [P, ← hGG, Matrix.mul_assoc]
  have hP : P.PosSemidef := by
    rw [hPe]
    exact posSemidef_conjTranspose_mul_self _
  set lam := hP.1.eigenvalues
  set v : ι → ι → ℂ := fun i => ⇑(hP.1.eigenvectorBasis i)
  have hXY : X * Y = H * P * Hi := by
    simp only [P, Matrix.mul_assoc]
    rw [hHHi, Matrix.mul_one, ← Matrix.mul_assoc, hHH]
  have hlhs : ((X * Y) ^ (2 * (p + 1))).trace.re = ∑ i, lam i ^ (2 * (p + 1)) := by
    rw [hXY, conj_pow_of_mul_eq_one hHHi hHiH, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, hHiH, Matrix.mul_one]
    have hU := (unitary_mul_star hP.1)
    have hU' := (star_mul_unitary hP.1)
    rw [(eq_conj_diagonal hP.1), conj_pow_of_mul_eq_one hU hU', diagonal_pow,
      trace_conj_diagonal hU', Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [← Complex.ofReal_pow, lam]
  set R := X * Y
  set Q := Rᴴ * R
  have hQ : Q.PosSemidef := posSemidef_conjTranspose_mul_self R
  have hQe : Q = Y * (X * X) * Y := by
    simp only [Q, R, conjTranspose_mul, hXh, hYh, Matrix.mul_assoc]
  have hrhs : ((X * X * (Y * Y)) ^ (p + 1)).trace.re = (Q ^ (p + 1)).trace.re := by
    rw [hQe, trace_pow_succ_conj]
  rw [hlhs, hrhs]
  set d := Fintype.card ι
  set σ : Fin d ≃ ι := (Fintype.equivFin ι).symm
  set L := toLpLin 2 2 H
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : H *ᵥ WithLp.ofLp x = 0 := by
      have := congrArg WithLp.ofLp hx
      simpa [L, toLpLin_apply] using this
    have h2 : WithLp.ofLp x = 0 := by
      rw [← one_mulVec (WithLp.ofLp x), ← hHiH, ← mulVec_mulVec, h1, mulVec_zero]
    exact (WithLp.ofLp_eq_zero 2).mp h2
  set w : Fin d → EuclideanSpace ℂ ι := fun k => L (hP.1.eigenvectorBasis (σ k))
  have hlin : LinearIndependent ℂ w :=
    (hP.1.eigenvectorBasis.orthonormal.linearIndependent.comp σ σ.injective).map' L hker
  set e := gramSchmidtNormed ℂ w
  have he : Orthonormal ℂ e := gramSchmidtNormed_orthonormal hlin
  set f : Fin d → ι → ℂ := fun k => WithLp.ofLp (e k)
  have hf : ∀ k l, star (f k) ⬝ᵥ f l = if k = l then 1 else 0 := by
    intro k l
    show star (WithLp.ofLp (e k)) ⬝ᵥ WithLp.ofLp (e l) = _
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp he k l
  have hw : ∀ j, toLpLin 2 2 R (w j) = (lam (σ j) : ℂ) • w j := by
    intro j
    simp only [w, L, toLpLin_apply, mulVec_mulVec]
    have hRH : R * H = H * P := by
      simp only [R, P, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc H H, hHH]
    rw [hRH, ← mulVec_mulVec, hP.1.mulVec_eigenvectorBasis, mulVec_smul]
    ext i
    simp [Complex.real_smul, lam]
  have hdiag : ∀ k, star (f k) ⬝ᵥ (R *ᵥ f k) = (lam (σ k) : ℂ) := by
    intro k
    set T := toLpLin 2 2 (R - (lam (σ k) : ℂ) • 1)
    have hT : ∀ j, T (w j) = ((lam (σ j) : ℂ) - lam (σ k)) • w j := by
      intro j
      have : T (w j) = toLpLin 2 2 R (w j) - (lam (σ k) : ℂ) • w j := by
        simp only [T, toLpLin_apply, sub_mulVec, smul_one_mulVec, WithLp.toLp_sub,
          WithLp.toLp_smul, WithLp.toLp_ofLp]
      rw [this, hw, sub_smul]
    have hspan : Submodule.span ℂ (w '' Set.Iic k) ≤
        (Submodule.span ℂ (w '' Set.Iio k)).comap T := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rw [hT]
      rcases (Set.mem_Iic.mp hj).lt_or_eq with hjk | hjk
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjk, rfl⟩)
      · rw [hjk, sub_self, zero_smul]
        exact Submodule.zero_mem _
    have hek : e k ∈ Submodule.span ℂ (w '' Set.Iic k) := by
      have h1 : e k ∈ Submodule.span ℂ (gramSchmidtNormed ℂ w '' Set.Iic k) :=
        Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩
      rwa [span_gramSchmidtNormed, span_gramSchmidt_Iic] at h1
    have hTe : T (e k) ∈ Submodule.span ℂ (e '' Set.Iio k) := by
      have h1 := hspan hek
      rw [Submodule.mem_comap] at h1
      rwa [← span_gramSchmidt_Iio, ← span_gramSchmidtNormed] at h1
    have horth : Submodule.span ℂ (e '' Set.Iio k) ≤ (ℂ ∙ e k)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact he.2 (Set.mem_Iio.mp hj).ne'
    have h0 : inner ℂ (e k) (T (e k)) = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (horth hTe)
    have h1 : inner ℂ (e k) (e k) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he.1 k]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0 h1
    simp only [T, toLpLin_apply, WithLp.ofLp_toLp, sub_mulVec, smul_one_mulVec,
      sub_dotProduct, smul_dotProduct, smul_eq_mul] at h0
    rw [h1, mul_one, sub_eq_zero] at h0
    show star (WithLp.ofLp (e k)) ⬝ᵥ (R *ᵥ WithLp.ofLp (e k)) = _
    rw [dotProduct_comm]
    exact h0
  have hunit : ∀ k, star (f k) ⬝ᵥ f k = 1 := fun k => by simpa using hf k k
  have hlam : ∀ i, 0 ≤ lam i := fun i => hP.eigenvalues_nonneg i
  rw [trace_eq_sum_of_orthonormal σ f hf, Complex.re_sum,
    ← Equiv.sum_comp σ fun i => lam i ^ (2 * (p + 1))]
  refine sum_le_sum fun k _ => ?_
  calc lam (σ k) ^ (2 * (p + 1)) = (lam (σ k) ^ 2) ^ (p + 1) := by rw [pow_mul]
    _ ≤ (star (f k) ⬝ᵥ (Q *ᵥ f k)).re ^ (p + 1) :=
        pow_le_pow_left₀ (sq_nonneg _) (sq_le_re_quadratic (hunit k) (hdiag k)) _
    _ ≤ (star (f k) ⬝ᵥ ((Q ^ (p + 1)) *ᵥ f k)).re := re_quadratic_pow_le hQ (hunit k) _

theorem re_trace_pow_le_golden_thompson {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : ℕ) :
    ((exp (((2 : ℝ) ^ k)⁻¹ • A) * exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace.re ≤
      (exp A * exp B).trace.re := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq : ∀ Z : Matrix ι ι ℂ, exp (((2 : ℝ) ^ (k + 1))⁻¹ • Z) *
        exp (((2 : ℝ) ^ (k + 1))⁻¹ • Z) = exp (((2 : ℝ) ^ k)⁻¹ • Z) := by
      intro Z
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
      congr 2
      rw [pow_succ]
      ring
    have h := re_trace_exp_mul_exp_pow_le (isHermitian_real_smul hA ((2 : ℝ) ^ (k + 1))⁻¹)
      (isHermitian_real_smul hB ((2 : ℝ) ^ (k + 1))⁻¹) (pow_pos two_pos k)
    rw [hsq, hsq] at h
    rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring]
    exact h.trans ih

theorem golden_thompson {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (exp (A + B)).trace.re ≤ (exp A * exp B).trace.re := by
  have hlim := (tendsto_exp_mul_exp_pow A B).comp
    (tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id)
  have hcont : Continuous fun X : Matrix ι ι ℂ => X.trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_trace)
  have h2 := (hcont.tendsto _).comp hlim
  refine le_of_tendsto' h2 fun k => ?_
  have := re_trace_pow_le_golden_thompson hA hB k
  simpa [Function.comp_def] using this

end B0156
