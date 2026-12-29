module

public import B0189.Petz.Spectral
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

noncomputable section

namespace B0189

open Matrix Polynomial
open scoped ComplexOrder

section Resolution

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem cfc_eq_aeval_interpolate {A : Matrix ι ι ℂ} (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    {s : Finset ℝ} (hs : spectrum ℝ A ⊆ s) :
    cfc f A = aeval A (Lagrange.interpolate s id f) := by
  rw [← cfc_polynomial (Lagrange.interpolate s id f) A hA]
  exact cfc_congr fun x hx =>
    (Lagrange.eval_interpolate_at_node (r := f) (hvs := Set.injOn_id _) (hi := hs hx)).symm

theorem sum_smul_pow_of_resolution (P : κ → Matrix ι ι ℂ) (μ : κ → ℝ)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) (hsum : ∑ k, P k = 1) (n : ℕ) :
    (∑ k, μ k • P k) ^ n = ∑ k, μ k ^ n • P k := by
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_smul_comm, hP, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, pow_succ]

theorem aeval_sum_smul_of_resolution (P : κ → Matrix ι ι ℂ) (μ : κ → ℝ)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) (hsum : ∑ k, P k = 1) (p : ℝ[X]) :
    aeval (∑ k, μ k • P k) p = ∑ k, p.eval (μ k) • P k := by
  rw [aeval_eq_sum_range]
  simp only [sum_smul_pow_of_resolution P μ hP hsum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_eq_sum_range, Finset.sum_smul]

theorem cfc_sum_smul_of_resolution (P : κ → Matrix ι ι ℂ) (μ : κ → ℝ)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) (hsum : ∑ k, P k = 1)
    (hA : IsSelfAdjoint (∑ k, μ k • P k)) (f : ℝ → ℝ) :
    cfc f (∑ k, μ k • P k) = ∑ k, f (μ k) • P k := by
  classical
  have hfin := (∑ k, μ k • P k).finite_real_spectrum
  rw [cfc_eq_aeval_interpolate hA f (s := hfin.toFinset ∪ Finset.univ.image μ)
    (fun x hx => Finset.mem_union_left _ (hfin.mem_toFinset.2 hx)),
    aeval_sum_smul_of_resolution P μ hP hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (fun x : ℝ => x • P k)
    (Lagrange.eval_interpolate_at_node (r := f) (hvs := Set.injOn_id _)
      (hi := Finset.mem_union_right _ (Finset.mem_image_of_mem μ (Finset.mem_univ k))))

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem isSelfAdjoint_sum_smul {P : κ → Matrix ι ι ℂ} (hP : ∀ k, IsSelfAdjoint (P k))
    (μ : κ → ℝ) : IsSelfAdjoint (∑ k, μ k • P k) := by
  show star _ = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [star_smul, star_trivial, (hP k).star_eq]

omit [DecidableEq ι] in
theorem posSemidef_of_isSelfAdjoint_of_idempotent {P : Matrix ι ι ℂ} (hP : IsSelfAdjoint P)
    (hPP : P * P = P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [show Pᴴ = P from hP, hPP] at h

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem posSemidef_sum_smul {P : κ → Matrix ι ι ℂ} (hP : ∀ k, (P k).PosSemidef) {μ : κ → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) : (∑ k, μ k • P k).PosSemidef := by
  refine posSemidef_sum _ fun k _ => ?_
  rw [show μ k • P k = ((μ k : ℝ) : ℂ) • P k from (Complex.coe_smul _ _).symm]
  exact (hP k).smul (by exact_mod_cast hμ k)

omit [DecidableEq ι] in
theorem sum_fiberwise_resolution {J : Type} [Fintype J] [DecidableEq J]
    (P : κ → Matrix ι ι ℂ) (g : κ → J)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) (j l : J) :
    (∑ k ∈ Finset.univ.filter (g · = j), P k) * (∑ k ∈ Finset.univ.filter (g · = l), P k) =
      if j = l then ∑ k ∈ Finset.univ.filter (g · = j), P k else 0 := by
  rw [Finset.sum_mul_sum]
  split_ifs with hjl
  · subst hjl
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [hP, ite_eq_right (Ne.symm hk')]) (fun h =>
      (h hk).elim), hP, ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun k' hk' => ?_
    rw [hP, ite_eq_right]
    rintro rfl
    exact hjl ((Finset.mem_filter.1 hk).2.symm.trans (Finset.mem_filter.1 hk').2)

end Resolution

section Eigen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_single_self (c : ι → ℂ) : ∑ i, single i i (c i) = diagonal c := by
  ext a b
  rw [Matrix.sum_apply, diagonal_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single a
      (fun i _ hi => single_apply_of_ne _ _ _ _ _ fun h' : i = a ∧ i = a => hi h'.1)
      (fun h => (h (Finset.mem_univ a)).elim), single_apply_same]
  · exact Finset.sum_eq_zero fun i _ =>
      single_apply_of_ne _ _ _ _ _ fun h' : i = a ∧ i = b => h (h'.1.symm.trans h'.2)

def eigenvectorProjection {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) * single i i 1 *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ)

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

theorem eigenvectorProjection_mul (i j : ι) :
    eigenvectorProjection hA i * eigenvectorProjection hA j =
      if i = j then eigenvectorProjection hA i else 0 := by
  have hU : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * hA.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  simp only [eigenvectorProjection]
  rw [show ∀ a b c d e f : Matrix ι ι ℂ, a * b * c * (d * e * f) = a * (b * (c * d) * e) * f from
    fun a b c d e f => by simp only [mul_assoc], hU, mul_one]
  split_ifs with h
  · subst h
    rw [single_mul_single_same, mul_one]
  · simp [h]

theorem sum_eigenvectorProjection : ∑ i, eigenvectorProjection hA i = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      = 1 := Unitary.coe_mul_star_self _
  simp only [eigenvectorProjection]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_self, diagonal_one, mul_one, hU]

theorem sum_smul_eigenvectorProjection :
    ∑ i, hA.eigenvalues i • eigenvectorProjection hA i = A := by
  conv_rhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← sum_single_self, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show single i i ((RCLike.ofReal ∘ hA.eigenvalues) i) = hA.eigenvalues i • single i i (1 : ℂ)
    by rw [smul_single]; congr 1; simp, eigenvectorProjection, Matrix.mul_smul, Matrix.smul_mul]

theorem isSelfAdjoint_eigenvectorProjection (i : ι) :
    IsSelfAdjoint (eigenvectorProjection hA i) := by
  show star _ = _
  rw [eigenvectorProjection, star_mul, star_mul, star_star,
    show star (single i i (1 : ℂ)) = single i i 1 by
      rw [star_eq_conjTranspose, conjTranspose_single, star_one], mul_assoc]

theorem eigenvectorProjection_mul_self (i : ι) :
    eigenvectorProjection hA i * eigenvectorProjection hA i = eigenvectorProjection hA i := by
  rw [eigenvectorProjection_mul, ite_eq_left rfl]

theorem posSemidef_eigenvectorProjection (i : ι) : (eigenvectorProjection hA i).PosSemidef :=
  posSemidef_of_isSelfAdjoint_of_idempotent (isSelfAdjoint_eigenvectorProjection hA i)
    (eigenvectorProjection_mul_self hA i)

theorem trace_eigenvectorProjection (i : ι) : (eigenvectorProjection hA i).trace = 1 := by
  have hU : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * hA.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  rw [eigenvectorProjection, trace_mul_comm, ← mul_assoc, hU, one_mul, trace_single_eq_same]

theorem cfc_eq_sum_eigenvectorProjection (f : ℝ → ℝ) :
    cfc f A = ∑ i, f (hA.eigenvalues i) • eigenvectorProjection hA i := by
  have h := cfc_sum_smul_of_resolution _ hA.eigenvalues (eigenvectorProjection_mul hA)
    (sum_eigenvectorProjection hA) (by rw [sum_smul_eigenvectorProjection hA]; exact hA) f
  rwa [sum_smul_eigenvectorProjection hA] at h

theorem trace_cfc_eq_sum (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_eq_sum_eigenvectorProjection hA, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_smul, trace_eigenvectorProjection, Complex.real_smul, mul_one]

include hA in
theorem trace_cfc_eq_sum_roots (f : ℝ → ℝ) :
    (cfc f A).trace = (A.charpoly.roots.map fun z => ((f z.re : ℝ) : ℂ)).sum := by
  rw [trace_cfc_eq_sum hA, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  congr 1

end Eigen

theorem trace_cfc_mul_conjTranspose {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (K : Matrix m n ℂ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    (cfc f (K * Kᴴ)).trace = (cfc f (Kᴴ * K)).trace := by
  rw [trace_cfc_eq_sum_roots (isHermitian_mul_conjTranspose_self K),
    trace_cfc_eq_sum_roots (isHermitian_conjTranspose_mul_self K)]
  have h := congrArg Polynomial.roots (charpoly_mul_comm' K Kᴴ)
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_X_pow, roots_X_pow] at h
  have h2 := congrArg (fun s : Multiset ℂ => (s.map fun z => ((f z.re : ℝ) : ℂ)).sum) h
  simpa [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, hf] using h2

section Calculus

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sum_smul_mul_sum_smul_of_resolution (P : κ → Matrix ι ι ℂ) (a b : κ → ℝ)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) :
    (∑ k, a k • P k) * (∑ k, b k • P k) = ∑ k, (a k * b k) • P k := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_mul_smul_comm, hP, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

omit [DecidableEq ι] in
theorem mul_sum_smul_of_resolution (P : κ → Matrix ι ι ℂ) (a : κ → ℝ)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) (j : κ) :
    P j * ∑ k, a k • P k = a j • P j := by
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul, hP, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

omit [DecidableEq ι] in
theorem sum_smul_mul_of_resolution (P : κ → Matrix ι ι ℂ) (a : κ → ℝ)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) (j : κ) :
    (∑ k, a k • P k) * P j = a j • P j := by
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul, hP, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

omit [DecidableEq ι] in
theorem re_trace_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  simpa using (Complex.le_def.1 hM.trace_nonneg).1

omit [DecidableEq ι] in
theorem re_trace_mul_nonneg_of_idempotent {P R : Matrix ι ι ℂ} (hP : IsSelfAdjoint P)
    (hPP : P * P = P) (hR : R.PosSemidef) : 0 ≤ (P * R).trace.re := by
  have h := hR.conjTranspose_mul_mul_same P
  rw [show Pᴴ = P from hP] at h
  rw [show (P * R).trace = (P * R * P).trace by rw [trace_mul_comm (P * R) P, ← mul_assoc, hPP]]
  exact re_trace_nonneg h

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

include hA in
theorem cfc_eq_of_eq_sum_smul {B : Matrix ι ι ℂ} (μ : ι → ℝ)
    (hB : B = ∑ k, μ k • eigenvectorProjection hA k) (f : ℝ → ℝ) :
    cfc f B = ∑ k, f (μ k) • eigenvectorProjection hA k := by
  subst hB
  exact cfc_sum_smul_of_resolution _ μ (eigenvectorProjection_mul hA)
    (sum_eigenvectorProjection hA)
    (isSelfAdjoint_sum_smul (isSelfAdjoint_eigenvectorProjection hA) μ) f

include hA in
theorem cfc_cfc_eq (f g : ℝ → ℝ) : cfc f (cfc g A) = cfc (fun x => f (g x)) A := by
  rw [cfc_eq_of_eq_sum_smul hA (fun k => g (hA.eigenvalues k))
    (cfc_eq_sum_eigenvectorProjection hA g), cfc_eq_sum_eigenvectorProjection hA]

include hA in
theorem cfc_smul_eq (c : ℝ) (f : ℝ → ℝ) :
    cfc f (c • A) = ∑ k, f (c * hA.eigenvalues k) • eigenvectorProjection hA k := by
  refine cfc_eq_of_eq_sum_smul hA _ ?_ f
  conv_lhs => rw [← sum_smul_eigenvectorProjection hA]
  rw [Finset.smul_sum]
  simp only [smul_smul]

include hA in
theorem cfc_mul_cfc_eq (f g : ℝ → ℝ) : cfc f A * cfc g A = cfc (fun x => f x * g x) A := by
  rw [cfc_eq_sum_eigenvectorProjection hA f, cfc_eq_sum_eigenvectorProjection hA g,
    cfc_eq_sum_eigenvectorProjection hA,
    sum_smul_mul_sum_smul_of_resolution _ _ _ (eigenvectorProjection_mul hA)]

include hA in
theorem mul_eigenvectorProjection (i : ι) :
    A * eigenvectorProjection hA i = hA.eigenvalues i • eigenvectorProjection hA i := by
  have h := sum_smul_mul_of_resolution _ hA.eigenvalues (eigenvectorProjection_mul hA) i
  rwa [sum_smul_eigenvectorProjection hA] at h

include hA in
theorem re_trace_cfc_mul (f : ℝ → ℝ) (R : Matrix ι ι ℂ) :
    (cfc f A * R).trace.re =
      ∑ k, f (hA.eigenvalues k) * (eigenvectorProjection hA k * R).trace.re := by
  rw [cfc_eq_sum_eigenvectorProjection hA, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

omit hA in
theorem re_trace_mul_nonneg {M R : Matrix ι ι ℂ} (hM : M.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ (M * R).trace.re := by
  have h := re_trace_cfc_mul hM.1 (fun x => x) R
  rw [cfc_id' ℝ M (show IsSelfAdjoint M from hM.1)] at h
  rw [h]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hM.eigenvalues_nonneg k)
    (re_trace_mul_nonneg_of_idempotent (isSelfAdjoint_eigenvectorProjection hM.1 k)
      (eigenvectorProjection_mul_self hM.1 k) hR)

omit hA in
theorem posSemidef_cfc {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ k, 0 ≤ f (hM.eigenvalues k)) : (cfc f M).PosSemidef := by
  rw [cfc_eq_sum_eigenvectorProjection hM]
  exact posSemidef_sum_smul (posSemidef_eigenvectorProjection hM) hf

omit hA in
theorem cfc_rpow_half_mul_self {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) M * cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) M = M := by
  rw [cfc_mul_cfc_eq hM.1, cfc_eq_sum_eigenvectorProjection hM.1]
  conv_rhs => rw [← sum_smul_eigenvectorProjection hM.1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.rpow_add' (hM.eigenvalues_nonneg k) (by norm_num)]
  norm_num

omit hA in
theorem cfc_rpow_smul {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {y : ℝ} (hy : 0 ≤ y) (q : ℝ) :
    cfc (fun r : ℝ => r ^ q) (y • M) = y ^ q • cfc (fun r : ℝ => r ^ q) M := by
  rw [cfc_smul_eq hM.1, cfc_eq_sum_eigenvectorProjection hM.1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.mul_rpow hy (hM.eigenvalues_nonneg k), smul_smul]

end Calculus

end B0189

end
