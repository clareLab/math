module

public import B0189.ApproximateRank.Cut
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder

section Eigen

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}

theorem cfc_mulVec_eigenvectorBasis (hA : A.IsHermitian) (f : ℝ → ℝ) (j : Fin d) :
    cfc f A *ᵥ ⇑(hA.eigenvectorBasis j) =
      (f (hA.eigenvalues j) : ℂ) • ⇑(hA.eigenvectorBasis j) := by
  have h1 : (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      Pi.single j 1 = (f (hA.eigenvalues j) : ℂ) • Pi.single j 1 := by
    rw [diagonal_mulVec_single, mul_one]
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, IsHermitian.star_eigenvectorUnitary_mulVec, h1, mulVec_smul,
    IsHermitian.eigenvectorUnitary_mulVec]

theorem toEuclideanCLM_cfc_eigenvectorBasis (hA : A.IsHermitian) (f : ℝ → ℝ) (j : Fin d) :
    toEuclideanCLM (𝕜 := ℂ) (cfc f A) (hA.eigenvectorBasis j) =
      (f (hA.eigenvalues j) : ℂ) • hA.eigenvectorBasis j := by
  apply WithLp.ofLp_injective
  rw [ofLp_toEuclideanCLM, WithLp.ofLp_smul]
  exact cfc_mulVec_eigenvectorBasis hA f j

theorem inner_toEuclideanCLM_cfc (f : ℝ → ℝ) (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪x, toEuclideanCLM (𝕜 := ℂ) (cfc f A) y⟫_ℂ = ⟪toEuclideanCLM (𝕜 := ℂ) (cfc f A) x, y⟫_ℂ := by
  have hsa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℂ) (cfc f A)) :=
    (cfc_predicate f A).map _
  have h := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) (cfc f A)) x y
  rwa [hsa.adjoint_eq] at h

theorem trace_cfc_mul_cfc (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace = ∑ i, ∑ j, ((f (hA.eigenvalues i) * g (hB.eigenvalues j) *
      ‖⟪hB.eigenvectorBasis j, hA.eigenvectorBasis i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← trace_toEuclideanCLM, LinearMap.trace_eq_sum_inner _ hA.eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, map_mul, mul_apply_eq_comp, inner_toEuclideanCLM_cfc,
    toEuclideanCLM_cfc_eigenvectorBasis hA, inner_smul_left, Complex.conj_ofReal,
    ← hB.eigenvectorBasis.sum_inner_mul_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_toEuclideanCLM_cfc, toEuclideanCLM_cfc_eigenvectorBasis hB, inner_smul_left,
    Complex.conj_ofReal, ← inner_conj_symm (hA.eigenvectorBasis i) (hB.eigenvectorBasis j),
    show ∀ a b z : ℂ, a * ((starRingEnd ℂ) z * (b * z)) = a * b * ((starRingEnd ℂ) z * z) from
      fun a b z => by ring, Complex.conj_mul']
  push_cast
  ring

theorem re_trace_cfc_mul_cfc (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace.re = ∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) *
      ‖⟪hB.eigenvectorBasis j, hA.eigenvectorBasis i⟫_ℂ‖ ^ 2 := by
  rw [trace_cfc_mul_cfc hA hB, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _

theorem sum_eigenvalues_eq_one (hA : A.IsHermitian) (htr : A.trace = 1) :
    ∑ i, hA.eigenvalues i = 1 := by
  have h := congrArg Complex.re (hA.trace_eq_sum_eigenvalues)
  rw [htr, Complex.one_re, Complex.re_sum] at h
  simpa using h.symm

theorem sum_norm_inner_sq (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin d) :
    ∑ j, ‖⟪hB.eigenvectorBasis j, hA.eigenvectorBasis i⟫_ℂ‖ ^ 2 = 1 := by
  rw [hB.eigenvectorBasis.sum_sq_norm_inner_right, hA.eigenvectorBasis.orthonormal.1 i, one_pow]

end Eigen

section PowerMean

theorem tendsto_powerMean {ι : Type} [Fintype ι] (w x : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) (hx : ∀ k, 0 < w k → 0 < x k) {M : ℝ}
    (hM : ∀ k, 0 < w k → x k ≤ M) {k₀ : ι} (hk₀ : 0 < w k₀) (hxk₀ : x k₀ = M) :
    Tendsto (fun p : ℝ => (∑ k, w k * x k ^ p) ^ p⁻¹) atTop (𝓝 M) := by
  have hMpos : 0 < M := hxk₀ ▸ hx k₀ hk₀
  have hterm : ∀ p : ℝ, ∀ k, 0 ≤ w k * x k ^ p := fun p k => by
    rcases (hw k).lt_or_eq with h | h
    · exact mul_nonneg h.le (Real.rpow_nonneg (hx k h).le _)
    · rw [← h, zero_mul]
  have hupper : ∀ p : ℝ, 0 < p → (∑ k, w k * x k ^ p) ^ p⁻¹ ≤ M := by
    intro p hp
    have h1 : ∑ k, w k * x k ^ p ≤ ∑ k, w k * M ^ p := Finset.sum_le_sum fun k _ => by
      rcases (hw k).lt_or_eq with h | h
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hx k h).le (hM k h) hp.le) h.le
      · rw [← h, zero_mul, zero_mul]
    have h2 : ∑ k, w k * M ^ p = M ^ p := by
      rw [← Finset.sum_mul, hsum, one_mul]
    calc (∑ k, w k * x k ^ p) ^ p⁻¹ ≤ (M ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => hterm p k) (h1.trans h2.le)
            (inv_nonneg.2 hp.le)
      _ = M := Real.rpow_rpow_inv hMpos.le hp.ne'
  have hlower : ∀ p : ℝ, 0 < p → w k₀ ^ p⁻¹ * M ≤ (∑ k, w k * x k ^ p) ^ p⁻¹ := by
    intro p hp
    have h3 : w k₀ * M ^ p ≤ ∑ k, w k * x k ^ p := by
      rw [← hxk₀]
      exact Finset.single_le_sum (fun k _ => hterm p k) (Finset.mem_univ k₀)
    calc w k₀ ^ p⁻¹ * M = (w k₀ * M ^ p) ^ p⁻¹ := by
          rw [Real.mul_rpow (hw k₀) (Real.rpow_nonneg hMpos.le _),
            Real.rpow_rpow_inv hMpos.le hp.ne']
      _ ≤ (∑ k, w k * x k ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow (mul_nonneg (hw k₀) (Real.rpow_nonneg hMpos.le _)) h3
            (inv_nonneg.2 hp.le)
  have hlim : Tendsto (fun p : ℝ => w k₀ ^ p⁻¹ * M) atTop (𝓝 M) := by
    have h := ((Real.continuousAt_const_rpow hk₀.ne').tendsto).comp tendsto_inv_atTop_zero
    rw [Real.rpow_zero] at h
    have h' := h.mul_const M
    rw [one_mul] at h'
    exact h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun p hp => hlower p hp)
    ((eventually_gt_atTop 0).mono fun p hp => hupper p hp)

end PowerMean

section Limit

variable {d : ℕ} {T S : Matrix (Fin d) (Fin d) ℂ}

theorem rpow_mul_rpow_one_sub {l m a : ℝ} (hl : 0 ≤ l) (hm : 0 < m) (ha : 1 < a) :
    l ^ a * m ^ (1 - a) = l * (l / m) ^ (a - 1) := by
  rcases hl.lt_or_eq with hl | hl
  · rw [Real.div_rpow hl.le hm.le, show 1 - a = -(a - 1) by ring, Real.rpow_neg hm.le,
      Real.rpow_sub_one hl.ne']
    field_simp
  · rw [← hl, Real.zero_rpow (by linarith), zero_mul, zero_mul]

theorem expPetzRenyiDivergence_eq (hT : T.PosSemidef) (hS : S.PosDef) {a : ℝ} (ha : 1 < a) :
    expPetzRenyiDivergence a T S = (∑ k : Fin d × Fin d,
      (hT.1.eigenvalues k.1 * ‖⟪hS.1.eigenvectorBasis k.2, hT.1.eigenvectorBasis k.1⟫_ℂ‖ ^ 2) *
        (hT.1.eigenvalues k.1 / hS.1.eigenvalues k.2) ^ (a - 1)) ^ (a - 1)⁻¹ := by
  rw [expPetzRenyiDivergence, re_trace_cfc_mul_cfc hT.1 hS.1, ← Fintype.sum_prod_type']
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rpow_mul_rpow_one_sub (hT.eigenvalues_nonneg k.1) (hS.eigenvalues_pos k.2) ha]
  ring

theorem tendsto_expPetzRenyiDivergence (hT : T.PosSemidef) (htr : T.trace = 1) (hS : S.PosDef) :
    ∃ M : ℝ, Tendsto (fun a : ℝ => expPetzRenyiDivergence a T S) atTop (𝓝 M) ∧
      (∀ i j, 0 < hT.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 →
        hT.1.eigenvalues i / hS.1.eigenvalues j ≤ M) ∧
      ∃ i j, 0 < hT.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 ∧
        hT.1.eigenvalues i / hS.1.eigenvalues j = M := by
  classical
  set w : Fin d × Fin d → ℝ := fun k =>
    hT.1.eigenvalues k.1 * ‖⟪hS.1.eigenvectorBasis k.2, hT.1.eigenvectorBasis k.1⟫_ℂ‖ ^ 2
    with hwdef
  set x : Fin d × Fin d → ℝ := fun k => hT.1.eigenvalues k.1 / hS.1.eigenvalues k.2 with hxdef
  have hw : ∀ k, 0 ≤ w k := fun k => mul_nonneg (hT.eigenvalues_nonneg _) (sq_nonneg _)
  have hsum : ∑ k, w k = 1 := by
    calc ∑ k, w k = ∑ i, ∑ j, hT.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 := Fintype.sum_prod_type _
      _ = ∑ i, hT.1.eigenvalues i := Finset.sum_congr rfl fun i _ => by
          rw [← Finset.mul_sum, sum_norm_inner_sq hT.1 hS.1, mul_one]
      _ = 1 := sum_eigenvalues_eq_one hT.1 htr
  have hx : ∀ k, 0 < w k → 0 < x k := fun k hk => by
    have hl : 0 < hT.1.eigenvalues k.1 := by
      rcases (hT.eigenvalues_nonneg k.1).lt_or_eq with h | h
      · exact h
      · simp only [hwdef, ← h, zero_mul, lt_self_iff_false] at hk
    exact div_pos hl (hS.eigenvalues_pos k.2)
  have hne : (Finset.univ.filter fun k => 0 < w k).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    have : ∑ k, w k = 0 := Finset.sum_eq_zero fun k hk =>
      le_antisymm (not_lt.1 (hc hk)) (hw k)
    rw [hsum] at this
    exact one_ne_zero this
  set M := (Finset.univ.filter fun k => 0 < w k).sup' hne x with hMdef
  have hM : ∀ k, 0 < w k → x k ≤ M := fun k hk =>
    Finset.le_sup' x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
  obtain ⟨k₀, hk₀mem, hk₀⟩ := Finset.exists_mem_eq_sup' hne x
  have hk₀pos : 0 < w k₀ := (Finset.mem_filter.1 hk₀mem).2
  have hpm := tendsto_powerMean w x hw hsum hx hM hk₀pos hk₀.symm
  have hsub : Tendsto (fun a : ℝ => a - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun c => ⟨c + 1, fun a ha => by linarith⟩
  refine ⟨M, (hpm.comp hsub).congr' ?_, fun i j h => hM (i, j) h, k₀.1, k₀.2, hk₀pos, hk₀.symm⟩
  filter_upwards [eventually_gt_atTop 1] with a ha
  rw [expPetzRenyiDivergence_eq hT hS ha]
  rfl

theorem exists_tendsto_expPetzRenyiDivergence (hT : T.PosSemidef) (htr : T.trace = 1)
    (hS : S.PosDef) :
    ∃ x : ℝ, Tendsto (fun a : ℝ => expPetzRenyiDivergence a T S) atTop (𝓝 x) := by
  obtain ⟨M, hM, -⟩ := tendsto_expPetzRenyiDivergence hT htr hS
  exact ⟨M, hM⟩

end Limit


end B0189

end
