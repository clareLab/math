module

public import B0189.Petz.KroneckerInequality
public import B0189.Petz.Monotone
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder

section Support

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eigenvectorProjection_mul_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    eigenvectorProjection hA i * A = hA.eigenvalues i • eigenvectorProjection hA i := by
  have h := mul_sum_smul_of_resolution _ hA.eigenvalues (eigenvectorProjection_mul hA) i
  rwa [sum_smul_eigenvectorProjection hA] at h

theorem cfc_mul_eq_zero {B C : Matrix ι ι ℂ} (hB : B.IsHermitian) (h : B * C = 0) {f : ℝ → ℝ}
    (hf : f 0 = 0) : cfc f B * C = 0 := by
  rw [cfc_eq_sum_eigenvectorProjection hB, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases eq_or_ne (hB.eigenvalues i) 0 with h0 | h0
  · rw [h0, hf, zero_smul, zero_mul]
  · have hP : eigenvectorProjection hB i =
        (hB.eigenvalues i)⁻¹ • (eigenvectorProjection hB i * B) := by
      rw [eigenvectorProjection_mul_eq, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [Matrix.smul_mul, hP, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_zero, smul_zero,
      smul_zero]

theorem mul_cfc_eq_zero {B C : Matrix ι ι ℂ} (hB : B.IsHermitian) (h : C * B = 0) {f : ℝ → ℝ}
    (hf : f 0 = 0) : C * cfc f B = 0 := by
  have h1 : B * Cᴴ = 0 := by
    rw [← hB.eq, ← conjTranspose_mul, h, conjTranspose_zero]
  have h2 := cfc_mul_eq_zero hB h1 hf
  have h3 : (cfc f B)ᴴ = cfc f B := cfc_predicate f B
  rw [← conjTranspose_conjTranspose C, ← h3, ← conjTranspose_mul, h2, conjTranspose_zero]

theorem cfc_mul_cfc_eq_zero {B C : Matrix ι ι ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian)
    (h : B * C = 0) {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0) : cfc f B * cfc g C = 0 :=
  mul_cfc_eq_zero hC (cfc_mul_eq_zero hB h hf) hg

theorem posDef_sum_smul_of_resolution {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix ι ι ℂ) (μ : κ → ℝ) (hP : ∀ k l, P k * P l = if k = l then P k else 0)
    (hsum : ∑ k, P k = 1) (hPh : ∀ k, IsSelfAdjoint (P k)) (hμ : ∀ k, 0 < μ k) :
    (∑ k, μ k • P k).PosDef := by
  have hpsd := posSemidef_sum_smul (fun k => posSemidef_of_isSelfAdjoint_of_idempotent (hPh k)
    (by rw [hP, ite_eq_left rfl])) (fun k => (hμ k).le)
  refine hpsd.posDef_iff_isUnit.2 ?_
  have h : (∑ k, μ k • P k) * (∑ k, (μ k)⁻¹ • P k) = 1 := by
    rw [sum_smul_mul_sum_smul_of_resolution _ _ _ hP]
    simp only [mul_inv_cancel₀ (hμ _).ne', one_smul, hsum]
  exact ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, rfl⟩

theorem posDef_cfc {T : Matrix ι ι ℂ} (hT : T.PosDef) {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) :
    (cfc f T).PosDef := by
  rw [cfc_eq_sum_eigenvectorProjection hT.1]
  exact posDef_sum_smul_of_resolution _ _ (eigenvectorProjection_mul hT.1)
    (sum_eigenvectorProjection hT.1) (isSelfAdjoint_eigenvectorProjection hT.1)
    fun k => hf _ (hT.eigenvalues_pos k)

theorem re_trace_pos_of_posDef [Nonempty ι] {T : Matrix ι ι ℂ} (hT : T.PosDef) :
    0 < T.trace.re := by
  have h := trace_cfc_eq_sum hT.1 (fun x => x)
  rw [cfc_id' ℝ T (show IsSelfAdjoint T from hT.1)] at h
  rw [h, Complex.re_sum]
  exact Finset.sum_pos (fun i _ => by simpa using hT.eigenvalues_pos i) Finset.univ_nonempty

end Support

section Contraction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem posSemidef_one_sub_mul_conjTranspose {X : Matrix ι ι ℂ}
    (h : (1 - Xᴴ * X).PosSemidef) : (1 - X * Xᴴ).PosSemidef := by
  have h1 : Xᴴ * X ≤ 1 := h
  have h0 : (0 : Matrix ι ι ℂ) ≤ Xᴴ * X := (posSemidef_conjTranspose_mul_self X).nonneg
  have h0' : (0 : Matrix ι ι ℂ) ≤ X * Xᴴ := (posSemidef_self_mul_conjTranspose X).nonneg
  have h2 := (CStarAlgebra.norm_le_one_iff_of_nonneg (Xᴴ * X) h0).2 h1
  rw [show Xᴴ * X = star X * X from rfl, CStarRing.norm_star_mul_self] at h2
  have h3 : ‖X * Xᴴ‖ ≤ 1 := by
    rw [show X * Xᴴ = X * star X from rfl, CStarRing.norm_self_mul_star]
    exact h2
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg (X * Xᴴ) h0').1 h3

theorem rpow_mul_rpow_of_nonneg {m x y : ℝ} (hm : 0 ≤ m) (hxy : x + y ≠ 0) :
    m ^ x * m ^ y = m ^ (x + y) :=
  (Real.rpow_add' hm hxy).symm

theorem re_trace_rpow_succ_mul_inv_le {B T : Matrix ι ι ℂ} (hB : B.PosSemidef) (hT : T.PosDef)
    (hBT : (T - B).PosSemidef) {q : ℝ} (hq : 0 < q) :
    (cfc (fun r : ℝ => r ^ (q + 1)) B * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T).trace.re ≤
      (cfc (fun r : ℝ => r ^ q) B).trace.re := by
  set R := cfc (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T with hRdef
  have hRh : Rᴴ = R := cfc_predicate (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) T
  have hRR : R * R = cfc (fun r : ℝ => r ^ (-1 : ℝ)) T := by
    rw [hRdef, cfc_mul_cfc_eq hT.1, cfc_eq_sum_eigenvectorProjection hT.1,
      cfc_eq_sum_eigenvectorProjection hT.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rpow_mul_rpow_of_nonneg (hT.eigenvalues_pos k).le (by norm_num)]
    norm_num
  have hRTR : R * T * R = 1 := by
    have hT' : T = cfc (fun r : ℝ => r) T := (cfc_id' ℝ T (show IsSelfAdjoint T from hT.1)).symm
    conv_lhs => rw [hT']
    rw [hRdef, cfc_mul_cfc_eq hT.1, cfc_mul_cfc_eq hT.1, cfc_eq_sum_eigenvectorProjection hT.1,
      ← sum_eigenvectorProjection hT.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hT.eigenvalues_pos k
    rw [show hT.1.eigenvalues k ^ (-(1 / 2) : ℝ) * hT.1.eigenvalues k *
        hT.1.eigenvalues k ^ (-(1 / 2) : ℝ) = 1 by
      rw [mul_comm, ← mul_assoc, rpow_mul_rpow_of_nonneg hk.le (by norm_num)]
      norm_num
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ hk.ne', one_smul]
  set sB := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) B with hsBdef
  have hsBh : sBᴴ = sB := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) B
  have hsBB : sB * sB = B := cfc_rpow_half_mul_self hB
  have h1 : (1 - (sB * R)ᴴ * (sB * R)).PosSemidef := by
    have h := hBT.conjTranspose_mul_mul_same R
    rw [hRh, Matrix.mul_sub, Matrix.sub_mul, hRTR] at h
    rwa [conjTranspose_mul, hRh, hsBh,
      show R * sB * (sB * R) = R * (sB * sB) * R by simp only [Matrix.mul_assoc], hsBB]
  have h2 := posSemidef_one_sub_mul_conjTranspose h1
  rw [conjTranspose_mul, hRh, hsBh,
    show sB * R * (R * sB) = sB * (R * R) * sB by simp only [Matrix.mul_assoc], hRR] at h2
  set Bq := cfc (fun r : ℝ => r ^ (q / 2)) B with hBqdef
  have hBqh : Bqᴴ = Bq := cfc_predicate (fun r : ℝ => r ^ (q / 2)) B
  have h3 := h2.conjTranspose_mul_mul_same Bq
  rw [hBqh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at h3
  have h4 := re_trace_nonneg h3
  rw [trace_sub, Complex.sub_re, sub_nonneg] at h4
  have e1 : Bq * Bq = cfc (fun r : ℝ => r ^ q) B := by
    rw [hBqdef, cfc_mul_cfc_eq hB.1, cfc_eq_sum_eigenvectorProjection hB.1,
      cfc_eq_sum_eigenvectorProjection hB.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rpow_mul_rpow_of_nonneg (hB.eigenvalues_nonneg k) (by positivity)]
    norm_num
  have e2 : (Bq * (sB * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * sB) * Bq).trace =
      (cfc (fun r : ℝ => r ^ (q + 1)) B * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T).trace := by
    rw [show Bq * (sB * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * sB) * Bq =
        (Bq * sB * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T) * (sB * Bq) by
          simp only [Matrix.mul_assoc], trace_mul_comm,
      show sB * Bq * (Bq * sB * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T) =
        (sB * Bq * Bq * sB) * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T by
          simp only [Matrix.mul_assoc]]
    congr 2
    rw [hsBdef, hBqdef, cfc_mul_cfc_eq hB.1, cfc_mul_cfc_eq hB.1, cfc_mul_cfc_eq hB.1,
      cfc_eq_sum_eigenvectorProjection hB.1, cfc_eq_sum_eigenvectorProjection hB.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hB.eigenvalues_nonneg k
    rw [rpow_mul_rpow_of_nonneg hk (by positivity), rpow_mul_rpow_of_nonneg hk (by positivity),
      rpow_mul_rpow_of_nonneg hk (by positivity)]
    congr 2
    ring
  rw [← e2, ← e1]
  exact h4

end Contraction

section Values

variable {ι : Type}

def powerTraceValues (q : ℝ) (R : ι → ι → Prop) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ (d : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) (B : ι → Matrix (Fin d) (Fin d) ℂ),
    0 < d ∧ T.PosDef ∧ (∀ v, (B v).PosSemidef ∧ (T - B v).PosSemidef) ∧
    (∀ v w, ¬ R v w → B v * B w = 0) ∧
    ∀ v, (cfc (fun r : ℝ => r ^ q) T).trace.re ≤ c * (cfc (fun r : ℝ => r ^ q) (B v)).trace.re}

theorem powerTraceValues_nonneg {q : ℝ} {R : ι → ι → Prop} {c : ℝ}
    (hc : c ∈ powerTraceValues q R) : 0 ≤ c := hc.1

theorem powerTraceValues_bddBelow (q : ℝ) (R : ι → ι → Prop) :
    BddBelow (powerTraceValues q R) := ⟨0, fun _ hc => hc.1⟩

end Values

section Reindex

variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

theorem cfc_reindex (e : κ ≃ μ) {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f (reindex e e M) = reindex e e (cfc f M) := by
  set φ := reindexAlgEquiv ℝ ℂ e with hφ
  have hφa : ∀ N, φ N = reindex e e N := fun N => by rw [hφ, coe_reindexAlgEquiv]
  have hR : ∀ i j, φ (eigenvectorProjection hM i) * φ (eigenvectorProjection hM j) =
      if i = j then φ (eigenvectorProjection hM i) else 0 := fun i j => by
    rw [← map_mul, eigenvectorProjection_mul]
    split_ifs <;> simp
  have hRs : ∑ i, φ (eigenvectorProjection hM i) = 1 := by
    rw [← map_sum, sum_eigenvectorProjection, map_one]
  have hRh : ∀ i, IsSelfAdjoint (φ (eigenvectorProjection hM i)) := fun i => by
    show (φ _)ᴴ = _
    rw [hφa, conjTranspose_reindex,
      show (eigenvectorProjection hM i)ᴴ = _ from isSelfAdjoint_eigenvectorProjection hM i]
  have hMe : reindex e e M = ∑ i, hM.eigenvalues i • φ (eigenvectorProjection hM i) := by
    rw [← hφa]
    conv_lhs => rw [← sum_smul_eigenvectorProjection hM]
    rw [map_sum]
    simp only [map_smul]
  rw [hMe, cfc_sum_smul_of_resolution _ _ hR hRs (isSelfAdjoint_sum_smul hRh _),
    cfc_eq_sum_eigenvectorProjection hM, ← hφa, map_sum]
  simp only [map_smul]

omit [DecidableEq κ] [DecidableEq μ] in
theorem trace_reindex (e : κ ≃ μ) (M : Matrix κ κ ℂ) : (reindex e e M).trace = M.trace := by
  simp only [trace, diag_apply, reindex_apply, submatrix_apply]
  exact e.symm.sum_comp (fun j => M j j)

theorem posDef_reindex (e : κ ≃ μ) {M : Matrix κ κ ℂ} (hM : M.PosDef) :
    (reindex e e M).PosDef := by
  have hpsd : (reindex e e M).PosSemidef := by
    rw [reindex_apply]
    exact (posSemidef_submatrix_equiv e.symm).2 hM.posSemidef
  refine hpsd.posDef_iff_isUnit.2 ?_
  have h := hM.isUnit.map (reindexAlgEquiv ℝ ℂ e)
  rwa [coe_reindexAlgEquiv] at h

end Reindex

section Transport

variable {ι : Type}

theorem mem_powerTraceValues_of_witness {q : ℝ} {R : ι → ι → Prop} {c : ℝ} (hc : 0 ≤ c)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (T : Matrix κ κ ℂ)
    (B : ι → Matrix κ κ ℂ) (hT : T.PosDef) (hB : ∀ v, (B v).PosSemidef ∧ (T - B v).PosSemidef)
    (hR : ∀ v w, ¬ R v w → B v * B w = 0)
    (hcB : ∀ v, (cfc (fun r : ℝ => r ^ q) T).trace.re ≤
      c * (cfc (fun r : ℝ => r ^ q) (B v)).trace.re) :
    c ∈ powerTraceValues q R := by
  set e := Fintype.equivFin κ
  refine ⟨hc, Fintype.card κ, reindex e e T, fun v => reindex e e (B v), Fintype.card_pos,
    posDef_reindex e hT, fun v => ⟨?_, ?_⟩, fun v w h => ?_, fun v => ?_⟩
  · dsimp only
    rw [reindex_apply]
    exact (posSemidef_submatrix_equiv e.symm).2 (hB v).1
  · show (reindex e e (T - B v)).PosSemidef
    rw [reindex_apply]
    exact (posSemidef_submatrix_equiv e.symm).2 (hB v).2
  · dsimp only
    rw [← coe_reindexAlgEquiv ℝ ℂ e, ← map_mul, hR v w h, map_zero]
  · dsimp only
    rw [cfc_reindex e hT.1, cfc_reindex e (hB v).1.1, trace_reindex, trace_reindex]
    exact hcB v

end Transport

section Direction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cfc_rpow_smul_cfc_rpow {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (q p : ℝ) : cfc (fun r : ℝ => r ^ p) (s • cfc (fun r : ℝ => r ^ q) B) =
      s ^ p • cfc (fun r : ℝ => r ^ (q * p)) B := by
  rw [cfc_eq_of_eq_sum_smul hB.1 (fun k => s * hB.1.eigenvalues k ^ q) (by
      rw [cfc_eq_sum_eigenvectorProjection hB.1, Finset.smul_sum]
      simp only [smul_smul]), cfc_eq_sum_eigenvectorProjection hB.1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, Real.mul_rpow hs (Real.rpow_nonneg (hB.eigenvalues_nonneg k) q),
    ← Real.rpow_mul (hB.eigenvalues_nonneg k)]

theorem smul_cfc_eq_cfc (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (s : ℝ) (f : ℝ → ℝ) :
    s • cfc f M = cfc (fun r => s * f r) M := by
  rw [cfc_eq_sum_eigenvectorProjection hM, cfc_eq_sum_eigenvectorProjection hM, Finset.smul_sum]
  simp only [smul_smul]

theorem div_rpow_identity {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (a : ℝ) :
    β⁻¹ ^ a * t⁻¹ ^ (1 - a) * β = (t / β) ^ (a - 1) := by
  rw [Real.div_rpow ht.le hβ.le, Real.inv_rpow hβ.le, Real.inv_rpow ht.le,
    show (1 : ℝ) - a = -(a - 1) by ring, Real.rpow_neg ht.le, inv_inv, Real.rpow_sub_one hβ.ne']
  field_simp

end Direction

theorem powerTraceValues_subset_radiusValues {a : ℝ} (ha : 1 < a) (G : Graph) :
    powerTraceValues (a - 1)⁻¹ G.rel ⊆ radiusValues a G := by
  rintro c ⟨hc, d, T, B, hd, hT, hB, hR, hcB⟩
  have hq0 : 0 < (a - 1)⁻¹ := inv_pos.2 (by linarith)
  have hqa : (a - 1)⁻¹ * a = (a - 1)⁻¹ + 1 := by
    field_simp [show a - 1 ≠ 0 by linarith]
    ring
  have hq1a : (a - 1)⁻¹ * (1 - a) = -1 := by
    field_simp [show a - 1 ≠ 0 by linarith]
    ring
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set q := (a - 1)⁻¹ with hqdef
  have hTq : (cfc (fun r : ℝ => r ^ q) T).PosDef :=
    posDef_cfc hT fun x hx => Real.rpow_pos_of_pos hx q
  set t := (cfc (fun r : ℝ => r ^ q) T).trace.re with htdef
  have ht : 0 < t := re_trace_pos_of_posDef hTq
  have hBq : ∀ v, (cfc (fun r : ℝ => r ^ q) (B v)).PosSemidef := fun v =>
    posSemidef_cfc (hB v).1.1 fun k => Real.rpow_nonneg ((hB v).1.eigenvalues_nonneg k) q
  have hβ : ∀ v, 0 < (cfc (fun r : ℝ => r ^ q) (B v)).trace.re := fun v => by
    have h0 := re_trace_nonneg (hBq v)
    refine lt_of_le_of_ne h0 fun h => ?_
    have h1 := hcB v
    rw [← h, mul_zero] at h1
    linarith
  set β : Fin G.n → ℝ := fun v => (cfc (fun r : ℝ => r ^ q) (B v)).trace.re with hβdef
  have htrT : (cfc (fun r : ℝ => r ^ q) T).trace = (t : ℂ) :=
    trace_eq_re_of_isSelfAdjoint (cfc_predicate _ _)
  have htrB : ∀ v, (cfc (fun r : ℝ => r ^ q) (B v)).trace = (β v : ℂ) := fun v =>
    trace_eq_re_of_isSelfAdjoint (cfc_predicate _ _)
  refine ⟨hc, d, t⁻¹ • cfc (fun r : ℝ => r ^ q) T,
    fun v => (β v)⁻¹ • cfc (fun r : ℝ => r ^ q) (B v), ?_, ?_, fun v => ⟨?_, ?_⟩,
    fun v w h => ?_, fun v => ?_⟩
  · rw [smul_cfc_eq_cfc T hT.1]
    exact posDef_cfc hT fun x hx => mul_pos (inv_pos.2 ht) (Real.rpow_pos_of_pos hx q)
  · rw [trace_smul, htrT, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one]
  · dsimp only
    rw [smul_cfc_eq_cfc (B v) (hB v).1.1]
    exact posSemidef_cfc (hB v).1.1 fun k =>
      mul_nonneg (inv_nonneg.2 (hβ v).le) (Real.rpow_nonneg ((hB v).1.eigenvalues_nonneg k) q)
  · dsimp only
    rw [trace_smul, htrB, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hβ v).ne',
      Complex.ofReal_one]
  · dsimp only
    rw [Matrix.smul_mul, Matrix.mul_smul,
      cfc_mul_cfc_eq_zero (f := fun r : ℝ => r ^ q) (g := fun r : ℝ => r ^ q) (hB v).1.1
        (hB w).1.1 (hR v w h) (Real.zero_rpow hq0.ne')
        (Real.zero_rpow hq0.ne'), smul_zero, smul_zero]
  · dsimp only
    rw [expPetzRenyiDivergence, cfc_rpow_smul_cfc_rpow (hB v).1 (inv_nonneg.2 (hβ v).le),
      cfc_rpow_smul_cfc_rpow hT.posSemidef (inv_nonneg.2 ht.le), hqa, hq1a, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
    have hkey := re_trace_rpow_succ_mul_inv_le (hB v).1 hT (hB v).2 hq0
    have hx0 : 0 ≤ (cfc (fun r : ℝ => r ^ (q + 1)) (B v) *
        cfc (fun r : ℝ => r ^ (-1 : ℝ)) T).trace.re :=
      re_trace_mul_nonneg (posSemidef_cfc (hB v).1.1 fun k =>
        Real.rpow_nonneg ((hB v).1.eigenvalues_nonneg k) _)
        (posSemidef_cfc hT.1 fun k => Real.rpow_nonneg (hT.eigenvalues_pos k).le _)
    have hcoef : 0 ≤ (β v)⁻¹ ^ a * t⁻¹ ^ (1 - a) :=
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 (hβ v).le) _)
        (Real.rpow_nonneg (inv_nonneg.2 ht.le) _)
    calc ((β v)⁻¹ ^ a * t⁻¹ ^ (1 - a) * (cfc (fun r : ℝ => r ^ (q + 1)) (B v) *
          cfc (fun r : ℝ => r ^ (-1 : ℝ)) T).trace.re) ^ q
        ≤ ((β v)⁻¹ ^ a * t⁻¹ ^ (1 - a) * β v) ^ q :=
          Real.rpow_le_rpow (mul_nonneg hcoef hx0) (mul_le_mul_of_nonneg_left hkey hcoef)
            hq0.le
      _ = t / β v := by
          rw [div_rpow_identity (hβ v) ht, hqdef,
            Real.rpow_rpow_inv (div_nonneg ht.le (hβ v).le) (by linarith)]
      _ ≤ c := by
          rw [div_le_iff₀ (hβ v)]
          exact hcB v

end B0189

end
