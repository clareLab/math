module

public import B0085.Fidelity
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace B0085

open Matrix Statements
open scoped ComplexOrder Kronecker

section Distance

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem purifiedDistance_eq_of_trace {ρ σ : Matrix ι ι ℂ} (h : ρ.trace.re = 1) :
    purifiedDistance ρ σ = Real.sqrt (1 - fidelity ρ σ ^ 2) := by
  unfold purifiedDistance
  rw [h, sub_self, zero_mul, Real.sqrt_zero, add_zero]

theorem fidelity_sq_ge_of_purifiedDistance_le {ρ σ : Matrix ι ι ℂ} (h1 : ρ.trace.re = 1)
    {ε : ℝ} (h : purifiedDistance ρ σ ≤ ε) : 1 - ε ^ 2 ≤ fidelity ρ σ ^ 2 := by
  rw [purifiedDistance_eq_of_trace h1] at h
  have hs := Real.sqrt_nonneg (1 - fidelity ρ σ ^ 2)
  by_cases hx : 0 ≤ 1 - fidelity ρ σ ^ 2
  · have h2 := Real.sq_sqrt hx
    nlinarith
  · nlinarith [sq_nonneg ε]

theorem purifiedDistance_le_of_fidelity {ρ σ : Matrix ι ι ℂ} (h1 : ρ.trace.re = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (h : 1 - ε ^ 2 ≤ fidelity ρ σ ^ 2) : purifiedDistance ρ σ ≤ ε := by
  rw [purifiedDistance_eq_of_trace h1]
  calc Real.sqrt (1 - fidelity ρ σ ^ 2) ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = ε := Real.sqrt_sq hε

theorem purifiedDistance_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace.re = 1) :
    purifiedDistance ρ ρ = 0 := by
  rw [purifiedDistance_eq_of_trace h1]
  have h := trace_le_fidelity_self hρ
  rw [h1] at h
  exact Real.sqrt_eq_zero'.mpr (by nlinarith)

theorem purifiedDistance_le_one {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    purifiedDistance ρ σ ≤ 1 := by
  unfold purifiedDistance
  have h0 := fidelity_nonneg hρ hσ
  have h1 := Real.sqrt_nonneg ((1 - ρ.trace.re) * (1 - σ.trace.re))
  calc Real.sqrt (1 - (fidelity ρ σ + Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re))) ^ 2)
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 := Real.sqrt_one

theorem trace_ge_of_purifiedDistance_le {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h1 : ρ.trace.re = 1) {ε : ℝ} (h : purifiedDistance ρ σ ≤ ε) :
    1 - ε ^ 2 ≤ σ.trace.re := by
  have a := fidelity_sq_ge_of_purifiedDistance_le h1 h
  have b := fidelity_sq_le hρ hσ
  rw [h1, one_mul] at b
  linarith

theorem purifiedDistance_submatrix (e : κ ≃ ι) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    purifiedDistance (ρ.submatrix e e) (σ.submatrix e e) = purifiedDistance ρ σ := by
  unfold purifiedDistance
  rw [fidelity_submatrix e hρ hσ, trace_submatrix_equiv, trace_submatrix_equiv]

theorem posSemidef_one_sub_of_trace {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace.re = 1) : (1 - ρ).PosSemidef := by
  have hsum : ∑ k, hρ.1.eigenvalues k = 1 := by
    have h := sum_eigenvalues_eq_re_trace hρ.1 (fun x => x)
    rw [cfc_id_eq, h1] at h
    exact h
  have hle : ∀ k, hρ.1.eigenvalues k ≤ 1 := fun k => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ k)
  have e : 1 - ρ = hρ.1.cfc (fun x => 1 - x) := by
    rw [cfc_sub, cfc_const_one, cfc_id_eq]
  rw [e]
  exact posSemidef_cfc _ fun k => sub_nonneg.mpr (hle k)

end Distance

section MinEntropy

variable {E X E' X' : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Fintype E'] [DecidableEq E'] [Fintype X'] [DecidableEq X']

def minEntropyFeasible (M : Matrix (E × X) (E × X) ℂ) : Set ℝ :=
  {l : ℝ | ∃ μ : Matrix E E ℂ, μ.PosSemidef ∧ μ.trace.re ≤ 1 ∧
    (Real.exp (-l) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef}

theorem condMinEntropy_eq (M : Matrix (E × X) (E × X) ℂ) :
    condMinEntropy M = sSup ((fun l : ℝ => (l : EReal)) '' minEntropyFeasible M) :=
  rfl

omit [Fintype E] [DecidableEq E] [Fintype X] in
theorem posSemidef_kronecker_one {μ : Matrix E E ℂ} (hμ : μ.PosSemidef) :
    (μ ⊗ₖ (1 : Matrix X X ℂ)).PosSemidef :=
  hμ.kronecker PosSemidef.one

omit [DecidableEq E] [Fintype X] in
theorem mem_minEntropyFeasible_of_le {M : Matrix (E × X) (E × X) ℂ} {l l' : ℝ}
    (h : l ∈ minEntropyFeasible M) (hl : l' ≤ l) : l' ∈ minEntropyFeasible M := by
  obtain ⟨μ, hμ, htr, hM⟩ := h
  refine ⟨μ, hμ, htr, ?_⟩
  have hc : 0 ≤ Real.exp (-l') - Real.exp (-l) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hl))
  have h2 := ((posSemidef_kronecker_one (X := X) hμ).smul hc).add hM
  convert h2 using 1
  rw [sub_smul]
  abel

theorem le_condMinEntropy {M : Matrix (E × X) (E × X) ℂ} {l : ℝ}
    (h : l ∈ minEntropyFeasible M) : (l : EReal) ≤ condMinEntropy M :=
  le_sSup ⟨l, h, rfl⟩

theorem mem_minEntropyFeasible_of_le_condMinEntropy {M : Matrix (E × X) (E × X) ℂ} {c : ℝ}
    (hc : (c : EReal) ≤ condMinEntropy M) {η : ℝ} (hη : 0 < η) :
    c - η ∈ minEntropyFeasible M := by
  have hlt : ((c - η : ℝ) : EReal) < condMinEntropy M :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hc
  rw [condMinEntropy_eq, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨l, hl, rfl⟩, hlt'⟩ := hlt
  exact mem_minEntropyFeasible_of_le hl (EReal.coe_lt_coe_iff.mp hlt').le

omit [DecidableEq E] in
theorem re_trace_smul_kronecker_sub (c : ℝ) (μ : Matrix E E ℂ) (M : Matrix (E × X) (E × X) ℂ) :
    (c • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).trace.re =
      c * (μ.trace.re * Fintype.card X) - M.trace.re := by
  rw [trace_sub, trace_smul, trace_kronecker, trace_one, Complex.sub_re, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.mul_re]
  simp

theorem condMinEntropy_le_of_trace {M : Matrix (E × X) (E × X) ℂ} {t : ℝ} (ht : 0 < t)
    (htr : t ≤ M.trace.re) :
    condMinEntropy M ≤ ((Real.log ((Fintype.card X : ℝ) / t) : ℝ) : EReal) := by
  rw [condMinEntropy_eq]
  refine sSup_le ?_
  rintro _ ⟨l, ⟨μ, hμ, hμtr, hpos⟩, rfl⟩
  refine EReal.coe_le_coe_iff.mpr ?_
  have h1 := re_trace_nonneg hpos
  rw [re_trace_smul_kronecker_sub] at h1
  have hd : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  have he := Real.exp_pos (-l)
  have h2 : t ≤ Real.exp (-l) * Fintype.card X := by
    nlinarith [mul_nonneg (mul_nonneg he.le hd) (sub_nonneg.mpr hμtr)]
  have h3 : Real.exp l * t ≤ Fintype.card X := by
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos l).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  have hpos' : 0 < (Fintype.card X : ℝ) / t :=
    div_pos (lt_of_lt_of_le (mul_pos (Real.exp_pos l) ht) h3) ht
  rw [Real.le_log_iff_exp_le hpos', le_div_iff₀ ht]
  exact h3

theorem neg_log_card_le_condMinEntropy {ρ : Matrix (E × X) (E × X) ℂ} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace.re = 1) : ((-Real.log (Fintype.card E) : ℝ) : EReal) ≤ condMinEntropy ρ := by
  have hE : 0 < Fintype.card E := by
    rcases Nat.eq_zero_or_pos (Fintype.card E) with h | h
    · have : IsEmpty E := Fintype.card_eq_zero_iff.mp h
      simp [Matrix.trace] at h1
    · exact h
  have hd : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr hE
  apply le_condMinEntropy
  refine ⟨((Fintype.card E : ℝ)⁻¹ : ℝ) • (1 : Matrix E E ℂ), PosSemidef.one.smul
    (inv_nonneg.mpr hd.le), ?_, ?_⟩
  · rw [trace_smul, trace_one, Complex.real_smul, Complex.re_ofReal_mul, Complex.natCast_re,
      inv_mul_cancel₀ hd.ne']
  · rw [neg_neg, Real.exp_log hd, smul_kronecker, one_kronecker_one, smul_smul,
      mul_inv_cancel₀ hd.ne', one_smul]
    exact posSemidef_one_sub_of_trace hρ h1

omit [Fintype E] [DecidableEq E] [Fintype X] [Fintype E'] [DecidableEq E'] [Fintype X'] in
theorem smul_kronecker_sub_submatrix (eE : E' ≃ E) (eX : X' ≃ X) (c : ℝ) (μ : Matrix E E ℂ)
    (M : Matrix (E × X) (E × X) ℂ) :
    (c • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).submatrix (Equiv.prodCongr eE eX)
      (Equiv.prodCongr eE eX) = c • (μ.submatrix eE eE ⊗ₖ (1 : Matrix X' X' ℂ)) -
        M.submatrix (Equiv.prodCongr eE eX) (Equiv.prodCongr eE eX) := by
  ext a b
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq E] [Fintype X] [DecidableEq E'] [Fintype X'] in
theorem minEntropyFeasible_submatrix (eE : E' ≃ E) (eX : X' ≃ X)
    (M : Matrix (E × X) (E × X) ℂ) :
    minEntropyFeasible (M.submatrix (Equiv.prodCongr eE eX) (Equiv.prodCongr eE eX)) =
      minEntropyFeasible M := by
  ext l
  constructor
  · rintro ⟨μ, hμ, htr, hM⟩
    refine ⟨μ.submatrix eE.symm eE.symm, (posSemidef_submatrix_equiv eE.symm).mpr hμ, ?_, ?_⟩
    · rwa [trace_submatrix_equiv]
    · rw [← posSemidef_submatrix_equiv (Equiv.prodCongr eE eX), smul_kronecker_sub_submatrix,
        submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
      exact hM
  · rintro ⟨μ, hμ, htr, hM⟩
    refine ⟨μ.submatrix eE eE, (posSemidef_submatrix_equiv eE).mpr hμ, ?_, ?_⟩
    · rwa [trace_submatrix_equiv]
    · have h := (posSemidef_submatrix_equiv (Equiv.prodCongr eE eX)).mpr hM
      rwa [smul_kronecker_sub_submatrix] at h

theorem condMinEntropy_submatrix (eE : E' ≃ E) (eX : X' ≃ X) (M : Matrix (E × X) (E × X) ℂ) :
    condMinEntropy (M.submatrix (Equiv.prodCongr eE eX) (Equiv.prodCongr eE eX)) =
      condMinEntropy M := by
  rw [condMinEntropy_eq, condMinEntropy_eq, minEntropyFeasible_submatrix]

theorem smoothingBall_submatrix (eE : E' ≃ E) (eX : X' ≃ X) {M M' : Matrix (E × X) (E × X) ℂ}
    (hM : M.PosSemidef) (normalized : Bool) (ε : ℝ) :
    SmoothingBall normalized ε M M' ↔ SmoothingBall normalized ε
      (M.submatrix (Equiv.prodCongr eE eX) (Equiv.prodCongr eE eX))
      (M'.submatrix (Equiv.prodCongr eE eX) (Equiv.prodCongr eE eX)) := by
  unfold SmoothingBall
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(posSemidef_submatrix_equiv _).mpr h1, ?_, ?_⟩
    · rwa [trace_submatrix_equiv]
    · rwa [purifiedDistance_submatrix _ hM h1]
  · rintro ⟨h1, h2, h3⟩
    have h1' := (posSemidef_submatrix_equiv _).mp h1
    refine ⟨h1', ?_, ?_⟩
    · rwa [trace_submatrix_equiv] at h2
    · rwa [purifiedDistance_submatrix _ hM h1'] at h3

theorem smoothMinEntropy_submatrix (eE : E' ≃ E) (eX : X' ≃ X) {M : Matrix (E × X) (E × X) ℂ}
    (hM : M.PosSemidef) (normalized : Bool) (ε : ℝ) :
    smoothMinEntropy normalized ε
      (M.submatrix (Equiv.prodCongr eE eX) (Equiv.prodCongr eE eX)) =
      smoothMinEntropy normalized ε M := by
  unfold smoothMinEntropy
  congr 1
  ext h
  constructor
  · rintro ⟨M', hM', rfl⟩
    set N := M'.submatrix (Equiv.prodCongr eE eX).symm (Equiv.prodCongr eE eX).symm
    have hN : N.submatrix (Equiv.prodCongr eE eX) (Equiv.prodCongr eE eX) = M' := by
      rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    refine ⟨N, (smoothingBall_submatrix eE eX hM normalized ε).mpr (by rwa [hN]), ?_⟩
    rw [← condMinEntropy_submatrix eE eX N, hN]
  · rintro ⟨M', hM', rfl⟩
    exact ⟨_, (smoothingBall_submatrix eE eX hM normalized ε).mp hM',
      (condMinEntropy_submatrix eE eX M').symm⟩

theorem smoothMinEntropy_le {ρ : Matrix (E × X) (E × X) ℂ} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace.re = 1) (normalized : Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    smoothMinEntropy normalized ε ρ ≤
      ((Real.log ((Fintype.card X : ℝ) / (1 - ε ^ 2)) : ℝ) : EReal) := by
  refine sSup_le ?_
  rintro _ ⟨M', ⟨hM', -, hP⟩, rfl⟩
  exact condMinEntropy_le_of_trace (by nlinarith) (trace_ge_of_purifiedDistance_le hρ hM' h1 hP)

theorem condMinEntropy_le_smoothMinEntropy {ρ : Matrix (E × X) (E × X) ℂ} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace.re = 1) (normalized : Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    condMinEntropy ρ ≤ smoothMinEntropy normalized ε ρ :=
  le_sSup ⟨ρ, ⟨hρ, by cases normalized <;> simp [h1],
    by rw [purifiedDistance_self hρ h1]; exact hε⟩, rfl⟩

end MinEntropy

end B0085
