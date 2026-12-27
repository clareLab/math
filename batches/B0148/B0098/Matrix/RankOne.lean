module

public import B0098.Matrix.Conjugation
public import B0098.Matrix.Lift

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
theorem trace_vecMulVec_star (ψ : ι → ℂ) : (vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ := by
  show ∑ i, ψ i * star (ψ i) = ∑ i, star (ψ i) * ψ i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq ι] in
theorem subnormalised_vecMulVec {ψ : ι → ℂ} (hψ : (star ψ ⬝ᵥ ψ).re ≤ 1) :
    Subnormalised (vecMulVec ψ (star ψ)) :=
  ⟨posSemidef_vecMulVec_self_star ψ, by rw [trace_vecMulVec_star]; exact hψ⟩

omit [DecidableEq ι] [Fintype κ] in
theorem mul_vecMulVec_mul (N : Matrix κ ι ℂ) (ψ : ι → ℂ) :
    N * vecMulVec ψ (star ψ) * Nᴴ = vecMulVec (N *ᵥ ψ) (star (N *ᵥ ψ)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem fidelity_sq_le_of_unit {ψ : ι → ℂ} (hψ : (star ψ ⬝ᵥ ψ).re = 1) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) :
    fidelity (vecMulVec ψ (star ψ)) σ ^ 2 ≤ (star ψ ⬝ᵥ (σ *ᵥ ψ)).re := by
  have hA : (Matrix.of fun i (_ : Unit) => ψ i) * (Matrix.of fun i (_ : Unit) => ψ i)ᴴ =
      vecMulVec ψ (star ψ) := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply]
  obtain ⟨σ', -, hσ'2, hσ'3⟩ := exists_lift (Matrix.of fun i (_ : Unit) => ψ i) hσ ()
  have hτ := posSemidef_self_mul_conjTranspose (Matrix.of fun i (_ : Unit) => ψ i)
  have htr : ((Matrix.of fun i (_ : Unit) => ψ i) *
      (Matrix.of fun i (_ : Unit) => ψ i)ᴴ).trace.re = 1 := by
    rw [hA, trace_vecMulVec_star]
    exact hψ
  have hfid : fidelity ((Matrix.of fun i (_ : Unit) => ψ i) *
      (Matrix.of fun i (_ : Unit) => ψ i)ᴴ) σ =
      traceNorm (hτ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) := by
    rw [fidelity_eq hτ hσ, htr, sub_self, zero_mul, Real.sqrt_zero, add_zero]
  have hov : (star (fun p : ι × Unit => (Matrix.of fun i (_ : Unit) => ψ i) p.1 p.2) ⬝ᵥ
      (σ' *ᵥ fun p => (Matrix.of fun i (_ : Unit) => ψ i) p.1 p.2)).re =
      (star ψ ⬝ᵥ (σ *ᵥ ψ)).re := by
    rw [← hσ'2]
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_unique, Pi.star_apply,
      of_apply]
  rw [← hA, hfid]
  exact hσ'3.trans hov.le

def columnMatrix (ψ : ι → ℂ) : Matrix ι Unit ℂ := Matrix.of fun i _ => ψ i

omit [Fintype ι] [DecidableEq ι] in
theorem columnMatrix_mul_conjTranspose (ψ : ι → ℂ) :
    columnMatrix ψ * (columnMatrix ψ)ᴴ = vecMulVec ψ (star ψ) := by
  ext i j
  simp [columnMatrix, Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply]

omit [DecidableEq ι] in
theorem conjTranspose_columnMatrix_mul_mul_apply (ψ : ι → ℂ) (M : Matrix ι ι ℂ) :
    ((columnMatrix ψ)ᴴ * M * columnMatrix ψ) () () = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  simp only [Matrix.mul_apply, columnMatrix, of_apply, conjTranspose_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem unit_matrix_eq (A : Matrix Unit Unit ℂ) : A = A () () • (1 : Matrix Unit Unit ℂ) := by
  ext u v
  simp

theorem trace_unit (A : Matrix Unit Unit ℂ) : A.trace = A () () := by
  simp [Matrix.trace]

omit [DecidableEq ι] in
theorem conjTranspose_columnMatrix_mul_self {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (columnMatrix ψ)ᴴ * columnMatrix ψ = 1 := by
  classical
  have h := conjTranspose_columnMatrix_mul_mul_apply ψ 1
  rw [Matrix.mul_one, one_mulVec, hψ] at h
  rw [unit_matrix_eq ((columnMatrix ψ)ᴴ * columnMatrix ψ), h, one_smul]

theorem sqrt_eq_self_of_mul_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h : ρ * ρ = ρ) :
    hρ.1.cfc Real.sqrt = ρ := by
  have p1 : (hρ.1.cfc (fun x => x * x - x)).PosSemidef := by
    rw [cfc_sub, ← cfc_mul_cfc, cfc_id_eq, h, sub_self]
    exact PosSemidef.zero
  have p2 : (hρ.1.cfc (fun x => x - x * x)).PosSemidef := by
    rw [cfc_sub, ← cfc_mul_cfc, cfc_id_eq, h, sub_self]
    exact PosSemidef.zero
  calc hρ.1.cfc Real.sqrt = hρ.1.cfc (fun x => x) := cfc_congr_eigenvalues hρ.1 fun k => by
        have a1 : 0 ≤ hρ.1.eigenvalues k * hρ.1.eigenvalues k - hρ.1.eigenvalues k :=
          nonneg_of_posSemidef_cfc hρ.1 p1 k
        have a2 : 0 ≤ hρ.1.eigenvalues k - hρ.1.eigenvalues k * hρ.1.eigenvalues k :=
          nonneg_of_posSemidef_cfc hρ.1 p2 k
        have hk : hρ.1.eigenvalues k = 0 ∨ hρ.1.eigenvalues k = 1 := by
          have h0 : hρ.1.eigenvalues k * (hρ.1.eigenvalues k - 1) = 0 := by nlinarith
          rcases mul_eq_zero.mp h0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (by linarith)
        rcases hk with hk | hk <;> simp [hk]
    _ = ρ := cfc_id_eq hρ.1

theorem rank_one_fidelity : RankOneFidelity := by
  intro ι _ _ ψ hψ
  have hV := conjTranspose_columnMatrix_mul_self hψ
  have hVV := columnMatrix_mul_conjTranspose ψ
  have hρ : (vecMulVec ψ (star ψ)).PosSemidef := posSemidef_vecMulVec_self_star ψ
  have hρtr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec_star, hψ]
  have hψre : (star ψ ⬝ᵥ ψ).re = 1 := by rw [hψ, Complex.one_re]
  have hρsub : Subnormalised (vecMulVec ψ (star ψ)) := subnormalised_vecMulVec hψre.le
  have hρρ : vecMulVec ψ (star ψ) * vecMulVec ψ (star ψ) = vecMulVec ψ (star ψ) := by
    rw [← hVV, show columnMatrix ψ * (columnMatrix ψ)ᴴ * (columnMatrix ψ * (columnMatrix ψ)ᴴ) =
      columnMatrix ψ * ((columnMatrix ψ)ᴴ * columnMatrix ψ) * (columnMatrix ψ)ᴴ by
        simp only [Matrix.mul_assoc], hV, Matrix.mul_one]
  have hρ1 : (1 - vecMulVec ψ (star ψ)).PosSemidef := by
    have h0 : (1 - (columnMatrix ψ)ᴴ * columnMatrix ψ).PosSemidef := by
      rw [hV, sub_self]
      exact PosSemidef.zero
    rw [← hVV]
    exact posSemidef_one_sub_mul_conjTranspose_of_contraction h0
  have hsq := sqrt_eq_self_of_mul_self hρ hρρ
  have hL : (1 - (columnMatrix ψ)ᴴᴴ * (columnMatrix ψ)ᴴ).PosSemidef := by
    rw [conjTranspose_conjTranspose, hVV]
    exact hρ1
  have hM' : (1 - columnMatrix ψ * (columnMatrix ψ)ᴴ).PosSemidef := by
    rw [hVV]
    exact hρ1
  refine ⟨fun σ hσ => ?_, fun Ψ hΨ => ?_⟩
  · have hFeq : fidelity (vecMulVec ψ (star ψ)) σ =
        traceNorm (vecMulVec ψ (star ψ) * hσ.1.1.cfc Real.sqrt) := by
      rw [fidelity_eq hρ hσ.1, hsq, hρtr, Complex.one_re, sub_self, zero_mul, Real.sqrt_zero,
        add_zero]
    have hle := fidelity_sq_le_of_unit hψre hσ.1
    have hF0 := fidelity_nonneg (vecMulVec ψ (star ψ)) σ
    have hF1 := fidelity_le_one hρsub hσ
    have hO0 : 0 ≤ (star ψ ⬝ᵥ (σ *ᵥ ψ)).re := (sq_nonneg _).trans hle
    have hoim : (star ψ ⬝ᵥ (σ *ᵥ ψ)).im = 0 :=
      ((Complex.le_def.mp (hσ.1.dotProduct_mulVec_nonneg ψ)).2).symm
    have ho : star ψ ⬝ᵥ (σ *ᵥ ψ) = (((star ψ ⬝ᵥ (σ *ᵥ ψ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hoim])
    have hge : (star ψ ⬝ᵥ (σ *ᵥ ψ)).re ≤ fidelity (vecMulVec ψ (star ψ)) σ ^ 2 := by
      rcases hO0.eq_or_lt with h0 | h0
      · rw [← h0]
        exact sq_nonneg _
      generalize hOdef : (star ψ ⬝ᵥ (σ *ᵥ ψ)).re = O at h0 ho hle ⊢
      have hS2 := cfc_sqrt_mul_self hσ.1
      have hSh := conjTranspose_cfc hσ.1.1 Real.sqrt
      have hVσV := conjTranspose_columnMatrix_mul_mul_apply ψ σ
      rw [hFeq]
      generalize hσ.1.1.cfc Real.sqrt = S at hS2 hSh ⊢
      have hr : 0 < Real.sqrt O := Real.sqrt_pos.mpr h0
      have hrr : Real.sqrt O * Real.sqrt O = O := Real.mul_self_sqrt h0.le
      set c : ℂ := (((Real.sqrt O)⁻¹ : ℝ) : ℂ) with hc
      have hcs : star c = c := Complex.conj_ofReal _
      have hσV : (columnMatrix ψ)ᴴ * σ * columnMatrix ψ = (O : ℂ) • 1 := by
        rw [unit_matrix_eq ((columnMatrix ψ)ᴴ * σ * columnMatrix ψ), hVσV, ho]
      have hMM : (1 - (c • (S * columnMatrix ψ))ᴴ * (c • (S * columnMatrix ψ))).PosSemidef := by
        have e : (c • (S * columnMatrix ψ))ᴴ * (c • (S * columnMatrix ψ)) = 1 := by
          rw [conjTranspose_smul, hcs, conjTranspose_mul, hSh, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, show (columnMatrix ψ)ᴴ * S * (S * columnMatrix ψ) =
              (columnMatrix ψ)ᴴ * (S * S) * columnMatrix ψ by simp only [Matrix.mul_assoc],
            hS2, hσV, smul_smul]
          have hcO : c * c * (O : ℂ) = 1 := by
            have hreal : (Real.sqrt O)⁻¹ * (Real.sqrt O)⁻¹ * O = 1 := by
              rw [← mul_inv, hrr, inv_mul_cancel₀ h0.ne']
            rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal, Complex.ofReal_one]
          rw [hcO, one_smul]
        rw [e, sub_self]
        exact PosSemidef.zero
      have hM := posSemidef_one_sub_mul_conjTranspose_of_contraction hMM
      have hT := norm_trace_mul_mul_le_traceNorm (vecMulVec ψ (star ψ) * S) hL hM
      have key : (columnMatrix ψ)ᴴ * (vecMulVec ψ (star ψ) * S) * (c • (S * columnMatrix ψ)) =
          c • ((O : ℂ) • (1 : Matrix Unit Unit ℂ)) := by
        rw [← hσV, ← hVV, ← hS2, Matrix.mul_smul]
        congr 1
        calc (columnMatrix ψ)ᴴ * (columnMatrix ψ * (columnMatrix ψ)ᴴ * S) * (S * columnMatrix ψ)
            = ((columnMatrix ψ)ᴴ * columnMatrix ψ) *
                ((columnMatrix ψ)ᴴ * (S * S) * columnMatrix ψ) := by
              simp only [Matrix.mul_assoc]
          _ = (columnMatrix ψ)ᴴ * (S * S) * columnMatrix ψ := by rw [hV, Matrix.one_mul]
      rw [key, trace_smul, trace_smul, trace_unit (1 : Matrix Unit Unit ℂ), Matrix.one_apply_eq,
        smul_eq_mul, smul_eq_mul, mul_one, hc] at hT
      have hr0 : Real.sqrt O ≠ 0 := hr.ne'
      have hval : ‖(((Real.sqrt O)⁻¹ : ℝ) : ℂ) * (O : ℂ)‖ = Real.sqrt O := by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg O)) h0.le)]
        calc (Real.sqrt O)⁻¹ * O = (Real.sqrt O)⁻¹ * (Real.sqrt O * Real.sqrt O) := by rw [hrr]
          _ = Real.sqrt O := by rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
      rw [hval] at hT
      have hTT := mul_le_mul hT hT (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hT)
      nlinarith
    have hFsq := le_antisymm hle hge
    refine ⟨hFsq, ?_, ?_⟩
    · unfold purifiedDistance
      rw [Real.sq_sqrt (by nlinarith), hFsq]
    · have hD : (vecMulVec ψ (star ψ) - σ).IsHermitian := hρ.1.sub hσ.1.1
      have h1 := re_trace_mul_le_sum_max hD hρ hρ1
      have h2 := traceDistance_eq_max hD
      have htr : (vecMulVec ψ (star ψ) * (vecMulVec ψ (star ψ) - σ)).trace.re =
          1 - (star ψ ⬝ᵥ (σ *ᵥ ψ)).re := by
        rw [Matrix.mul_sub, hρρ, trace_sub, Complex.sub_re, hρtr, Complex.one_re, ← hVV,
          Matrix.mul_assoc, trace_mul_comm,
          trace_unit ((columnMatrix ψ)ᴴ * σ * columnMatrix ψ),
          conjTranspose_columnMatrix_mul_mul_apply ψ σ]
      rw [h2]
      linarith [le_max_left (∑ k, max (hD.eigenvalues k) 0) (∑ k, max (-hD.eigenvalues k) 0)]
  · refine ⟨?_, ?_⟩
    · have h := norm_trace_mul_mul_le_traceNorm (Ψ - vecMulVec ψ (star ψ)) hL hM'
      have e : (columnMatrix ψ)ᴴ * (Ψ - vecMulVec ψ (star ψ)) * columnMatrix ψ =
          (columnMatrix ψ)ᴴ * Ψ * columnMatrix ψ - 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, ← hVV, show (columnMatrix ψ)ᴴ *
            (columnMatrix ψ * (columnMatrix ψ)ᴴ) * columnMatrix ψ =
            ((columnMatrix ψ)ᴴ * columnMatrix ψ) * ((columnMatrix ψ)ᴴ * columnMatrix ψ) by
          simp only [Matrix.mul_assoc], hV, Matrix.mul_one]
      rw [e, trace_sub, trace_unit ((columnMatrix ψ)ᴴ * Ψ * columnMatrix ψ),
        conjTranspose_columnMatrix_mul_mul_apply, trace_one, Fintype.card_unit, Nat.cast_one] at h
      have h3 := Complex.re_le_norm (1 - star ψ ⬝ᵥ (Ψ *ᵥ ψ))
      rw [norm_sub_rev] at h3
      rw [Complex.sub_re, Complex.one_re] at h3
      linarith
    · have h := norm_trace_le_traceNorm (Ψ - vecMulVec ψ (star ψ))
      rw [trace_sub, hρtr] at h
      have h3 := Complex.abs_re_le_norm (Ψ.trace - 1)
      rw [Complex.sub_re, Complex.one_re] at h3
      linarith

end B0098
