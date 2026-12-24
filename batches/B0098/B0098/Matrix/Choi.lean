module

public import B0098.Parties.Ampliation

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_kraus (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hΦ : ∀ (k : ℕ) (Y : Matrix (Fin k × ι) (Fin k × ι) ℂ), Y.PosSemidef →
      (ampliationMap k Φ Y).PosSemidef) :
    ∃ K : Fin (Fintype.card ι) × κ → Matrix κ ι ℂ, ∀ Y, Φ Y = ∑ m, K m * Y * (K m)ᴴ := by
  have hY := posSemidef_vecMulVec_self_star (fun p : Fin (Fintype.card ι) × ι =>
    if (Fintype.equivFin ι).symm p.1 = p.2 then (1 : ℂ) else 0)
  have hC := hΦ _ _ hY
  have hRR := cfc_sqrt_mul_conjTranspose hC
  generalize hC.1.cfc Real.sqrt = R at hRR
  refine ⟨fun m => Matrix.of fun p j => R (Fintype.equivFin ι j, p) m, fun Y => ?_⟩
  have hsingle : ∀ i j, (fun i' j' => vecMulVec (fun p : Fin (Fintype.card ι) × ι =>
      if (Fintype.equivFin ι).symm p.1 = p.2 then (1 : ℂ) else 0)
      (star fun p : Fin (Fintype.card ι) × ι =>
        if (Fintype.equivFin ι).symm p.1 = p.2 then (1 : ℂ) else 0)
      (Fintype.equivFin ι i, i') (Fintype.equivFin ι j, j')) = Matrix.single i j (1 : ℂ) := by
    intro i j
    funext i' j'
    simp only [vecMulVec_apply, Pi.star_apply, Equiv.symm_apply_apply, single_apply]
    by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]
  have hE : ∀ i j p q, Φ (Matrix.single i j 1) p q =
      ∑ m, R (Fintype.equivFin ι i, p) m * star (R (Fintype.equivFin ι j, q) m) := by
    intro i j p q
    rw [← hsingle i j]
    have h := congrFun (congrFun hRR (Fintype.equivFin ι i, p)) (Fintype.equivFin ι j, q)
    rw [Matrix.mul_apply] at h
    simp only [conjTranspose_apply] at h
    rw [h]
    rfl
  have hYsum : Y = ∑ i, ∑ j, (Y i j) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single Y]
    simp only [smul_single, smul_eq_mul, mul_one]
  ext p q
  conv_lhs => rw [hYsum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE,
    Matrix.mul_apply, conjTranspose_apply, of_apply, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_comm.trans ((Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans
    Finset.sum_comm)).trans ?_
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq κ] in
theorem posSemidef_one_sub_kraus {μ : Type} [Fintype μ] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (K : μ → Matrix κ ι ℂ) (hK : ∀ Y, Φ Y = ∑ m, K m * Y * (K m)ᴴ)
    (htr : ∀ Y : Matrix ι ι ℂ, Y.PosSemidef → (Φ Y).trace.re ≤ Y.trace.re) :
    (1 - ∑ m, (K m)ᴴ * K m).PosSemidef := by
  have hG : (∑ m, (K m)ᴴ * K m).PosSemidef :=
    posSemidef_sum _ fun m _ => posSemidef_conjTranspose_mul_self (K m)
  refine posSemidef_of_re_trace_mul_nonneg (isHermitian_one.sub hG.1) fun E hE => ?_
  have h := htr E hE
  rw [hK, trace_kraus] at h
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, trace_mul_comm E]
  linarith

theorem cp_monotonicity : CPMonotonicity := by
  intro ι κ _ _ _ _ Φ hCP hTP ρ σ hρ hσ
  obtain ⟨K, hK⟩ := exists_kraus Φ hCP
  have hG := posSemidef_one_sub_kraus Φ K hK hTP
  obtain ⟨h1, -, h3⟩ := kraus_monotonicity ι κ (Fin (Fintype.card ι) × κ) K hG ρ σ hρ hσ
  rw [hK ρ, hK σ]
  exact ⟨h1, h3⟩

end B0098
