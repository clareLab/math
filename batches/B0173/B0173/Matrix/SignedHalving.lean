module

public import B0173.Matrix.Khintchine

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

theorem eigenvalues_le_of_posSemidef_smul_one_sub {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {r : ℝ} (h : ((r : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef) (k : m) :
    hA.eigenvalues k ≤ r := by
  have h1 := h.dotProduct_mulVec_nonneg (⇑(hA.eigenvectorBasis k) : m → ℂ)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    eigenvectorBasis_dotProduct_self, dotProduct_mulVec_eigenvectorBasis, smul_eq_mul, mul_one,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h1
  linarith

theorem posSemidef_smul_sub_mul_self {A : Matrix m m ℂ} (hA : A.PosSemidef) {ξ : ℝ}
    (h : ((ξ : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef) :
    ((ξ : ℂ) • A - A * A).PosSemidef := by
  have hle := eigenvalues_le_of_posSemidef_smul_one_sub hA.1 h
  obtain ⟨U, hU⟩ : ∃ U : Matrix m m ℂ, U = (hA.1.eigenvectorUnitary : Matrix m m ℂ) := ⟨_, rfl⟩
  have h1 : A ^ 1 = U * diagonal (fun k => ((hA.1.eigenvalues k : ℝ) : ℂ) ^ 1) * Uᴴ := by
    rw [hU]
    exact pow_eq_diagonal hA.1 1
  have h2 : A ^ 2 = U * diagonal (fun k => ((hA.1.eigenvalues k : ℝ) : ℂ) ^ 2) * Uᴴ := by
    rw [hU]
    exact pow_eq_diagonal hA.1 2
  have hd : diagonal (fun k => (((ξ - hA.1.eigenvalues k) * hA.1.eigenvalues k : ℝ) : ℂ)) =
      (ξ : ℂ) • diagonal (fun k => ((hA.1.eigenvalues k : ℝ) : ℂ) ^ 1) -
        diagonal (fun k => ((hA.1.eigenvalues k : ℝ) : ℂ) ^ 2) := by
    ext a b
    rw [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, diagonal_apply, diagonal_apply]
    split_ifs
    · push_cast
      ring
    · simp
  have e : (ξ : ℂ) • A - A * A =
      U * diagonal (fun k => (((ξ - hA.1.eigenvalues k) * hA.1.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    rw [hd, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← h1, ← h2, pow_one, pow_two]
  rw [e]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro k
  exact Complex.zero_le_real.2 (mul_nonneg (sub_nonneg.2 (hle k)) (hA.eigenvalues_nonneg k))

theorem trace_pow_le_of_posSemidef_le {V : Matrix m m ℂ} (hV : V.PosSemidef) {ξ : ℝ}
    (h : ((ξ : ℂ) • (1 : Matrix m m ℂ) - V).PosSemidef) (p : ℕ) :
    (trace (V ^ p)).re ≤ Fintype.card m * ξ ^ p := by
  rw [trace_pow_re hV.1]
  calc ∑ k, hV.1.eigenvalues k ^ p ≤ ∑ _k : m, ξ ^ p :=
        sum_le_sum fun k _ => pow_le_pow_left₀ (hV.eigenvalues_nonneg k)
          (eigenvalues_le_of_posSemidef_smul_one_sub hV.1 h k) p
    _ = Fintype.card m * ξ ^ p := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem abs_eigenvalues_lt_of_trace_pow_lt {S : Matrix m m ℂ} (hS : S.IsHermitian) {η : ℝ}
    (hη : 0 < η) (q : ℕ) (h : (trace (S ^ (2 * q + 2))).re < η ^ (2 * q + 2)) (k : m) :
    |hS.eigenvalues k| < η := by
  rw [trace_pow_re hS] at h
  have heven : Even (2 * q + 2) := ⟨q + 1, by ring⟩
  have h1 : hS.eigenvalues k ^ (2 * q + 2) ≤ ∑ l, hS.eigenvalues l ^ (2 * q + 2) :=
    single_le_sum (f := fun l => hS.eigenvalues l ^ (2 * q + 2))
      (fun l _ => heven.pow_nonneg _) (mem_univ k)
  have h2 : |hS.eigenvalues k| ^ (2 * q + 2) < η ^ (2 * q + 2) := by
    rw [heven.pow_abs]
    linarith
  exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hη.le (by omega)).1 h2

variable {F : Type} [Fintype F] [DecidableEq F]

theorem exists_signedSum_bounded {A : F → Matrix m m ℂ} (hA : ∀ e, (A e).PosSemidef) {ξ η : ℝ}
    (hξ : 0 ≤ ξ) (hη : 0 < η) (hAξ : ∀ e, ((ξ : ℂ) • (1 : Matrix m m ℂ) - A e).PosSemidef)
    (hsum : ((1 : Matrix m m ℂ) - ∑ e, A e).PosSemidef) (q : ℕ)
    (hq : Fintype.card m * ((2 * q + 1) * ξ) ^ (q + 1) < η ^ (2 * q + 2)) :
    ∃ σ : F → Bool, (signedSum A σ + (η : ℂ) • 1).PosSemidef ∧
      ((η : ℂ) • 1 - signedSum A σ).PosSemidef := by
  set V := ∑ e, A e * A e with hVdef
  have hV : V.PosSemidef := posSemidef_sum _ fun e _ => by
    have := posSemidef_conjTranspose_mul_self (A e)
    rwa [(hA e).1.eq] at this
  have hVξ : ((ξ : ℂ) • (1 : Matrix m m ℂ) - V).PosSemidef := by
    have h1 : ((ξ : ℂ) • (1 : Matrix m m ℂ) - V) =
        (ξ : ℂ) • ((1 : Matrix m m ℂ) - ∑ e, A e) + ∑ e, ((ξ : ℂ) • A e - A e * A e) := by
      rw [hVdef, sum_sub_distrib, ← smul_sum, smul_sub]
      abel
    rw [h1]
    exact (hsum.smul (Complex.zero_le_real.2 hξ)).add
      (posSemidef_sum _ fun e _ => posSemidef_smul_sub_mul_self (hA e) (hAξ e))
  have hK := khintchine (fun e => (hA e).1) q
  have hT := trace_pow_le_of_posSemidef_le hV hVξ (q + 1)
  have hN : (0 : ℝ) < Fintype.card (F → Bool) := by
    exact_mod_cast Fintype.card_pos
  have hbound : ∑ σ : F → Bool, (trace (signedSum A σ ^ (2 * q + 2))).re <
      ∑ _σ : F → Bool, η ^ (2 * q + 2) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hc : (0 : ℝ) ≤ (2 * q + 1) ^ (q + 1) := by positivity
    calc ∑ σ : F → Bool, (trace (signedSum A σ ^ (2 * q + 2))).re
        ≤ (2 * q + 1 : ℝ) ^ (q + 1) * Fintype.card (F → Bool) * (trace (V ^ (q + 1))).re := hK
      _ ≤ (2 * q + 1 : ℝ) ^ (q + 1) * Fintype.card (F → Bool) *
          (Fintype.card m * ξ ^ (q + 1)) :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg hc hN.le)
      _ = Fintype.card (F → Bool) * (Fintype.card m * ((2 * q + 1) * ξ) ^ (q + 1)) := by
          rw [mul_pow]
          ring
      _ < Fintype.card (F → Bool) * η ^ (2 * q + 2) := mul_lt_mul_of_pos_left hq hN
  obtain ⟨σ, -, hσ⟩ := exists_lt_of_sum_lt hbound
  have hS := isHermitian_signedSum (fun e => (hA e).1) σ
  have habs := abs_eigenvalues_lt_of_trace_pow_lt hS hη q hσ
  refine ⟨σ, ?_, ?_⟩
  · have h := posSemidef_sub_smul_one hS (r := -η) fun k => by
      have := habs k
      rw [abs_lt] at this
      linarith
    rwa [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at h
  · exact posSemidef_smul_one_sub hS fun k => by
      have := habs k
      rw [abs_lt] at this
      linarith

omit [Fintype m] [DecidableEq m] [DecidableEq F] in
theorem signedSum_flip_all (A : F → Matrix m m ℂ) (σ : F → Bool) :
    signedSum A (fun e => !σ e) = -signedSum A σ := by
  unfold signedSum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  cases h : σ e <;> simp [signValue, h]

end

end B0173
