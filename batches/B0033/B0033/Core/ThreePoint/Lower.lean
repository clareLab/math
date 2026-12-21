module

public import B0033.Core.ThreePoint.Blocks
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n r : ℕ}

theorem card_le_trace_of_fixed {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Y : Matrix ι ι ℂ} (hY : 0 ≤ Y) (O : Matrix ι κ ℂ)
    (hO : Function.Injective O.mulVec) (hYO : Y * O = O) :
    (Fintype.card κ : ℝ) ≤ (trace Y).re := by
  have hG : (Oᴴ * O).PosDef := PosDef.conjTranspose_mul_self O hO
  have hGu : IsUnit (Oᴴ * O).det := (isUnit_iff_isUnit_det _).mp hG.isUnit
  have hGG : Oᴴ * O * (Oᴴ * O)⁻¹ = 1 := mul_nonsing_inv _ hGu
  obtain ⟨E, hE⟩ : ∃ E, E = O * (Oᴴ * O)⁻¹ * Oᴴ := ⟨_, rfl⟩
  have hYE : Y * E = E := by
    rw [hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYO]
  have hEE : E * E = E := by
    rw [hE]
    calc O * (Oᴴ * O)⁻¹ * Oᴴ * (O * (Oᴴ * O)⁻¹ * Oᴴ) =
          O * ((Oᴴ * O)⁻¹ * (Oᴴ * O * (Oᴴ * O)⁻¹)) * Oᴴ := by
          simp only [Matrix.mul_assoc]
      _ = O * (Oᴴ * O)⁻¹ * Oᴴ := by rw [hGG, Matrix.mul_one]
  have hEh : Eᴴ = E := by
    rw [hE]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      Matrix.mul_assoc]
  have htrE : (trace E).re = Fintype.card κ := by
    rw [hE, trace_mul_comm, ← Matrix.mul_assoc, hGG, trace_one]
    simp
  have h1E : (1 - E).IsHermitian := by
    show (1 - E)ᴴ = 1 - E
    rw [conjTranspose_sub, conjTranspose_one, hEh]
  have e1 : (1 - E) * (1 - E) = 1 - E := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEE]
    abel
  have e2 : E + (1 - E) = 1 := by abel
  have hsplit : trace Y = trace E + trace ((1 - E) * Y * (1 - E)) := by
    calc trace Y = trace (Y * E) + trace (Y * (1 - E)) := by
          rw [← trace_add, ← Matrix.mul_add, e2, Matrix.mul_one]
      _ = trace E + trace (Y * ((1 - E) * (1 - E))) := by rw [hYE, e1]
      _ = trace E + trace ((1 - E) * Y * (1 - E)) := by
          rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have hnn := trace_re_nonneg (conj_nonneg hY h1E)
  rw [hsplit, Complex.add_re, htrE]
  linarith

theorem three_point_lower (T : Fin 3 → Mat n) (hT : (T 0 + T 1 - T 2).rank ≤ 2 * r) :
    (n : ℝ) - 2 * r ≤ (trace (g0 (qm n * pm T * qm n))).re := by
  obtain ⟨D, hD⟩ : ∃ D : Mat n, D = T 0 + T 1 - T 2 := ⟨_, rfl⟩
  rw [← hD] at hT
  set V := LinearMap.ker D.mulVecLin with hV
  set d := Module.finrank ℂ V with hd
  let b := Module.finBasis ℂ V
  let K : Matrix (Fin n) (Fin d) ℂ := of fun i j => (b j : Fin n → ℂ) i
  have hDK : D * K = 0 := by
    ext i j
    have hb : D *ᵥ (b j : Fin n → ℂ) = 0 := LinearMap.mem_ker.mp (b j).2
    have := congrFun hb i
    simpa [Matrix.mul_apply, mulVec, dotProduct, K] using this
  have hli : LinearIndependent ℂ (fun j => (b j : Fin n → ℂ)) :=
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hKinj : Function.Injective K.mulVec := by
    intro c c' h
    have h0 : ∑ j, (c j - c' j) • (b j : Fin n → ℂ) = 0 := by
      ext i
      have := congrFun h i
      simp only [mulVec, dotProduct, K, of_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply, sub_eq_zero]
      simpa [mul_comm] using this
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 j)
  have hrank : (n : ℝ) - 2 * r ≤ d := by
    have h := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    rw [Module.finrank_fin_fun] at h
    have h2 : D.rank + d = n := h
    have h3 : (D.rank : ℝ) ≤ 2 * r := by exact_mod_cast hT
    have h4 : (D.rank : ℝ) + d = n := by exact_mod_cast h2
    linarith
  obtain ⟨U, hU⟩ : ∃ U : Matrix (I3 n) (Fin d) ℂ, U = wOf n (fun _ => 1) * K := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Matrix (I6 n) (Fin d) ℂ, O = fromRows U (blockDiagonal T * U) :=
    ⟨_, rfl⟩
  have hOinj : Function.Injective O.mulVec := by
    intro c c' h
    apply hKinj
    funext i
    have h1 := congrFun h (Sum.inl (i, 0))
    rw [hO, fromRows_mulVec, fromRows_mulVec] at h1
    simp only [Sum.elim_inl] at h1
    rw [hU, ← mulVec_mulVec, ← mulVec_mulVec, wOf_one_mulVec_apply, wOf_one_mulVec_apply] at h1
    exact h1
  have e1 : ∀ w, gA (T w) + gA (T w) * (T w)ᴴ * T w = 1 := fun w => by
    have h := gA_mul_gS (T w)
    unfold gS at h
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc] at h
    exact h
  have e2 : ∀ w, gB (T w) + gC (T w) * T w = T w := fun w => by
    have h := gA_mul_gS (T w)
    unfold gS at h
    unfold gB gC
    calc T w * gA (T w) + T w * gA (T w) * (T w)ᴴ * T w =
          T w * (gA (T w) * (1 + (T w)ᴴ * T w)) := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
      _ = T w := by rw [h, Matrix.mul_one]
  have hPO : pm T * O = O := by
    rw [hO, pm, fromBlocks_mul_fromRows]
    congr 1
    · rw [← Matrix.mul_assoc, ← Matrix.add_mul, ← blockDiagonal_mul, ← blockDiagonal_add]
      have h1 : blockDiagonal ((fun w => gA (T w)) + fun w => gA (T w) * (T w)ᴴ * T w) = 1 := by
        rw [← blockDiagonal_one]
        congr 1
        funext w
        exact e1 w
      rw [h1, Matrix.one_mul]
    · rw [← Matrix.mul_assoc, ← Matrix.add_mul, ← blockDiagonal_mul, ← blockDiagonal_add]
      congr 2
      funext w
      exact e2 w
  have hQO : qm n * O = O := by
    rw [hO, qm, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [hU, ← Matrix.mul_assoc, qh_mul_wOf_one]
    · have h0 : (wm' n)ᴴ * (blockDiagonal T * (wOf n (fun _ => 1) * K)) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, wm'_conj_one, ← hD, Matrix.smul_mul, hDK,
          smul_zero]
      rw [qv, Matrix.sub_mul, Matrix.one_mul, hU, Matrix.mul_assoc, h0, Matrix.mul_zero,
        sub_zero]
  have hXO : qm n * pm T * qm n * O = O := by
    rw [Matrix.mul_assoc, hQO, Matrix.mul_assoc, hPO, hQO]
  have hX0 : 0 ≤ qm n * pm T * qm n := conj_qm_nonneg (pm_isStarProjection T).nonneg
  have h := card_le_trace_of_fixed (g0_nonneg hX0) O hOinj (g0_mul_fixed hXO)
  rw [Fintype.card_fin] at h
  linarith

end

end B0033
