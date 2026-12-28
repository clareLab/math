module

public import B0174.Rational.Triple
public import B0174.Linear.Specialization
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements Polynomial

noncomputable section

def unipotentToNilpotent (K : Type*) [Field K] : K[X] :=
  X * ((X - 1) * (X ^ 4 - 5 * X ^ 3 + 10 * X ^ 2 - 10 * X + 5))

theorem unipotentToNilpotent_eq (K : Type*) [Field K] :
    unipotentToNilpotent K = (X - 1) * (1 + (X - 1) ^ 5) := by
  unfold unipotentToNilpotent
  ring

theorem natDegree_unipotentToNilpotent (K : Type*) [Field K] :
    (unipotentToNilpotent K).natDegree ≤ 6 := by
  unfold unipotentToNilpotent
  compute_degree

theorem aeval_one_add_unipotentToNilpotent {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (L : A) (hL : L ^ 5 = 0) : aeval (1 + L) (unipotentToNilpotent K) = L := by
  rw [unipotentToNilpotent_eq]
  simp [hL]

theorem padRes_padExt_apply {K : Type*} [Field K] {n M : ℕ} (hnM : n ≤ M) (v : Fin n → K) :
    padRes hnM (padExt hnM v) = v :=
  LinearMap.congr_fun (padRes_comp_padExt hnM) v

variable {p : ℕ} [Fact p.Prime] {s h N : ℕ}

theorem finrank_ker_blockIndexDiagonal_le (μ : ℂ) :
    finrank ℂ ↥(LinearMap.ker (toLin' (blockIndexDiagonal ℂ p s) - algebraMap ℂ _ μ)) ≤
      planeDim p := by
  set I : Finset (Fin s) := Finset.univ.filter fun i => ((((i : ℕ) + 1 : ℕ) : ℂ)) = μ with hI
  have hcard : I.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [hI, Finset.mem_filter] at ha hb
    have : (((a : ℕ) + 1 : ℕ) : ℂ) = (((b : ℕ) + 1 : ℕ) : ℂ) := ha.2.trans hb.2.symm
    rw [Nat.cast_inj] at this
    exact Fin.ext (by omega)
  have hle : LinearMap.ker (toLin' (blockIndexDiagonal ℂ p s) - algebraMap ℂ _ μ) ≤
      blockSpan (m := planeDim p) I := by
    intro v hv k hk
    rw [LinearMap.mem_ker] at hv
    have e := congrFun hv k
    simp only [LinearMap.sub_apply, Pi.sub_apply, Matrix.toLin'_apply, blockIndexDiagonal,
      Matrix.mulVec_diagonal, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at e
    have hne : (((k.1 : ℕ) + 1 : ℕ) : ℂ) - μ ≠ 0 := by
      intro h0
      apply hk
      rw [hI, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, sub_eq_zero.mp h0⟩
    have : ((((k.1 : ℕ) + 1 : ℕ) : ℂ) - μ) * v k = 0 := by rw [sub_mul]; exact e
    exact (mul_eq_zero.mp this).resolve_left hne
  have h1 := Submodule.finrank_mono hle
  rw [finrank_blockSpan] at h1
  have h2 : planeDim p * I.card ≤ planeDim p * 1 := Nat.mul_le_mul_left _ hcard
  omega

theorem graded_rank_bound_complex (hs : s = 2 * h) (h2 : 2 ≤ h) (hsp : s < p)
    (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) {M : ℕ} (hNM : N ≤ M)
    (T' X' Y' : Matrix (Fin M) (Fin M) ℂ) (h₁ : T' * X' = X' * T') (h₂ : T' * Y' = Y' * T')
    (r : ℕ) (hrT : (pad M (tripleT ℂ e) - T').rank ≤ r)
    (hrX : (pad M (tripleX ℂ e h) - X').rank ≤ r) (hrY : (pad M (tripleY ℂ e h) - Y').rank ≤ r) :
    ((s * planeDim p : ℕ) : ℝ) / 4 - 1 * (planeDim p : ℕ) / 2 - 1 * (3 * 0) ≤
      (6 * r : ℕ) * (54.5 + 144 * (6 * (9 * 39600 ^ 2))) := by
  set j : (Fin 1 → Monomial → Fin s × Fin (planeDim p) → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
    padExt hNM ∘ₗ (gradedCoord ℂ e).symm.toLinearMap ∘ₗ LinearMap.proj 0 with hj
  set q : (Fin M → ℂ) →ₗ[ℂ] (Fin 1 → Monomial → Fin s × Fin (planeDim p) → ℂ) :=
    LinearMap.pi fun _ => (gradedCoord ℂ e).toLinearMap ∘ₗ padRes hNM with hq
  have hqj : q ∘ₗ j = LinearMap.id := by
    refine LinearMap.ext fun w => funext fun c => ?_
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    simp [hq, hj, padRes_padExt_apply]
  have hB0 : gradedBlocks ℂ p s h 0 = 1 := by
    show toLin' (ratBlocks ℂ p s h 0) = 1
    rw [ratBlocks_zero, Matrix.toLin'_one]
    rfl
  have hT : toLin' (pad M (tripleT ℂ e)) ∘ₗ j =
      j ∘ₗ piMap 1 (diagMap (toLin' (blockIndexDiagonal ℂ p s))) := by
    rw [toLin'_pad hNM, tripleT, toLin'_gradedMatrix]
    refine LinearMap.ext fun w => ?_
    simp [hj, padRes_padExt_apply]
  have hX : aeval (toLin' (pad M (tripleX ℂ e h))) (unipotentToNilpotent ℂ) =
      j ∘ₗ piMap 1 (shiftX (gradedBlocks ℂ p s h)) ∘ₗ q := by
    rw [toLin'_pad hNM, unipotentToNilpotent, aeval_conj_X_mul _ _ (padRes_comp_padExt hNM),
      ← unipotentToNilpotent, tripleX, toLin'_gradedMatrix]
    have hc : (gradedCoord ℂ e).symm.toLinearMap ∘ₗ (1 + shiftX (gradedBlocks ℂ p s h)) ∘ₗ
        (gradedCoord ℂ e).toLinearMap =
        (gradedCoord ℂ e).symm.conjAlgEquiv ℂ (1 + shiftX (gradedBlocks ℂ p s h)) := rfl
    rw [hc, aeval_algHom_apply, aeval_one_add_unipotentToNilpotent _ (shiftX_pow_five _)]
    refine LinearMap.ext fun w => ?_
    simp [hj, hq]
  have hY : aeval (toLin' (pad M (tripleY ℂ e h))) (unipotentToNilpotent ℂ) =
      j ∘ₗ piMap 1 (shiftY (gradedBlocks ℂ p s h)) ∘ₗ q := by
    rw [toLin'_pad hNM, unipotentToNilpotent, aeval_conj_X_mul _ _ (padRes_comp_padExt hNM),
      ← unipotentToNilpotent, tripleY, toLin'_gradedMatrix]
    have hc : (gradedCoord ℂ e).symm.toLinearMap ∘ₗ (1 + shiftY (gradedBlocks ℂ p s h)) ∘ₗ
        (gradedCoord ℂ e).toLinearMap =
        (gradedCoord ℂ e).symm.conjAlgEquiv ℂ (1 + shiftY (gradedBlocks ℂ p s h)) := rfl
    rw [hc, aeval_algHom_apply, aeval_one_add_unipotentToNilpotent _ (shiftY_pow_five _)]
    refine LinearMap.ext fun w => ?_
    simp [hj, hq]
  have hcomm : ∀ P Q : Matrix (Fin M) (Fin M) ℂ, P * Q = Q * P →
      toLin' P * toLin' Q = toLin' Q * toLin' P := by
    intro P Q hPQ
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, hPQ]
  have hrk : ∀ P Q : Matrix (Fin M) (Fin M) ℂ, (P - Q).rank ≤ r →
      rk (toLin' Q - toLin' P) ≤ r := by
    intro P Q hPQ
    rw [rk_sub_comm]
    have e : toLin' P - toLin' Q = toLin' (P - Q) := (map_sub _ _ _).symm
    rw [e]
    exact hPQ
  have key := graded_shift_bound_aeval 1 le_rfl j q hqj (toLin' (blockIndexDiagonal ℂ p s))
    (gradedBlocks ℂ p s h) hB0 (6 * (9 * 39600 ^ 2)) (3 * 0) (by positivity)
    (fun W => ratBlocks_hypothesis hs (by omega) hsp W) (planeDim p)
    finrank_ker_blockIndexDiagonal_le (toLin' (pad M (tripleT ℂ e)))
    (toLin' (pad M (tripleX ℂ e h))) (toLin' (pad M (tripleY ℂ e h))) hT
    (unipotentToNilpotent ℂ) 6 (by norm_num) (natDegree_unipotentToNilpotent ℂ) hX hY
    (toLin' T') (toLin' X') (toLin' Y') (hcomm _ _ h₁) (hcomm _ _ h₂) r (hrk _ _ hrT)
    (hrk _ _ hrX) (hrk _ _ hrY)
  have hd : finrank ℂ (Fin s × Fin (planeDim p) → ℂ) = s * planeDim p := by simp
  rw [hd] at key
  exact_mod_cast key

end

end B0174
