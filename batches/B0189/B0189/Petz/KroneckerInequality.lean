module

public import B0189.Petz.TensorPower
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

noncomputable section

namespace B0189

open Matrix
open scoped ComplexOrder Kronecker

section Sums

variable {l m n p κ : Type} [Fintype κ]

theorem kronecker_sum_right (A : Matrix l m ℂ) (B : κ → Matrix n p ℂ) :
    A ⊗ₖ (∑ k, B k) = ∑ k, A ⊗ₖ B k := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem kronecker_sum_left (A : κ → Matrix l m ℂ) (B : Matrix n p ℂ) :
    (∑ k, A k) ⊗ₖ B = ∑ k, A k ⊗ₖ B := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

end Sums

section Resolution

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

theorem cfc_sum_kronecker_of_resolution {J : Type} [Fintype J] [DecidableEq J]
    (E : J → Matrix γ γ ℂ) (hE : ∀ j l, E j * E l = if j = l then E j else 0)
    (hEs : ∑ j, E j = 1) (hEh : ∀ j, IsSelfAdjoint (E j)) {B : J → Matrix β β ℂ}
    (hB : ∀ j, (B j).IsHermitian) (f : ℝ → ℝ) :
    cfc f (∑ j, E j ⊗ₖ B j) = ∑ j, E j ⊗ₖ cfc f (B j) := by
  set R : J × β → Matrix (γ × β) (γ × β) ℂ :=
    fun x => E x.1 ⊗ₖ eigenvectorProjection (hB x.1) x.2 with hRdef
  have hR : ∀ x y, R x * R y = if x = y then R x else 0 := by
    rintro ⟨j, k⟩ ⟨j', k'⟩
    simp only [hRdef, ← mul_kronecker_mul, hE]
    by_cases hj : j = j'
    · subst hj
      rw [eigenvectorProjection_mul]
      by_cases hk : k = k' <;> simp [hk]
    · simp [hj]
  have hRs : ∑ x, R x = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ j, ∑ k, R (j, k) = ∑ j, E j ⊗ₖ (1 : Matrix β β ℂ) :=
          Finset.sum_congr rfl fun j _ => by
          rw [← sum_eigenvectorProjection (hB j), kronecker_sum_right]
      _ = 1 := by rw [← kronecker_sum_left, hEs, one_kronecker_one]
  have hRh : ∀ x, IsSelfAdjoint (R x) := fun x => by
    show (E x.1 ⊗ₖ eigenvectorProjection (hB x.1) x.2)ᴴ = _
    rw [conjTranspose_kronecker, show (E x.1)ᴴ = E x.1 from hEh x.1,
      show (eigenvectorProjection (hB x.1) x.2)ᴴ = _ from
        isSelfAdjoint_eigenvectorProjection (hB x.1) x.2]
  have hY : ∑ j, E j ⊗ₖ B j = ∑ x, (hB x.1).eigenvalues x.2 • R x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← sum_smul_eigenvectorProjection (hB j)]
    rw [kronecker_sum_right]
    simp only [kronecker_smul, hRdef]
  rw [hY, cfc_sum_smul_of_resolution R _ hR hRs (isSelfAdjoint_sum_smul hRh _),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cfc_eq_sum_eigenvectorProjection (hB j), kronecker_sum_right]
  simp only [kronecker_smul, hRdef]

theorem cfc_kronecker_one {C : Matrix γ γ ℂ} (hC : C.IsHermitian) (f : ℝ → ℝ) :
    cfc f (C ⊗ₖ (1 : Matrix β β ℂ)) = cfc f C ⊗ₖ (1 : Matrix β β ℂ) := by
  set R : γ → Matrix (γ × β) (γ × β) ℂ :=
    fun i => eigenvectorProjection hC i ⊗ₖ (1 : Matrix β β ℂ) with hRdef
  have hR : ∀ i j, R i * R j = if i = j then R i else 0 := fun i j => by
    simp only [hRdef, ← mul_kronecker_mul, eigenvectorProjection_mul, mul_one]
    split_ifs <;> simp
  have hRs : ∑ i, R i = 1 := by
    simp only [hRdef, ← kronecker_sum_left, sum_eigenvectorProjection, one_kronecker_one]
  have hRh : ∀ i, IsSelfAdjoint (R i) := fun i => by
    show (eigenvectorProjection hC i ⊗ₖ (1 : Matrix β β ℂ))ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one,
      show (eigenvectorProjection hC i)ᴴ = _ from isSelfAdjoint_eigenvectorProjection hC i]
  have hC' : C ⊗ₖ (1 : Matrix β β ℂ) = ∑ i, hC.eigenvalues i • R i := by
    conv_lhs => rw [← sum_smul_eigenvectorProjection hC]
    rw [kronecker_sum_left]
    simp only [smul_kronecker, hRdef]
  rw [hC', cfc_sum_smul_of_resolution R _ hR hRs (isSelfAdjoint_sum_smul hRh _),
    cfc_eq_sum_eigenvectorProjection hC, kronecker_sum_left]
  simp only [smul_kronecker, hRdef]

end Resolution

section Inequality

variable {J α β : Type} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

def blockProjection (j : J) : Matrix (J × α) (J × α) ℂ :=
  diagonal fun x => if x.1 = j then 1 else 0

theorem blockProjection_mul (j l : J) :
    blockProjection (α := α) j * blockProjection l =
      if j = l then blockProjection j else 0 := by
  rw [blockProjection, blockProjection, diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext x
    split_ifs <;> simp
  · rw [← diagonal_zero]
    congr 1
    funext x
    split_ifs with h1 h2 <;> simp_all

omit [Fintype α] in
theorem sum_blockProjection : ∑ j : J, blockProjection (α := α) j = 1 := by
  have h : (∑ j : J, fun x : J × α => if x.1 = j then (1 : ℂ) else 0) = fun _ => 1 := by
    funext x
    rw [Finset.sum_apply]
    simp
  have h2 := map_sum (diagonalAddMonoidHom (J × α) ℂ)
    (fun j : J => fun x : J × α => if x.1 = j then (1 : ℂ) else 0) Finset.univ
  rw [h] at h2
  exact h2.symm.trans diagonal_one

omit [Fintype J] [Fintype α] in
theorem isSelfAdjoint_blockProjection (j : J) : IsSelfAdjoint (blockProjection (α := α) j) := by
  show (diagonal fun x : J × α => if x.1 = j then (1 : ℂ) else 0)ᴴ = _
  rw [diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : x.1 = j <;> simp [h]

theorem mul_blockProjection_apply {γ : Type} (M : Matrix γ (J × α) ℂ) (j : J) (a : γ)
    (x : J × α) :
    (M * blockProjection (α := α) j : Matrix γ (J × α) ℂ) a x = if x.1 = j then M a x else 0 := by
  simp only [blockProjection, mul_diagonal, mul_ite, mul_one, mul_zero]

theorem le_re_trace_rpow_sum_kronecker {A : J → Matrix α α ℂ} {B : J → Matrix β β ℂ}
    (hA : ∀ j, (A j).PosSemidef) (hB : ∀ j, (B j).PosSemidef) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) {m : ℝ} (hm : ∀ j, m ≤ (cfc (fun r : ℝ => r ^ q) (B j)).trace.re) :
    m * (cfc (fun r : ℝ => r ^ q) (∑ j, A j)).trace.re ≤
      (cfc (fun r : ℝ => r ^ q) (∑ j, A j ⊗ₖ B j)).trace.re := by
  obtain ⟨sA, hsA⟩ : ∃ sA : J → Matrix α α ℂ,
      ∀ j, sA j = cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) (A j) := ⟨_, fun _ => rfl⟩
  have hsAh : ∀ j, (sA j)ᴴ = sA j := fun j => by
    rw [hsA j]; exact cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) (A j)
  have hsAA : ∀ j, sA j * sA j = A j := fun j => by rw [hsA j]; exact cfc_rpow_half_mul_self (hA j)
  set E : J → Matrix (J × α) (J × α) ℂ := fun j => blockProjection j with hEdef
  have hE : ∀ j l, E j * E l = if j = l then E j else 0 := blockProjection_mul
  have hEs : ∑ j, E j = 1 := sum_blockProjection
  have hEh : ∀ j, IsSelfAdjoint (E j) := isSelfAdjoint_blockProjection
  set L : Matrix α (J × α) ℂ := Matrix.of fun a x => sA x.1 a x.2 with hL
  have h1 : ∀ j a i a', (L * E j) a (i, a') = if i = j then sA i a a' else 0 :=
    fun j a i a' => mul_blockProjection_apply L j a (i, a')
  have hLE : ∀ j, L * E j * Lᴴ = A j := fun j => by
    ext a c
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun i _ hij => Finset.sum_eq_zero fun a' _ => by
        rw [h1, ite_eq_right hij, zero_mul]) (fun h => (h (Finset.mem_univ j)).elim),
      ← hsAA j, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [h1, ite_eq_left rfl]
    exact congrArg (sA j a a' * ·) (congrFun (congrFun (hsAh j) a') c)
  have hLL : L * Lᴴ = ∑ j, A j :=
    calc L * Lᴴ = L * (∑ j, E j) * Lᴴ := by rw [hEs, Matrix.mul_one]
      _ = ∑ j, L * E j * Lᴴ := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ j, A j := Finset.sum_congr rfl fun j _ => hLE j
  have hC : (Lᴴ * L).PosSemidef := posSemidef_conjTranspose_mul_self L
  have hX : ((Lᴴ * L) ⊗ₖ (1 : Matrix β β ℂ)).PosSemidef := hC.kronecker PosSemidef.one
  have hY : (∑ j, E j ⊗ₖ B j).PosSemidef := posSemidef_sum _ fun j _ =>
    (posSemidef_of_isSelfAdjoint_of_idempotent (hEh j) (by rw [hE, ite_eq_left rfl])).kronecker
      (hB j)
  have hYq := cfc_sum_kronecker_of_resolution E hE hEs hEh (fun j => (hB j).1)
    (fun r : ℝ => r ^ q)
  set D := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) (∑ j, E j ⊗ₖ B j) with hDdef
  have hDh : Dᴴ = D := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) (∑ j, E j ⊗ₖ B j)
  have hDD : D * D = ∑ j, E j ⊗ₖ B j := cfc_rpow_half_mul_self hY
  have hALT := re_trace_rpow_mul_rpow_le hX hY hq0 hq1
  rw [← hDdef] at hALT
  set K := (L ⊗ₖ (1 : Matrix β β ℂ)) * D with hK
  have hKK : Kᴴ * K = D * ((Lᴴ * L) ⊗ₖ (1 : Matrix β β ℂ)) * D := by
    rw [hK, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hDh,
      show D * (Lᴴ ⊗ₖ (1 : Matrix β β ℂ)) * ((L ⊗ₖ 1) * D) =
        D * ((Lᴴ ⊗ₖ (1 : Matrix β β ℂ)) * (L ⊗ₖ 1)) * D by simp only [Matrix.mul_assoc],
      ← mul_kronecker_mul, mul_one]
  have hKK' : K * Kᴴ = ∑ j, A j ⊗ₖ B j := by
    rw [hK, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hDh,
      show L ⊗ₖ (1 : Matrix β β ℂ) * D * (D * (Lᴴ ⊗ₖ 1)) =
        L ⊗ₖ (1 : Matrix β β ℂ) * (D * D) * (Lᴴ ⊗ₖ 1) by simp only [Matrix.mul_assoc],
      hDD, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, hLE]
  have hRHS : (cfc (fun r : ℝ => r ^ q) (D * ((Lᴴ * L) ⊗ₖ (1 : Matrix β β ℂ)) * D)).trace =
      (cfc (fun r : ℝ => r ^ q) (∑ j, A j ⊗ₖ B j)).trace := by
    rw [← hKK, ← hKK']
    exact (trace_cfc_mul_conjTranspose K (f := fun r : ℝ => r ^ q) (Real.zero_rpow hq0.ne')).symm
  rw [hRHS] at hALT
  refine le_trans ?_ hALT
  rw [cfc_kronecker_one hC.1, hYq, Finset.mul_sum, trace_sum, Complex.re_sum]
  have hCq : (cfc (fun r : ℝ => r ^ q) (Lᴴ * L)).PosSemidef :=
    posSemidef_cfc hC.1 fun k => Real.rpow_nonneg (hC.eigenvalues_nonneg k) q
  have htr : (cfc (fun r : ℝ => r ^ q) (∑ j, A j)).trace.re =
      ∑ j, (cfc (fun r : ℝ => r ^ q) (Lᴴ * L) * E j).trace.re := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, hEs, mul_one, ← hLL]
    exact congrArg Complex.re (trace_cfc_mul_conjTranspose L (f := fun r : ℝ => r ^ q)
      (Real.zero_rpow hq0.ne'))
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_kronecker_mul, one_mul, trace_kronecker,
    trace_mul_eq_re_of_isSelfAdjoint (cfc_predicate _ _) (hEh j),
    trace_eq_re_of_isSelfAdjoint (cfc_predicate (fun r : ℝ => r ^ q) (B j)), ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm m]
  exact mul_le_mul_of_nonneg_left (hm j) (re_trace_mul_nonneg hCq
    (posSemidef_of_isSelfAdjoint_of_idempotent (hEh j) (by rw [hE, ite_eq_left rfl])))

end Inequality

end B0189

end
