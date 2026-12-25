module

public import B0109.HadamardTest
public import B0109.Statements.Main
public import B0059.Basic.Chars

@[expose] public section

namespace B0109

open Matrix B0059.Statements B0109.Statements
open scoped Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {m : ℕ}

noncomputable def decompositionMap (V : Fin m → Matrix A A ℂ) (W : Fin m → Matrix B B ℂ) :
    Fin m × Fin m × Bool → Op (A × B) := fun t =>
  if t.1 = t.2.1 then fun X => (V t.1 ⊗ₖ W t.1) * X * (V t.1 ⊗ₖ W t.1)ᴴ
  else if t.2.2 then hadamardTest (V t.1) (V t.2.1) (W t.1) (W t.2.1)
  else hadamardTest (V t.1) (-Complex.I • V t.2.1) (W t.1) (-Complex.I • W t.2.1)

def decompositionWeight (c : Fin m → ℝ) : Fin m × Fin m × Bool → ℝ := fun t =>
  if t.2.2 then c t.1 * c t.2.1 else if t.1 = t.2.1 then 0 else -(c t.1 * c t.2.1)

theorem isLOStar_decompositionMap (V : Fin m → Matrix A A ℂ) (W : Fin m → Matrix B B ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) (hW : ∀ i, (W i)ᴴ * W i = 1) (t : Fin m × Fin m × Bool) :
    IsLOStar (decompositionMap V W t) := by
  unfold decompositionMap
  split_ifs
  · exact isLOStar_conj _ _ (hV _) (hW _)
  · exact isLOStar_hadamardTest _ _ _ _ (hV _) (hV _) (hW _) (hW _)
  · exact isLOStar_hadamardTest _ _ _ _ (hV _) (conjTranspose_mul_self_smul _ (hV _)) (hW _)
      (conjTranspose_mul_self_smul _ (hW _))

omit [DecidableEq A] [DecidableEq B] in
theorem sum_bool_decomposition (c : Fin m → ℝ) (V : Fin m → Matrix A A ℂ)
    (W : Fin m → Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) (j k : Fin m) :
    ∑ b : Bool, (decompositionWeight c (j, k, b) : ℂ) • decompositionMap V W (j, k, b) X =
      ((c j * c k : ℝ) : ℂ) • ((1 / 2 : ℂ) • ((V j ⊗ₖ W j) * X * (V k ⊗ₖ W k)ᴴ +
        (V k ⊗ₖ W k) * X * (V j ⊗ₖ W j)ᴴ)) := by
  rw [Fintype.sum_bool]
  by_cases hjk : j = k
  · subst hjk
    simp only [decompositionWeight, decompositionMap, ite_true, ite_false, Bool.false_eq_true,
      Complex.ofReal_zero, zero_smul, add_zero]
    module
  · have h := hadamardTest_sub (V j) (V k) (W j) (W k) X
    simp only [decompositionWeight, decompositionMap, hjk, ite_true, ite_false,
      Bool.false_eq_true]
    rw [← h]
    push_cast
    module

theorem conj_sum_eq {ι : Type} [Fintype ι] (c : Fin m → ℝ) (T : Fin m → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) : (∑ j, (c j : ℂ) • T j) * X * (∑ j, (c j : ℂ) • T j)ᴴ =
      ∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) • (T j * X * (T k)ᴴ) := by
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, B0059.star_ofReal', Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm (c k : ℂ)]

omit [DecidableEq A] [DecidableEq B] in
theorem sum_decomposition (c : Fin m → ℝ) (V : Fin m → Matrix A A ℂ) (W : Fin m → Matrix B B ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    (∑ i, (c i : ℂ) • (V i ⊗ₖ W i)) * X * (∑ i, (c i : ℂ) • (V i ⊗ₖ W i))ᴴ =
      ∑ t, (decompositionWeight c t : ℂ) • decompositionMap V W t X := by
  have hs : ∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) • ((V k ⊗ₖ W k) * X * (V j ⊗ₖ W j)ᴴ) =
      ∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) • ((V j ⊗ₖ W j) * X * (V k ⊗ₖ W k)ᴴ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm (c k)]
  have e : ∀ j k, ((c j * c k : ℝ) : ℂ) • ((1 / 2 : ℂ) • ((V j ⊗ₖ W j) * X * (V k ⊗ₖ W k)ᴴ +
      (V k ⊗ₖ W k) * X * (V j ⊗ₖ W j)ᴴ)) =
      (1 / 2 : ℂ) • (((c j * c k : ℝ) : ℂ) • ((V j ⊗ₖ W j) * X * (V k ⊗ₖ W k)ᴴ)) +
        (1 / 2 : ℂ) • (((c j * c k : ℝ) : ℂ) • ((V k ⊗ₖ W k) * X * (V j ⊗ₖ W j)ᴴ)) :=
    fun j k => by module
  rw [conj_sum_eq c (fun i => V i ⊗ₖ W i) X]
  simp only [Fintype.sum_prod_type, sum_bool_decomposition, e, Finset.sum_add_distrib,
    ← Finset.smul_sum, hs]
  module

theorem sum_abs_decompositionWeight (c : Fin m → ℝ) :
    ∑ t, |decompositionWeight c t| = localDecompositionValue c := by
  have hp : ∀ j k, ∑ b : Bool, |decompositionWeight c (j, k, b)| =
      2 * (|c j| * |c k|) - if j = k then c j ^ 2 else 0 := by
    intro j k
    rw [Fintype.sum_bool]
    by_cases hjk : j = k
    · subst hjk
      simp only [decompositionWeight, ite_true, ite_false, Bool.false_eq_true, abs_zero, add_zero,
        abs_mul]
      have := abs_mul_abs_self (c j)
      nlinarith
    · simp only [decompositionWeight, hjk, ite_true, ite_false, Bool.false_eq_true, abs_neg,
        abs_mul]
      ring
  have hm : localDecompositionValue c =
      ∑ j, ∑ k, (2 * (|c j| * |c k|) - if j = k then c j ^ 2 else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      localDecompositionValue]
    congr 1
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hm, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hp]

theorem exists_loStar_decomposition {U : Matrix (A × B) (A × B) ℂ} {c : Fin m → ℝ}
    {V : Fin m → Matrix A A ℂ} {W : Fin m → Matrix B B ℂ} (hU : IsLocalDecomposition U m c V W) :
    ∃ (N : ℕ) (r : Fin N → ℝ) (G : Fin N → Op (A × B)), (∀ t, IsLOStar (G t)) ∧
      (∀ X, U * X * Uᴴ = ∑ t, (r t : ℂ) • G t X) ∧ ∑ t, |r t| = localDecompositionValue c := by
  obtain ⟨-, hV, hW, rfl⟩ := hU
  have hV' : ∀ i, (V i)ᴴ * V i = 1 := fun i => Matrix.mem_unitaryGroup_iff'.mp (hV i)
  have hW' : ∀ i, (W i)ᴴ * W i = 1 := fun i => Matrix.mem_unitaryGroup_iff'.mp (hW i)
  let e := Fintype.equivFin (Fin m × Fin m × Bool)
  refine ⟨Fintype.card (Fin m × Fin m × Bool), fun t => decompositionWeight c (e.symm t),
    fun t => decompositionMap V W (e.symm t),
    fun t => isLOStar_decompositionMap V W hV' hW' (e.symm t), fun X => ?_, ?_⟩
  · rw [sum_decomposition]
    exact (e.symm.sum_comp fun t => (decompositionWeight c t : ℂ) • decompositionMap V W t X).symm
  · rw [e.symm.sum_comp fun t => |decompositionWeight c t|]
    exact sum_abs_decompositionWeight c

theorem loStarCost_le_productExtent {U : Matrix (A × B) (A × B) ℂ} {c : Fin m → ℝ}
    {V : Fin m → Matrix A A ℂ} {W : Fin m → Matrix B B ℂ} (hU : IsLocalDecomposition U m c V W) :
    loStarCost (fun X => U * X * Uᴴ) ≤ productExtent U := by
  unfold productExtent
  refine le_csInf ?_ ?_
  · exact ⟨localDecompositionValue c, m, c, V, W, hU, rfl⟩
  rintro x ⟨m', c', V', W', hU', rfl⟩
  obtain ⟨N, r, G, hG, hX, hr⟩ := exists_loStar_decomposition hU'
  unfold loStarCost
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro y ⟨_, d, _, _, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact ⟨N, r, G, hG, hX, hr⟩

theorem local_decomposition_cost {U : Matrix (A × B) (A × B) ℂ} {c : Fin m → ℝ}
    {V : Fin m → Matrix A A ℂ} {W : Fin m → Matrix B B ℂ} (hU : IsLocalDecomposition U m c V W) :
    (∃ (N : ℕ) (r : Fin N → ℝ) (G : Fin N → Op (A × B)), (∀ t, IsLOStar (G t)) ∧
      (∀ X, U * X * Uᴴ = ∑ t, (r t : ℂ) • G t X) ∧ ∑ t, |r t| = localDecompositionValue c) ∧
    loStarCost (fun X => U * X * Uᴴ) ≤ productExtent U :=
  ⟨exists_loStar_decomposition hU, loStarCost_le_productExtent hU⟩

end B0109
