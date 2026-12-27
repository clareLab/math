module

public import B0047.Statements.Main
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace B0170

open B0047 Matrix Polynomial

open scoped ComplexOrder

section Spectrum

variable {n : Type} [Fintype n] [DecidableEq n]

theorem re_trace_pow {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    RCLike.re ((A ^ k).trace) = ∑ i, hA.eigenvalues i ^ k := by
  have h : (A ^ k).trace = ∑ i, (RCLike.ofReal (hA.eigenvalues i) : ℂ) ^ k := by
    conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, diagonal_pow,
      Matrix.trace_diagonal]
    rfl
  rw [h, map_sum]
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem sum_eigenvalues_eq_of_charpoly {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : X ^ Fintype.card m * A.charpoly = X ^ Fintype.card n * B.charpoly) (g : ℝ → ℝ)
    (hg : g 0 = 0) : ∑ i, g (hA.eigenvalues i) = ∑ j, g (hB.eigenvalues j) := by
  have hr := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul ((monic_X_pow _).mul (charpoly_monic A)).ne_zero,
    Polynomial.roots_mul ((monic_X_pow _).mul (charpoly_monic B)).ne_zero,
    Polynomial.roots_X_pow, Polynomial.roots_X_pow, hA.roots_charpoly_eq_eigenvalues,
    hB.roots_charpoly_eq_eigenvalues] at hr
  have h2 := congrArg (fun s => (s.map fun z => g (RCLike.re z)).sum) hr
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.sum_nsmul, Multiset.sum_singleton, map_zero, hg, smul_zero, zero_add,
    Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at h2
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact h2

end Spectrum

section Reshape

variable {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ}

theorem sum_norm_sq_reshape (K : Finset κ) (ψ : (κ → Fin q) → ℂ) :
    ∑ u, ∑ v, ‖reshape K ψ u v‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ K) fun _ => Fin q).symm _ _
    fun _ => rfl

theorem re_trace_mul_conjTranspose {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    RCLike.re ((M * Mᴴ).trace) = ∑ u, ∑ v, ‖M u v‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem eigenvalues_reshape_nonneg (K : Finset κ) (ψ : (κ → Fin q) → ℂ) (j) :
    0 ≤ (isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j :=
  (posSemidef_self_mul_conjTranspose (reshape K ψ)).eigenvalues_nonneg j

theorem sum_eigenvalues_reshape (K : Finset κ) (ψ : (κ → Fin q) → ℂ) :
    ∑ j, (isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j = ∑ x, ‖ψ x‖ ^ 2 := by
  have h := congrArg RCLike.re
    (isHermitian_mul_conjTranspose_self (reshape K ψ)).trace_eq_sum_eigenvalues
  rw [re_trace_mul_conjTranspose, sum_norm_sq_reshape, map_sum] at h
  simp only [RCLike.ofReal_re] at h
  exact h.symm

theorem eigenvalues_reshape_le (K : Finset κ) (ψ : (κ → Fin q) → ℂ) (j) :
    (isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j ≤ ∑ x, ‖ψ x‖ ^ 2 := by
  rw [← sum_eigenvalues_reshape K ψ]
  exact Finset.single_le_sum (fun i _ => eigenvalues_reshape_nonneg K ψ i) (Finset.mem_univ j)

theorem continuous_marginal (K : Finset κ) :
    Continuous fun ψ : (κ → Fin q) → ℂ => reshape K ψ * (reshape K ψ)ᴴ := by
  have h : Continuous fun ψ : (κ → Fin q) → ℂ => reshape K ψ :=
    continuous_matrix fun u v => continuous_apply (glue K u v)
  exact h.matrix_mul h.matrix_conjTranspose

theorem continuousAt_entropy (K : Finset κ) (ψ₀ : (κ → Fin q) → ℂ)
    (h₀ : ∑ x, ‖ψ₀ x‖ ^ 2 < 2) : ContinuousAt (fun ψ => entropy K ψ) ψ₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set N : ℝ := (Fintype.card ({i // i ∈ K} → Fin q) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set ε' := ε / (3 * (N + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 2 Real.negMulLog
    Real.continuous_negMulLog.continuousOn ε' hε'0
  set G : ((κ → Fin q) → ℂ) → ℝ := fun ψ => ∑ k ∈ Finset.range (p.natDegree + 1),
    p.coeff k * RCLike.re (((reshape K ψ * (reshape K ψ)ᴴ) ^ k).trace) with hGdef
  have hG : Continuous G :=
    continuous_finsetSum _ fun k _ => continuous_const.mul
      (RCLike.continuous_re.comp ((continuous_marginal K).pow k).matrix_trace)
  have hGE : ∀ ψ : (κ → Fin q) → ℂ, ∑ x, ‖ψ x‖ ^ 2 ≤ 2 → |entropy K ψ - G ψ| ≤ N * ε' := by
    intro ψ hψ
    have hGsum : G ψ =
        ∑ j, p.eval ((isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j) := by
      simp only [hGdef, re_trace_pow (isHermitian_mul_conjTranspose_self (reshape K ψ)),
        Polynomial.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hGsum, entropy, ← Finset.sum_sub_distrib]
    calc |∑ j, (Real.negMulLog ((isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j) -
          p.eval ((isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j))|
        ≤ ∑ j, |Real.negMulLog ((isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j) -
          p.eval ((isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : {i // i ∈ K} → Fin q, ε' := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_sub_comm]
          exact (hp _ ⟨eigenvalues_reshape_nonneg K ψ j,
            (eigenvalues_reshape_le K ψ j).trans hψ⟩).le
      _ = N * ε' := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnorm : Continuous fun ψ : (κ → Fin q) → ℂ => ∑ x, ‖ψ x‖ ^ 2 :=
    continuous_finsetSum _ fun x _ => ((continuous_apply x).norm).pow 2
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hG.continuousAt (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hnorm.continuousAt
    (2 - ∑ x, ‖ψ₀ x‖ ^ 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ψ hψ => ?_⟩
  have hψ1 := h1 (lt_of_lt_of_le hψ (min_le_left _ _))
  have hψ2 := h2 (lt_of_lt_of_le hψ (min_le_right _ _))
  rw [Real.dist_eq] at hψ1 hψ2 ⊢
  have hψn : ∑ x, ‖ψ x‖ ^ 2 ≤ 2 := by
    have := (abs_lt.mp hψ2).2
    linarith
  have e1 := hGE ψ hψn
  have e0 := hGE ψ₀ h₀.le
  have hNε : N * ε' < ε / 3 := by
    rw [hε', mul_div_assoc']
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have a1 := abs_le.mp e1
  have a0 := abs_le.mp e0
  have b1 := abs_lt.mp hψ1
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a0.1, a0.2, b1.1, b1.2]

theorem charpoly_submatrix_equiv {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) (e : m ≃ n) : (A.submatrix e e).charpoly = A.charpoly := by
  have h := charpoly_reindex e.symm A
  rwa [reindex_apply, Equiv.symm_symm] at h

def complEquivIn (K : Finset κ) : ({i // i ∈ Kᶜ} → Fin q) ≃ ({i // i ∉ K} → Fin q) :=
  Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_compl) (Equiv.refl _)

def complEquivOut (K : Finset κ) : ({i // i ∉ Kᶜ} → Fin q) ≃ ({i // i ∈ K} → Fin q) :=
  Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl _)

theorem reshape_compl (K : Finset κ) (ψ : (κ → Fin q) → ℂ) :
    reshape Kᶜ ψ = (reshape K ψ)ᵀ.submatrix (complEquivIn K) (complEquivOut K) := by
  ext u v
  simp only [reshape, Matrix.submatrix_apply, Matrix.transpose_apply]
  congr 1
  funext i
  by_cases h : i ∈ K
  · have h' : i ∉ Kᶜ := by simpa using h
    simp [glue, h, h', complEquivOut, Equiv.arrowCongr, Equiv.subtypeEquivRight]
    rfl
  · have h' : i ∈ Kᶜ := by simpa using h
    simp [glue, h, h', complEquivIn, Equiv.arrowCongr, Equiv.subtypeEquivRight]
    rfl

theorem entropy_compl (K : Finset κ) (ψ : (κ → Fin q) → ℂ) : entropy Kᶜ ψ = entropy K ψ := by
  set M := reshape K ψ with hM
  have hT : Mᵀᴴ = Mᴴᵀ := by
    ext i j
    simp
  have hB : (reshape Kᶜ ψ * (reshape Kᶜ ψ)ᴴ).charpoly = (Mᴴ * M).charpoly := by
    rw [reshape_compl, ← hM, conjTranspose_submatrix, submatrix_mul_equiv, hT, ← transpose_mul,
      charpoly_submatrix_equiv, charpoly_transpose]
  have hcard : Fintype.card ({i // i ∈ Kᶜ} → Fin q) = Fintype.card ({i // i ∉ K} → Fin q) :=
    Fintype.card_congr (complEquivIn K)
  have hc := charpoly_mul_comm' M Mᴴ
  have h : X ^ Fintype.card ({i // i ∈ Kᶜ} → Fin q) * (M * Mᴴ).charpoly =
      X ^ Fintype.card ({i // i ∈ K} → Fin q) * (reshape Kᶜ ψ * (reshape Kᶜ ψ)ᴴ).charpoly := by
    rw [hB, hcard]
    exact hc
  unfold entropy
  exact (sum_eigenvalues_eq_of_charpoly (isHermitian_mul_conjTranspose_self M)
    (isHermitian_mul_conjTranspose_self (reshape Kᶜ ψ)) h Real.negMulLog Real.negMulLog_zero).symm

theorem entropy_empty (ψ : (κ → Fin q) → ℂ) :
    entropy (∅ : Finset κ) ψ = Real.negMulLog (∑ x, ‖ψ x‖ ^ 2) := by
  have : IsEmpty {i // i ∈ (∅ : Finset κ)} := ⟨fun i => Finset.notMem_empty _ i.2⟩
  have : Unique ({i // i ∈ (∅ : Finset κ)} → Fin q) := Pi.uniqueOfIsEmpty _
  have h := sum_eigenvalues_reshape (∅ : Finset κ) ψ
  rw [Fintype.sum_unique] at h
  unfold entropy
  rw [Fintype.sum_unique, h]

end Reshape

end B0170
