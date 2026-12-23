module

public import B0076.Selection

@[expose] public section

namespace B0076

open Matrix
open scoped Kronecker ComplexOrder
open B0059

theorem sub_kronecker {l m n p : Type} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [kronecker_apply, Matrix.sub_apply, sub_mul]

theorem exists_partition_posSemidef (n : Type) [Fintype n] [DecidableEq n] (m r : ℕ)
    (A : Fin m → Matrix n n ℂ) (t : Fin r → ℝ) (ε : ℝ) (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((1 : Matrix n n ℂ) - ∑ i, A i).PosSemidef) (htr : ∀ i, (A i).trace.re ≤ ε)
    (ht : ∀ k, 0 < t k) (ht1 : ∑ k, t k = 1) :
    ∃ g : Fin m → Fin r, ∀ k,
      ((t k * (1 + Real.sqrt (r * ε)) ^ 2) • (1 : Matrix n n ℂ) -
        ∑ i ∈ Finset.univ.filter (fun i => g i = k), A i).PosSemidef := by
  have hE : ∀ k : Fin r, (diagonal (Pi.single k (1 : ℂ)) : Matrix (Fin r) (Fin r) ℂ).PosSemidef :=
    fun k => posSemidef_diagonal_iff.mpr fun j => by
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
  have hsumE : ∑ k : Fin r, (diagonal (Pi.single k (1 : ℂ)) : Matrix (Fin r) (Fin r) ℂ) = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp [Pi.single_apply]
    · simp [hab]
  have htrE : ∀ k : Fin r, trace (diagonal (Pi.single k (1 : ℂ)) : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    fun k => by simp [trace_diagonal, Pi.single_apply]
  have htinv : ∀ k, ((t k : ℂ))⁻¹ * (t k : ℂ) = 1 :=
    fun k => inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ht k).ne')
  obtain ⟨X, hXdef⟩ : ∃ X : Fin m → Fin r → Matrix (n × Fin r) (n × Fin r) ℂ,
      X = fun i k => ((t k : ℂ))⁻¹ • (A i ⊗ₖ diagonal (Pi.single k (1 : ℂ))) := ⟨_, rfl⟩
  have hXpsd : ∀ i k, (X i k).PosSemidef := fun i k => by
    rw [hXdef]
    refine ((hA i).kronecker (hE k)).smul ?_
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (ht k).le)
  have hEX : ∀ i, ∑ k, ((t k : ℝ) : ℂ) • X i k = A i ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) := by
    intro i
    rw [hXdef]
    simp only [smul_smul]
    rw [Finset.sum_congr rfl fun k _ => by rw [mul_comm, htinv k, one_smul], ← hsumE,
      kronecker_sum]
  have h1 : ((1 : Matrix (n × Fin r) (n × Fin r) ℂ) -
      ∑ i, ∑ k, ((t k : ℝ) : ℂ) • X i k).PosSemidef := by
    rw [Finset.sum_congr rfl fun i _ => hEX i, ← sum_kronecker, ← one_kronecker_one,
      ← sub_kronecker]
    exact hsum.kronecker PosSemidef.one
  have h2 : ∀ i, ∑ k, t k * (X i k).trace.re ≤ r * ε := by
    intro i
    have e : ∀ k, t k * (X i k).trace.re = (A i).trace.re := by
      intro k
      rw [hXdef]
      dsimp only
      rw [trace_smul, trace_kronecker, htrE, mul_one, smul_eq_mul, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (ht k).ne', one_mul]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (htr i) (Nat.cast_nonneg r)
  obtain ⟨g, -, hg⟩ := exists_choice_posSemidef_sum (n × Fin r) m (fun _ => Fin r)
    (fun _ k => t k) X (r * ε) (fun _ k => (ht k).le) (fun _ => ht1) hXpsd h1 h2
  refine ⟨g, fun k => ?_⟩
  have hsub := hg.submatrix (fun a : n => (a, k))
  rw [real_smul_one_eq] at hsub
  have e : ((((1 + Real.sqrt (r * ε)) ^ 2 : ℝ) : ℂ) • (1 : Matrix (n × Fin r) (n × Fin r) ℂ) -
      ∑ i, X i (g i)).submatrix (fun a : n => (a, k)) (fun a : n => (a, k)) =
      (((1 + Real.sqrt (r * ε)) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
        ((t k : ℂ))⁻¹ • ∑ i ∈ Finset.univ.filter (fun i => g i = k), A i := by
    have hentry : ∀ i (a b : n), X i (g i) (a, k) (b, k) =
        if g i = k then ((t k : ℂ))⁻¹ * A i a b else 0 := by
      intro i a b
      rw [hXdef]
      by_cases hgi : g i = k
      · rw [hgi]
        simp
      · simp [Ne.symm hgi, hgi]
    ext a b
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_filter]
    congr 1
    · by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hentry]
      split_ifs <;> simp
  rw [e] at hsub
  have := hsub.smul (Complex.zero_le_real.mpr (ht k).le)
  rw [real_smul_one_eq]
  convert this using 1
  rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ht k).ne'),
    one_smul, Complex.ofReal_mul]

end B0076
