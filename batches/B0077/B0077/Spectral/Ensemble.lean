module

public import B0077.Spectral.Hellinger

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem sum_mul_hellingerDistance_sq_le {Z : Type*} [Fintype Z] (ρ : Z → Matrix n n ℂ)
    (hρ : ∀ z, (ρ z).PosSemidef) (htr : ∀ z, ∑ j, (hρ z).1.eigenvalues j = 1)
    (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hbar : (∑ z, (p z : ℂ) • ρ z).PosSemidef) :
    ∑ z, p z * hellingerDistance (hρ z).1 hbar.1 ^ 2 ≤
      ∑ l, Real.negMulLog (hbar.1.eigenvalues l) -
        ∑ z, p z * ∑ j, Real.negMulLog ((hρ z).1.eigenvalues j) := by
  let d : Z → n → ℝ := fun z l => ∑ j, eigenOverlap (hρ z).1 hbar.1 j l * (hρ z).1.eigenvalues j
  have hd_nonneg : ∀ z l, 0 ≤ d z l := fun z l => Finset.sum_nonneg fun j _ =>
    mul_nonneg (eigenOverlap_nonneg _ _ j l) ((hρ z).eigenvalues_nonneg j)
  have hd : ∀ l, ∑ z, p z * d z l = hbar.1.eigenvalues l := by
    intro l
    have h1 := conj_self_apply hbar.1 l
    have h2 : (hbar.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (∑ z, (p z : ℂ) • ρ z) *
        (hbar.1.eigenvectorUnitary : Matrix n n ℂ) = ∑ z, (p z : ℂ) •
          ((hbar.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ρ z *
            (hbar.1.eigenvectorUnitary : Matrix n n ℂ)) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h2, Matrix.sum_apply] at h1
    have h3 : ((∑ z, p z * d z l : ℝ) : ℂ) = (hbar.1.eigenvalues l : ℂ) := by
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, conj_apply_eq_sum (hρ z).1 hbar.1 l]
      simp only [d]
      push_cast
      rfl
    exact_mod_cast h3
  have hsupp : ∀ z, 0 < p z → ∀ j l, hbar.1.eigenvalues l = 0 →
      eigenOverlap (hρ z).1 hbar.1 j l * (hρ z).1.eigenvalues j = 0 := by
    intro z hz j l hl
    have h1 : ∑ z', p z' * d z' l = 0 := by rw [hd l, hl]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ =>
      mul_nonneg (hp z') (hd_nonneg z' l)).mp h1 z (Finset.mem_univ z)
    have h3 : d z l = 0 := (mul_eq_zero.mp h2).resolve_left hz.ne'
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => mul_nonneg (eigenOverlap_nonneg _ _ j' l)
      ((hρ z).eigenvalues_nonneg j')).mp h3 j (Finset.mem_univ j)
  have hν1 : ∑ l, hbar.1.eigenvalues l = 1 := by
    calc ∑ l, hbar.1.eigenvalues l = ∑ l, ∑ z, p z * d z l := by simp only [hd]
      _ = ∑ z, p z * ∑ l, d z l := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = ∑ z, p z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [d]
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, sum_eigenOverlap_right, one_mul, htr z, mul_one]
      _ = 1 := hsum
  have hD : ∀ z, relativeEntropy (hρ z).1 hbar.1 = ∑ j, (hρ z).1.eigenvalues j *
      Real.log ((hρ z).1.eigenvalues j) -
        ∑ l, d z l * Real.log (hbar.1.eigenvalues l) := by
    intro z
    simp only [relativeEntropy, mul_sub, Finset.sum_sub_distrib, d, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, sum_eigenOverlap_right, one_mul]
    · rw [Finset.sum_comm]
  calc ∑ z, p z * hellingerDistance (hρ z).1 hbar.1 ^ 2
      ≤ ∑ z, p z * relativeEntropy (hρ z).1 hbar.1 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rcases (hp z).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (hp z)
          rw [two_sub_two_mul_affinity (hρ z) hbar (htr z) hν1]
          exact relativeEntropy_ge (hρ z) hbar (htr z) (hsupp z h)
    _ = _ := by
        simp only [hD, mul_sub, Finset.sum_sub_distrib, Real.negMulLog, Finset.mul_sum]
        have h4 : ∑ z, ∑ l, p z * (d z l * Real.log (hbar.1.eigenvalues l)) =
            ∑ l, hbar.1.eigenvalues l * Real.log (hbar.1.eigenvalues l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← hd l, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [h4]
        simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
        ring

end B0077
