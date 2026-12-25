module

public import B0127.Ultraproduct.Lifting
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace B0127

open scoped ComplexOrder Matrix

variable {N : ℕ}

theorem conjTranspose_single_one (i j : Fin N) :
    (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2]

theorem norm_single_le (i j : Fin N) : ‖toM.symm (Matrix.single i j (1 : ℂ))‖ ≤ 1 := by
  have hP : IsStarProjection (toM.symm (Matrix.single j j (1 : ℂ))) := by
    refine ⟨?_, ?_⟩
    · show _ * _ = _
      rw [← map_mul, Matrix.single_mul_single_same, mul_one]
    · show star _ = _
      rw [← map_star]
      exact congrArg toM.symm (conjTranspose_single_one j j)
  have h1 := IsStarProjection.norm_le _ hP
  have h2 : star (toM.symm (Matrix.single i j (1 : ℂ))) * toM.symm (Matrix.single i j 1) =
      toM.symm (Matrix.single j j 1) := by
    rw [← map_star, ← map_mul]
    exact congrArg toM.symm (by rw [Matrix.star_eq_conjTranspose, conjTranspose_single_one,
      Matrix.single_mul_single_same, mul_one])
  have h3 := CStarRing.norm_star_mul_self (x := toM.symm (Matrix.single i j (1 : ℂ)))
  rw [h2] at h3
  nlinarith [norm_nonneg (toM.symm (Matrix.single i j (1 : ℂ)))]

theorem eq_sum_single (T : Mat N) :
    T = ∑ i, ∑ j, T i j • toM.symm (Matrix.single i j (1 : ℂ)) := by
  calc T = toM.symm (toM T) := (toM.symm_apply_apply T).symm
    _ = toM.symm (∑ i, ∑ j, T i j • Matrix.single i j (1 : ℂ)) := by
        congr 1
        conv_lhs => rw [Matrix.matrix_eq_sum_single (toM T)]
        simp only [Matrix.smul_single, smul_eq_mul, mul_one]
        rfl
    _ = _ := by simp only [map_sum, map_smul]

theorem norm_le_sum_norm (T : Mat N) : ‖T‖ ≤ ∑ i, ∑ j, ‖T i j‖ := by
  conv_lhs => rw [eq_sum_single T]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_single_le i j) (norm_nonneg _)).trans (le_of_eq
    (mul_one _))

theorem norm_sq_le_frobenius (T : Mat N) :
    ‖T‖ ^ 2 ≤ (N : ℝ) ^ 4 * ∑ i, ∑ j, ‖T j i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : T = 0 := CStarMatrix.ext fun i => i.elim0
    simp [this]
  have hne : (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), by simp⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image _ (fun q : Fin N × Fin N => ‖T q.1 q.2‖) hne
  have hb : ∀ i j, ‖T i j‖ ≤ ‖T q.1 q.2‖ := fun i j => hq (i, j) (by simp)
  have h1 : ‖T‖ ≤ (N : ℝ) ^ 2 * ‖T q.1 q.2‖ := by
    refine (norm_le_sum_norm T).trans ?_
    calc ∑ i, ∑ j, ‖T i j‖ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ‖T q.1 q.2‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
      _ = (N : ℝ) ^ 2 * ‖T q.1 q.2‖ := by simp [Finset.sum_const, sq, mul_assoc]
  have h2 : ‖T q.1 q.2‖ ^ 2 ≤ ∑ i, ∑ j, ‖T j i‖ ^ 2 := by
    have e1 : ‖T q.1 q.2‖ ^ 2 ≤ ∑ j, ‖T j q.2‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖T j q.2‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ q.1)
    exact e1.trans (Finset.single_le_sum (f := fun i => ∑ j, ‖T j i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ q.2))
  have h0 : 0 ≤ ‖T‖ := norm_nonneg _
  calc ‖T‖ ^ 2 ≤ ((N : ℝ) ^ 2 * ‖T q.1 q.2‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (N : ℝ) ^ 4 * ‖T q.1 q.2‖ ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 4 * ∑ i, ∑ j, ‖T j i‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem norm_le_of_trace_pow_le (A : Matrix (Fin N) (Fin N) ℂ) {h : ℝ} (hh : 0 ≤ h) (j : ℕ)
    (hA : (N : ℝ) ^ 4 * (Matrix.trace ((Aᴴ * A) ^ (2 ^ (j + 1)))).re ≤ h ^ (2 ^ (j + 2))) :
    ‖toM.symm A‖ ≤ h := by
  set X := toM.symm A
  have hS : IsSelfAdjoint (star X * X) := IsSelfAdjoint.star_mul_self X
  have hSX : ‖star X * X‖ = ‖X‖ * ‖X‖ := CStarRing.norm_star_mul_self
  set T := (star X * X) ^ (2 ^ j)
  have hT : ‖T‖ = ‖X‖ ^ (2 ^ (j + 1)) := by
    rw [hS.norm_pow_two_pow, hSX, ← sq, ← pow_mul, pow_succ, mul_comm]
  have hTT : star T * T = (star X * X) ^ (2 ^ (j + 1)) := by
    rw [(hS.pow _).star_eq, ← pow_add, pow_succ, mul_two]
  have hF := norm_sq_le_frobenius T
  have e3 : (Aᴴ * A) ^ (2 ^ (j + 1)) = toM (star T * T) := by
    rw [hTT, map_pow, map_mul, map_star, StarAlgEquiv.apply_symm_apply,
      Matrix.star_eq_conjTranspose]
  have e4 : (Matrix.trace (toM (star T * T))).re = ∑ i, ∑ j, ‖T j i‖ ^ 2 := by
    have := congrArg Complex.re (trace_star_mul_self T)
    rw [Complex.ofReal_re] at this
    exact this
  rw [← e4, ← e3, hT, ← pow_mul, show 2 ^ (j + 1) * 2 = 2 ^ (j + 2) by ring] at hF
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hh (by positivity)).mp (hF.trans hA)

theorem re_trace_pow_le (A : Matrix (Fin N) (Fin N) ℂ) {k : ℕ} (hk : 0 < k) :
    (Matrix.trace ((Aᴴ * A) ^ k)).re ≤ N * ‖toM.symm A‖ ^ (2 * k) := by
  set X := toM.symm A
  have hSX : ‖star X * X‖ = ‖X‖ * ‖X‖ := CStarRing.norm_star_mul_self
  have e : (Aᴴ * A) ^ k = toM ((star X * X) ^ k) := by
    rw [map_pow, map_mul, map_star, StarAlgEquiv.apply_symm_apply, Matrix.star_eq_conjTranspose]
  have hb : ∀ i, ((Aᴴ * A) ^ k) i i ∈ {z : ℂ | z.re ≤ ‖X‖ ^ (2 * k)} := fun i => by
    show (((Aᴴ * A) ^ k) i i).re ≤ ‖X‖ ^ (2 * k)
    rw [e]
    calc _ ≤ ‖toM ((star X * X) ^ k) i i‖ := Complex.re_le_norm _
      _ ≤ ‖(star X * X) ^ k‖ := CStarMatrix.norm_entry_le_norm
      _ ≤ ‖star X * X‖ ^ k := norm_pow_le' _ hk
      _ = ‖X‖ ^ (2 * k) := by rw [hSX, ← sq, ← pow_mul]
  rw [Matrix.trace, Complex.re_sum]
  calc ∑ i, (((Aᴴ * A) ^ k) i i).re ≤ ∑ _i : Fin N, ‖X‖ ^ (2 * k) :=
        Finset.sum_le_sum fun i _ => hb i
    _ = N * ‖X‖ ^ (2 * k) := by simp

end B0127
