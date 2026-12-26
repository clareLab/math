module

public import B0139.Commutant.Spectral
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0139

open Module Finset Matrix
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {N : ℕ}

noncomputable def minorWeight {m : ℕ} (M : Matrix (Fin N) (Fin m) ℂ) (T : Finset (Fin N)) : ℝ :=
  if hT : T.card = m then ‖(M.submatrix (T.orderEmbOfFin hT) id).det‖ ^ 2 else 0

theorem minorWeight_nonneg {m : ℕ} (M : Matrix (Fin N) (Fin m) ℂ) (T : Finset (Fin N)) :
    0 ≤ minorWeight M T := by
  unfold minorWeight
  split_ifs
  · positivity
  · exact le_refl 0

theorem weightedMinorSum_eq {m : ℕ} (M : Matrix (Fin N) (Fin m) ℂ) (d : Fin N → ℝ) :
    weightedMinorSum M d = ∑ T, (∏ i ∈ T, d i) * minorWeight M T := by
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold minorWeight
  split_ifs <;> simp

omit [FiniteDimensional ℂ V] in
theorem sum_minorWeight_of_orthonormal (ψ : OrthonormalBasis (Fin N) ℂ V) {m : ℕ}
    {o : Fin m → V} (ho : Orthonormal ℂ o) :
    ∑ T, minorWeight (coordinateMatrix ψ o) T = 1 := by
  have h := gramDeterminant_eq_minorSum ψ o
  rw [gramDeterminant_orthonormal ho, weightedMinorSum_eq] at h
  simp only [Finset.prod_const_one, one_mul] at h
  exact h.symm

omit [FiniteDimensional ℂ V] in
theorem sum_minorWeight_mem (ψ : OrthonormalBasis (Fin N) ℂ V) {m : ℕ} {o : Fin m → V}
    (ho : Orthonormal ℂ o) (i : Fin N) :
    ∑ T, (if i ∈ T then minorWeight (coordinateMatrix ψ o) T else 0) =
      ∑ a, ‖inner ℂ (ψ i) (o a)‖ ^ 2 := by
  set M := coordinateMatrix ψ o
  set d : Fin N → ℝ := fun k => if k = i then 0 else 1
  have hprod : ∀ T : Finset (Fin N), (∏ k ∈ T, d k) = if i ∈ T then 0 else 1 := by
    intro T
    split_ifs with hi
    · exact Finset.prod_eq_zero hi (by simp [d])
    · exact Finset.prod_eq_one fun k hk => by
        simp only [d]
        rw [ite_eq_right]
        rintro rfl
        exact hi hk
  have hgram : (Mᴴ * Matrix.diagonal (fun k => (d k : ℂ)) * M) =
      1 + Matrix.replicateCol Unit (fun a => -conj (M i a)) *
        Matrix.replicateRow Unit (fun b => M i b) := by
    have h1 : Mᴴ * M = 1 := by
      have := gramMatrix_eq_of_inner (fun k => ψ k) (fun _ => 1) o o
        (fun a b => inner_eq_sum_orthonormalBasis ψ (o a) (o b))
      rw [gramMatrix_orthonormal ho] at this
      simpa using this.symm
    rw [← h1]
    ext a b
    have e : ∀ k, conj (M k a) * ((d k : ℝ) : ℂ) * M k b =
        conj (M k a) * M k b - if k = i then conj (M k a) * M k b else 0 := by
      intro k
      by_cases hk : k = i <;> simp [d, hk]
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, RCLike.star_def,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hdet : (Mᴴ * Matrix.diagonal (fun k => (d k : ℂ)) * M).det =
      1 - ((∑ a, ‖inner ℂ (ψ i) (o a)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hgram, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_sum]
    rw [sub_eq_add_neg]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 := RCLike.conj_mul (M i a)
    rw [mul_comm, h3]
    simp [M, coordinateMatrix]
  rw [det_conjTranspose_diagonal_mul, weightedMinorSum_eq] at hdet
  simp_rw [hprod] at hdet
  have hdet' : ∑ T, (if i ∈ T then (0 : ℝ) else 1) * minorWeight M T =
      1 - ∑ a, ‖inner ℂ (ψ i) (o a)‖ ^ 2 := by exact_mod_cast hdet
  have htot := sum_minorWeight_of_orthonormal ψ ho
  have hsplit : ∀ T, minorWeight M T = (if i ∈ T then minorWeight M T else 0) +
      (if i ∈ T then (0 : ℝ) else 1) * minorWeight M T := by
    intro T
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun T _ => hsplit T, Finset.sum_add_distrib, hdet'] at htot
  linarith

omit [FiniteDimensional ℂ V] in
theorem sum_minorWeight_mul_sum (ψ : OrthonormalBasis (Fin N) ℂ V) {m : ℕ} {o : Fin m → V}
    (ho : Orthonormal ℂ o) (ν : Fin N → ℝ) :
    ∑ T, (∑ k ∈ T, ν k) * minorWeight (coordinateMatrix ψ o) T =
      ∑ k, ν k * ∑ a, ‖inner ℂ (ψ k) (o a)‖ ^ 2 := by
  simp_rw [← sum_minorWeight_mem ψ ho, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun k => k ∈ T)]
  have e1 : ∀ k ∈ univ.filter (fun k => k ∈ T),
      ν k * minorWeight (coordinateMatrix ψ o) T =
        ν k * (if k ∈ T then minorWeight (coordinateMatrix ψ o) T else 0) := by
    intro k hk
    rw [ite_eq_left (Finset.mem_filter.1 hk).2]
  have e2 : ∀ k ∈ univ.filter (fun k => k ∉ T),
      ν k * (if k ∈ T then minorWeight (coordinateMatrix ψ o) T else 0) = 0 := by
    intro k hk
    rw [ite_eq_right (Finset.mem_filter.1 hk).2, mul_zero]
  rw [Finset.sum_congr rfl e2, Finset.sum_const_zero, add_zero, ← Finset.sum_congr rfl e1]
  congr 1
  ext k
  simp

theorem exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have := (abs_le.1 h).2
  linarith

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_spectralScaling_le (ψ : OrthonormalBasis (Fin N) ℂ V)
    (ν : Fin N → ℝ) {w : ℕ} (o : Fin w → V) (ho : Orthonormal ℂ o) (hw : 1 ≤ w) {s : ℝ}
    (hlev : ∑ k, ν k * ∑ a, ‖inner ℂ (ψ k) (o a)‖ ^ 2 = s) (hsq : ∑ k, ν k ^ 2 = s)
    (hs : s ≤ w) :
    gramDeterminant (fun a => spectralScaling ψ
      (fun k => (Real.exp (-(ν k) / (4 * w ^ 2)) : ℂ)) (o a)) ≤ 1 - s / (4 * w ^ 2) := by
  set t : ℝ := 1 / (4 * w ^ 2) with ht
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have htpos : 0 < t := by positivity
  have hs0 : 0 ≤ s := hsq ▸ Finset.sum_nonneg fun k _ => sq_nonneg (ν k)
  set M := coordinateMatrix ψ o
  have hG : gramDeterminant (fun a => spectralScaling ψ
      (fun k => (Real.exp (-(ν k) / (4 * w ^ 2)) : ℂ)) (o a)) =
      ∑ T, (∏ k ∈ T, Real.exp (-(ν k) / (4 * w ^ 2)) ^ 2) * minorWeight M T := by
    rw [gramDeterminant_eq_weightedMinorSum (fun k => ψ k)
      (fun k => ‖(Real.exp (-(ν k) / (4 * w ^ 2)) : ℂ)‖ ^ 2) _ o
      (fun a b => inner_spectralScaling_spectralScaling ψ _ (o a) (o b)), weightedMinorSum_eq]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h4tw : 4 * t * w ≤ 1 := by
    have e : 4 * t * w = 1 / w := by
      rw [ht]
      field_simp
    rw [e, div_le_one (by positivity)]
    exact hw'
  have h4t2 : 4 * t ^ 2 * (w * s) ≤ 1 := by
    have e1 : 4 * t ^ 2 * (w * s) ≤ 4 * t ^ 2 * (w * w) := by
      have : 0 ≤ 4 * t ^ 2 * w := by positivity
      nlinarith
    have e2 : 4 * t ^ 2 * (w * w) = (4 * t * w) * (t * w) := by ring
    have e3 : t * w ≤ 1 := by nlinarith
    have e4 : 0 ≤ t * w := by positivity
    nlinarith
  have hterm : ∀ T : Finset (Fin N), T.card = w →
      (∏ k ∈ T, Real.exp (-(ν k) / (4 * w ^ 2)) ^ 2) ≤
        1 - 2 * t * (∑ k ∈ T, ν k) + 4 * t ^ 2 * (w * s) := by
    intro T hT
    have hprod : (∏ k ∈ T, Real.exp (-(ν k) / (4 * w ^ 2)) ^ 2) =
        Real.exp (-(2 * t * ∑ k ∈ T, ν k)) := by
      have e : ∀ k ∈ T, Real.exp (-(ν k) / (4 * w ^ 2)) ^ 2 = Real.exp (-(2 * t * ν k)) := by
        intro k _
        rw [sq, ← Real.exp_add, ht]
        congr 1
        ring
      rw [Finset.prod_congr rfl e, ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hsqT : (∑ k ∈ T, ν k) ^ 2 ≤ w * s := by
      have h1 : (∑ k ∈ T, ν k) ^ 2 ≤ T.card * ∑ k ∈ T, ν k ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) ν
        simpa using this
      have h2 : ∑ k ∈ T, ν k ^ 2 ≤ s := by
        rw [← hsq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun k _ _ => sq_nonneg (ν k)
      rw [hT] at h1
      have : (w : ℝ) * ∑ k ∈ T, ν k ^ 2 ≤ w * s := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hx2 : (-(2 * t * ∑ k ∈ T, ν k)) ^ 2 ≤ 4 * t ^ 2 * (w * s) := by
      have : (-(2 * t * ∑ k ∈ T, ν k)) ^ 2 = 4 * t ^ 2 * (∑ k ∈ T, ν k) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsqT (by positivity)
    have hx : |-(2 * t * ∑ k ∈ T, ν k)| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith
    rw [hprod]
    have := exp_le_one_add_add_sq hx
    linarith
  have hterm' : ∀ T : Finset (Fin N),
      (∏ k ∈ T, Real.exp (-(ν k) / (4 * w ^ 2)) ^ 2) * minorWeight M T ≤
        (1 - 2 * t * (∑ k ∈ T, ν k) + 4 * t ^ 2 * (w * s)) * minorWeight M T := by
    intro T
    by_cases hT : T.card = w
    · exact mul_le_mul_of_nonneg_right (hterm T hT) (minorWeight_nonneg M T)
    · have : minorWeight M T = 0 := by
        unfold minorWeight
        rw [dite_eq_right hT]
      rw [this, mul_zero, mul_zero]
  rw [hG]
  refine (Finset.sum_le_sum fun T _ => hterm' T).trans ?_
  have hsum1 := sum_minorWeight_of_orthonormal ψ ho
  have hsum2 := sum_minorWeight_mul_sum ψ ho ν
  rw [hlev] at hsum2
  have e : ∑ T, (1 - 2 * t * (∑ k ∈ T, ν k) + 4 * t ^ 2 * (w * s)) * minorWeight M T =
      (1 + 4 * t ^ 2 * (w * s)) * ∑ T, minorWeight M T -
        2 * t * ∑ T, (∑ k ∈ T, ν k) * minorWeight M T := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [e, hsum1, hsum2]
  have hst : s / (4 * w ^ 2) = t * s := by
    rw [ht]
    ring
  rw [hst]
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 h4tw) htpos.le) hs0
  nlinarith

end B0139
