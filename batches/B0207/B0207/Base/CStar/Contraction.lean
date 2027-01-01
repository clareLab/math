module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

@[expose] public section

namespace B0207

open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
theorem map_star_pow_mul (ρ : A →ₚ[ℂ] ℂ) {u : A} (hρ : ∀ b, ρ (b * u) = ρ (star u * b))
    (k : ℕ) (c : A) : ρ (star (u ^ k) * c) = ρ (c * u ^ k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    calc ρ (star (u ^ (k + 1)) * c) = ρ (star u * (star (u ^ k) * c)) := by
          rw [pow_succ, star_mul, mul_assoc]
      _ = ρ (star (u ^ k) * (c * u)) := by rw [← hρ, mul_assoc]
      _ = ρ (c * u * u ^ k) := ih _
      _ = ρ (c * u ^ (k + 1)) := by rw [mul_assoc, ← pow_succ']

theorem re_map_star_mul_self_nonneg (ρ : A →ₚ[ℂ] ℂ) (x : A) : 0 ≤ (ρ (star x * x)).re :=
  (Complex.nonneg_iff.mp (ρ.map_nonneg (star_mul_self_nonneg x))).1

theorem map_star_mul_self_eq_re (ρ : A →ₚ[ℂ] ℂ) (x : A) :
    ρ (star x * x) = ((ρ (star x * x)).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (ρ.map_nonneg (star_mul_self_nonneg x))
  exact Complex.ext rfl (by simpa using h.2.symm)

theorem re_map_star_mul_self_le (ρ : A →ₚ[ℂ] ℂ) (x : A) :
    (ρ (star x * x)).re ≤ ‖x‖ ^ 2 * (ρ 1).re := by
  have h1 : ρ (star x * x) ≤ ρ (algebraMap ℝ A (‖x‖ ^ 2)) :=
    OrderHomClass.mono ρ (CStarAlgebra.star_mul_le_algebraMap_norm_sq x)
  have h2 : ρ (algebraMap ℝ A (‖x‖ ^ 2)) = ((‖x‖ ^ 2 : ℝ) : ℂ) * ρ 1 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Complex.coe_algebraMap,
      Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  rw [h2] at h1
  have h3 := (Complex.le_def.mp h1).1
  rwa [Complex.re_ofReal_mul] at h3

theorem map_star_mul_le_of_commute (ρ : A →ₚ[ℂ] ℂ) {u : A} (hu : ‖u‖ ≤ 1)
    (hρ : ∀ b, ρ (b * u) = ρ (star u * b)) (a : A) :
    ρ (star (a * u) * (a * u)) ≤ ρ (star a * a) := by
  set Q := (ρ (star a * a)).re with hQ
  set t : ℕ → ℝ := fun k => (ρ (star (a * u ^ 2 ^ k) * (a * u ^ 2 ^ k))).re with ht
  set M := ‖a‖ ^ 2 * (ρ 1).re with hM
  have hQ0 : 0 ≤ Q := re_map_star_mul_self_nonneg ρ a
  have ht0 : ∀ k, 0 ≤ t k := fun k => re_map_star_mul_self_nonneg ρ _
  have hsq : ∀ l : ℕ, ρ (star (a * u ^ l) * (a * u ^ l)) = ρ (star a * (a * u ^ (2 * l))) := by
    intro l
    calc ρ (star (a * u ^ l) * (a * u ^ l)) = ρ (star (u ^ l) * (star a * a * u ^ l)) := by
          simp only [star_mul, mul_assoc]
      _ = ρ (star a * a * u ^ l * u ^ l) := map_star_pow_mul ρ hρ l _
      _ = ρ (star a * (a * u ^ (2 * l))) := by rw [two_mul, pow_add, mul_assoc, mul_assoc]
  have hstep : ∀ k, t k ^ 2 ≤ Q * t (k + 1) := by
    intro k
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ρ a (a * u ^ 2 ^ (k + 1))
    have e1 : ρ (star a * (a * u ^ 2 ^ (k + 1))) = (t k : ℂ) := by
      rw [pow_succ, mul_comm (2 ^ k) 2, ← hsq, ht]
      exact map_star_mul_self_eq_re ρ _
    rw [e1, map_star_mul_self_eq_re ρ a, map_star_mul_self_eq_re ρ (a * u ^ 2 ^ (k + 1)),
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ht0 k), abs_of_nonneg hQ0,
      abs_of_nonneg (re_map_star_mul_self_nonneg ρ _)] at hcs
    exact hcs
  have hbound : ∀ k, t k ≤ M := by
    intro k
    refine (re_map_star_mul_self_le ρ _).trans ?_
    have hρ1 : 0 ≤ (ρ 1).re := by
      simpa using re_map_star_mul_self_nonneg ρ (1 : A)
    have hn : ‖a * u ^ 2 ^ k‖ ≤ ‖a‖ := by
      calc ‖a * u ^ 2 ^ k‖ ≤ ‖a‖ * ‖u ^ 2 ^ k‖ := norm_mul_le _ _
        _ ≤ ‖a‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
          calc ‖u ^ 2 ^ k‖ ≤ ‖u‖ ^ 2 ^ k := norm_pow_le' u (by positivity)
            _ ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
        _ = ‖a‖ := mul_one _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) hρ1
  have hmain : t 0 ≤ Q := by
    rcases hQ0.eq_or_lt with hQz | hQpos
    · have h := hstep 0
      rw [← hQz, zero_mul] at h
      have : t 0 = 0 := by nlinarith [ht0 0]
      rw [this]
      exact hQ0
    · by_contra hlt
      have hlt : Q < t 0 := not_le.mp hlt
      set r := t 0 / Q with hr
      have hr1 : 1 < r := by rw [hr, one_lt_div hQpos]; exact hlt
      have hpow : ∀ k, r ^ 2 ^ k ≤ t k / Q := by
        intro k
        induction k with
        | zero => simp [hr]
        | succ k ih =>
          calc r ^ 2 ^ (k + 1) = (r ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
            _ ≤ (t k / Q) ^ 2 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) ih 2
            _ ≤ t (k + 1) / Q := by
              rw [div_pow, div_le_div_iff₀ (pow_pos hQpos 2) hQpos]
              nlinarith [hstep k]
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / Q) hr1
      have h1 : r ^ n ≤ r ^ 2 ^ n := pow_le_pow_right₀ hr1.le (Nat.lt_two_pow_self).le
      have h2 : t n / Q ≤ M / Q := div_le_div_of_nonneg_right (hbound n) hQpos.le
      linarith [hpow n]
  have e0 : ρ (star (a * u) * (a * u)) = (t 0 : ℂ) := by
    rw [ht]
    simp only [pow_zero, pow_one]
    exact map_star_mul_self_eq_re ρ _
  rw [e0, map_star_mul_self_eq_re ρ a]
  exact Complex.real_le_real.mpr hmain

end B0207
