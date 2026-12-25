module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

namespace B0127

open scoped ComplexOrder

abbrev Mat (n : ℕ) : Type := CStarMatrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

noncomputable def ntrace (X : Mat n) : ℂ :=
  Matrix.trace (show Matrix (Fin n) (Fin n) ℂ from X) / n

noncomputable def hsNormSq (X : Mat n) : ℝ :=
  (Matrix.trace (show Matrix (Fin n) (Fin n) ℂ from star X * X)).re / (n : ℝ)

theorem trace_eq_sum (X : Mat n) :
    Matrix.trace (show Matrix (Fin n) (Fin n) ℂ from X) = ∑ i, X i i := rfl

theorem trace_star_mul_self (X : Mat n) :
    Matrix.trace (show Matrix (Fin n) (Fin n) ℂ from star X * X) =
      ((∑ i, ∑ j, ‖X j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_eq_sum (star X * X)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CStarMatrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CStarMatrix.star_apply, Complex.star_def, Complex.conj_mul']

theorem hsNormSq_eq (X : Mat n) : hsNormSq X = (∑ i, ∑ j, ‖X j i‖ ^ 2) / n := by
  rw [hsNormSq, trace_star_mul_self, Complex.ofReal_re]

theorem hsNormSq_nonneg (X : Mat n) : 0 ≤ hsNormSq X := by
  rw [hsNormSq_eq]
  positivity

theorem hsNormSq_zero : hsNormSq (0 : Mat n) = 0 := by
  simp [hsNormSq_eq]

theorem hsNormSq_eq_zero_iff (hn : n ≠ 0) (X : Mat n) : hsNormSq X = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ hsNormSq_zero⟩
  rw [hsNormSq_eq, div_eq_zero_iff] at h
  rcases h with h | h
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h
    refine CStarMatrix.ext fun j i => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa using h2
  · exact absurd (by exact_mod_cast h) hn

theorem hsNormSq_star (X : Mat n) : hsNormSq (star X) = hsNormSq X := by
  rw [hsNormSq_eq, hsNormSq_eq, Finset.sum_comm]
  simp only [CStarMatrix.star_apply, norm_star]

theorem hsNormSq_smul (c : ℂ) (X : Mat n) : hsNormSq (c • X) = ‖c‖ ^ 2 * hsNormSq X := by
  have h : ∀ i j, ‖(c • X) j i‖ ^ 2 = ‖c‖ ^ 2 * ‖X j i‖ ^ 2 := fun i j => by
    rw [show (c • X) j i = c * X j i from rfl, norm_mul, mul_pow]
  simp only [hsNormSq_eq, h, ← Finset.mul_sum, mul_div_assoc]

theorem hsNormSq_neg (X : Mat n) : hsNormSq (-X) = hsNormSq X := by
  have h : ∀ i j, ‖(-X) j i‖ ^ 2 = ‖X j i‖ ^ 2 := fun i j => by
    rw [show (-X) j i = -X j i from rfl, norm_neg]
  simp only [hsNormSq_eq, h]

theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem hsNormSq_add_le (X Y : Mat n) :
    hsNormSq (X + Y) ≤ 2 * hsNormSq X + 2 * hsNormSq Y := by
  simp only [hsNormSq_eq]
  calc (∑ i, ∑ j, ‖(X + Y) j i‖ ^ 2) / n
      ≤ (∑ i, ∑ j, (2 * ‖X j i‖ ^ 2 + 2 * ‖Y j i‖ ^ 2)) / n := by
        gcongr with i _ j _
        exact norm_add_sq_le _ _
    _ = 2 * ((∑ i, ∑ j, ‖X j i‖ ^ 2) / n) + 2 * ((∑ i, ∑ j, ‖Y j i‖ ^ 2) / n) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

theorem hsNormSq_sub_le (X Y : Mat n) :
    hsNormSq (X - Y) ≤ 2 * hsNormSq X + 2 * hsNormSq Y := by
  rw [sub_eq_add_neg, ← hsNormSq_neg Y]
  exact hsNormSq_add_le X (-Y)

noncomputable def traceRe (A : Mat n) : ℝ :=
  (Matrix.trace (show Matrix (Fin n) (Fin n) ℂ from A)).re

theorem traceRe_add (A B : Mat n) : traceRe (A + B) = traceRe A + traceRe B := by
  simp only [traceRe, trace_eq_sum, ← Complex.add_re, ← Finset.sum_add_distrib]
  rfl

theorem traceRe_ofReal_smul (r : ℝ) (A : Mat n) : traceRe ((r : ℂ) • A) = r * traceRe A := by
  simp only [traceRe, trace_eq_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((r : ℂ) • A) i i = (r : ℂ) * A i i from rfl, Complex.re_ofReal_mul]

theorem traceRe_star_mul_self (A : Mat n) : traceRe (star A * A) = n * hsNormSq A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [traceRe, trace_eq_sum]
  rw [hsNormSq, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  rfl

theorem traceRe_star_mul_self_nonneg (A : Mat n) : 0 ≤ traceRe (star A * A) := by
  rw [traceRe_star_mul_self]
  exact mul_nonneg (Nat.cast_nonneg n) (hsNormSq_nonneg A)

theorem traceRe_zero : traceRe (0 : Mat n) = 0 := by
  simp only [traceRe, trace_eq_sum]
  simp

theorem traceRe_nonneg_of_mem_closure {p : Mat n}
    (hp : p ∈ AddSubmonoid.closure (Set.range fun s : Mat n => star s * s)) :
    0 ≤ traceRe p := by
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact traceRe_star_mul_self_nonneg s
  | zero => exact traceRe_zero.ge
  | add x y _ _ hx hy =>
    rw [traceRe_add]
    exact add_nonneg hx hy

theorem hsNormSq_mul_le (X Y : Mat n) : hsNormSq (X * Y) ≤ ‖X‖ ^ 2 * hsNormSq Y := by
  let _ := CStarAlgebra.spectralOrder (Mat n)
  let _ := CStarAlgebra.spectralOrderedRing (Mat n)
  have h1 := CStarAlgebra.star_left_conjugate_le_norm_smul Y (star X * X)
  obtain ⟨p, hp, hpe⟩ := (StarOrderedRing.le_iff _ _).mp h1
  have hp0 := traceRe_nonneg_of_mem_closure hp
  have h3 : traceRe (‖star X * X‖ • (star Y * Y)) = ‖star X * X‖ * traceRe (star Y * Y) := by
    simp only [traceRe, trace_eq_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (‖star X * X‖ • (star Y * Y) i i).re = _
    simp
  have h4 : ‖star X * X‖ * traceRe (star Y * Y) =
      traceRe (star Y * (star X * X) * Y) + traceRe p := by
    rw [← traceRe_add]
    exact h3.symm.trans (congrArg traceRe hpe)
  have h5 : star Y * (star X * X) * Y = star (X * Y) * (X * Y) := by
    rw [star_mul]
    noncomm_ring
  rw [h5, traceRe_star_mul_self, traceRe_star_mul_self] at h4
  have h7 : ‖X‖ * ‖X‖ * (n * hsNormSq Y) = n * hsNormSq (X * Y) + traceRe p :=
    (congrArg (· * ((n : ℝ) * hsNormSq Y)) (CStarRing.norm_star_mul_self (x := X))).symm.trans h4
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hsNormSq]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (n : ℝ) * hsNormSq (X * Y) ≤ n * (‖X‖ ^ 2 * hsNormSq Y) := by nlinarith
  exact le_of_mul_le_mul_left h6 hn'

theorem hsNormSq_mul_le' (X Y : Mat n) : hsNormSq (X * Y) ≤ hsNormSq X * ‖Y‖ ^ 2 := by
  rw [← hsNormSq_star (X * Y), star_mul, ← hsNormSq_star X, ← norm_star Y, mul_comm]
  exact hsNormSq_mul_le _ _

theorem ntrace_add (X Y : Mat n) : ntrace (X + Y) = ntrace X + ntrace Y := by
  simp only [ntrace, trace_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  rfl

theorem ntrace_neg (X : Mat n) : ntrace (-X) = -ntrace X := by
  simp only [ntrace, trace_eq_sum, ← neg_div, ← Finset.sum_neg_distrib]
  rfl

theorem ntrace_sub (X Y : Mat n) : ntrace (X - Y) = ntrace X - ntrace Y := by
  rw [sub_eq_add_neg, ntrace_add, ntrace_neg, ← sub_eq_add_neg]

theorem ntrace_smul (c : ℂ) (X : Mat n) : ntrace (c • X) = c * ntrace X := by
  simp only [ntrace, trace_eq_sum, mul_div_assoc', Finset.mul_sum]
  rfl

theorem ntrace_mul_comm (X Y : Mat n) : ntrace (X * Y) = ntrace (Y * X) := by
  unfold ntrace
  congr 1
  exact Matrix.trace_mul_comm (show Matrix (Fin n) (Fin n) ℂ from X) Y

theorem ntrace_one (hn : n ≠ 0) : ntrace (1 : Mat n) = 1 := by
  simp only [ntrace, trace_eq_sum, CStarMatrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hn)

theorem ntrace_star_mul_self (X : Mat n) : ntrace (star X * X) = (hsNormSq X : ℂ) := by
  rw [ntrace, trace_star_mul_self, hsNormSq_eq]
  push_cast
  rfl

theorem norm_ntrace_le (X : Mat n) : ‖ntrace X‖ ≤ ‖X‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ntrace]
  rw [ntrace, trace_eq_sum, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hn)]
  calc ‖∑ i, X i i‖ ≤ ∑ i : Fin n, ‖X i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖X‖ := Finset.sum_le_sum fun i _ => CStarMatrix.norm_entry_le_norm
    _ = ‖X‖ * n := by simp [mul_comm]

theorem norm_ntrace_sq_le (X : Mat n) : ‖ntrace X‖ ^ 2 ≤ hsNormSq X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ntrace, hsNormSq]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ‖∑ i, X i i‖ ^ 2 ≤ n * ∑ i, ‖X i i‖ ^ 2 := by
    calc ‖∑ i, X i i‖ ^ 2 ≤ (∑ i, ‖X i i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ : Finset (Fin n)).card * ∑ i, ‖X i i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = n * ∑ i, ‖X i i‖ ^ 2 := by simp
  have h2 : ∑ i, ‖X i i‖ ^ 2 ≤ ∑ i, ∑ j, ‖X j i‖ ^ 2 := Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => ‖X j i‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  rw [hsNormSq_eq, ntrace, trace_eq_sum, norm_div, Complex.norm_natCast, div_pow,
    div_le_div_iff₀ (by positivity) hn']
  nlinarith [mul_le_mul_of_nonneg_right h1 hn'.le,
    mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ n * n)]

end B0127
