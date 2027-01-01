module

public import B0198.Sums.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

private lemma energy {I T : Type} [Fintype I] [Fintype T]
    (f : I → T → ℂ) (u : I → ℂ) (W : T → ℝ) :
    ((∑ t, W t * ‖∑ i, u i * f i t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, u i * conj (u j) * ∑ t, (W t : ℂ) * (f i t * conj (f j t)) := by
  push_cast
  conv_rhs => rw [sum_comm]
  simp only [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intros
  ring

theorem rectangle_bound : Statements.Rectangle := by
  intro I T _ _ s f W U V L J hU hV hL hJ hW hs hd ho u v hu hv
  classical
  let g := fun t => ∑ i, u i * f i t
  have E : ∑ t, W t * ‖g t‖ ^ 2 ≤ U * L + U ^ 2 * J := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    unfold g
    rw [energy]
    have hn : (0 : ℝ) ≤ Fintype.card I := by positivity
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : I, (L + (Fintype.card I : ℝ) * J) := by
        apply sum_le_sum
        intro i _
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ j : I, ((if j = i then L else 0) + J) := by
            apply sum_le_sum
            intro j _
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            refine (mul_le_of_le_one_left (norm_nonneg _)
              ((mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans (hu j))).trans ?_
            split
            · subst j
              refine (norm_sum_le _ _).trans
                ((le_trans ?_ (hd i)).trans (le_add_of_nonneg_right hJ))
              apply sum_le_sum
              intro t _
              simp [abs_of_nonneg (hW t), sq]
            · rw [zero_add]
              exact ho i j (Ne.symm ‹j ≠ i›)
          _ = _ := by simp [sum_add_distrib]
      _ = (Fintype.card I : ℝ) * L + (Fintype.card I : ℝ) ^ 2 * J := by
        simp
        ring
      _ ≤ _ := by gcongr
  have sum_le : ∑ t ∈ s, ‖g t‖ ^ 2 ≤ ∑ t, W t * ‖g t‖ ^ 2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun t _ _ => mul_nonneg (hW t) (sq_nonneg _)))
    exact sum_le_sum fun t ht => le_mul_of_one_le_left (sq_nonneg _) (hs t ht)
  have first : ‖rectangle s f u v‖ ≤ ∑ j ∈ s, ‖g j‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hv j hj)
  refine (pow_le_pow_left₀ (norm_nonneg _) first 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  exact mul_le_mul hV (sum_le.trans E) (by positivity) ((Nat.cast_nonneg _).trans hV)

theorem repeated_rows : Statements.RepeatedRows := by
  intro I T _ s C _ t f hf
  classical
  let n := fun i => ∑ j : I, if t j = i then (1 : ℝ) else 0
  obtain ⟨i, _, hi⟩ := exists_max_image univ n univ_nonempty
  have hn : (Fintype.card I : ℝ) ≤ C * n i := by
    have h := sum_le_sum (s := univ) (fun j hj => hi j hj)
    unfold n at *
    rw [sum_comm] at h
    simpa using h
  let u := fun j => if t j = i then (1 : ℂ) else 0
  let v := fun j => if j ∈ s then conj (f i j) else 0
  refine ⟨u, v, fun j => ?_, fun j => ?_, ?_⟩
  · unfold u; split <;> simp
  · unfold v
    split
    · simp [hf i j ‹j ∈ s›]
    · simp
  have he : rectangle s (fun j => f (t j)) u v = ((s.card : ℝ) * n i : ℝ) := by
    unfold rectangle
    calc
      _ = ∑ _j ∈ s, (n i : ℂ) := by
        apply sum_congr rfl
        intro j hj
        unfold n
        rw [mul_sum, Complex.ofReal_sum]
        apply sum_congr rfl
        intro k _
        by_cases h : t k = i
        · simp [u, v, hj, h, mul_comm, Complex.mul_conj', hf i j hj]
        · simp [u, h]
      _ = _ := by simp
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have hC : 0 < C := NeZero.pos C
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < C)]
  nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) s.card)]

end B0198.Sums
