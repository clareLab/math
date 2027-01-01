module

public import B0198.Arithmetic.EulerLog
public import B0198.Arithmetic.JointReciprocals

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem harmonicSum_lower (K : Type*) [Field K] [NumberField K] :
    ∃ a : ℝ, 0 < a ∧ ∀ Y : ℝ, 1 ≤ Y →
      a * Real.log Y ≤ ‖harmonicSum (fun _ : IntegralIdeal K => 1) Y‖ := by
  obtain ⟨a, ha, hl⟩ := squarefree_harmonic_lower K
  refine ⟨a, ha, fun Y hy => (hl Y hy).trans ?_⟩
  rw [← harmonicSum_floor, harmonicSum]
  simp only [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun I _ _ => (inv_pos.mpr (idealNorm_pos I)).le)).trans (le_abs_self _)

theorem negativeReciprocals_sharp (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ χ : RayCharacter K, χ.Nonprincipal → χ.Quadratic →
      ∀ Y : ℝ, 1 < Y →
        Real.log (Real.log Y) - C - Real.log (1 + Real.log (idealNorm χ.modulus)) -
          excludedReciprocals χ.modulus ≤
            2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y := by
  obtain ⟨a, ha, hl⟩ := harmonicSum_lower K
  obtain ⟨b, hb, hu⟩ := harmonicSum_ray K
  let D := ∑' I : IntegralIdeal K, (idealNorm I ^ 2)⁻¹
  refine ⟨|Real.log a| + |Real.log b| + 4 * |D| + 1, by positivity, fun χ hχ hq Y hy => ?_⟩
  let M := idealNorm χ.modulus
  let B := b * (1 + Real.log M)
  have hm := Real.log_nonneg (one_le_idealNorm χ.modulus)
  have hm' : 0 < 1 + Real.log M := add_pos_of_pos_of_nonneg one_pos hm
  have hp := Real.log_pos hy
  have hs : ∀ X : ℝ, 0 ≤ X → X ≤ Y →
      ‖harmonicSum (primePart χ (primesUpTo K Y)) X‖ ≤ B := by
    intro X hx hxy
    refine le_trans (le_of_eq (congrArg norm ?_)) (hu χ hχ X)
    apply sum_congr rfl
    intro I hi
    rw [primePart_eq χ (((mem_idealsUpTo hx I).mp hi).trans hxy)]
  have he := (hl _ hy.le).trans (harmonicSum_euler_bound χ _ (mul_pos hb hm') hs Y
    (zero_le_one.trans hy.le) le_rfl)
  have hh := Real.log_le_log (mul_pos ha hp) he
  have ht := prod_pos (s := primesUpTo K Y) (fun p _ => eulerRatio_pos χ p)
  rw [Real.log_mul ha.ne' hp.ne', Real.log_mul (mul_pos hb hm').ne' ht.ne',
    Real.log_mul hb.ne' hm'.ne'] at hh
  have hv := log_eulerProduct_le hq Y
  unfold M at hh
  unfold D
  linarith only [hh, hv, neg_abs_le (Real.log a), le_abs_self (Real.log b), le_abs_self D]

theorem one_le_absoluteDiscriminant (K : Type*) [Field K] [NumberField K] :
    1 ≤ absoluteDiscriminant K := by
  unfold absoluteDiscriminant
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))

theorem log_modulus_mono {M D : ℝ} (hm : 1 ≤ M) (hd : 1 ≤ D) :
    Real.log (1 + Real.log M) ≤ Real.log (1 + Real.log (D * M)) := by
  have hp := one_pos.trans_le hm
  exact Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hm))
    (add_le_add le_rfl (Real.log_le_log hp (le_mul_of_one_le_left hp.le hd)))

theorem negativeReciprocalsDegree : Statements.NegativeReciprocalsDegree := by
  intro K _ _
  obtain ⟨C, hc, h⟩ := negativeReciprocals_sharp K
  refine ⟨C, hc, fun χ hχ hq Y hy => ?_⟩
  have hd : 1 ≤ 2 * absoluteDiscriminant K := by linarith [one_le_absoluteDiscriminant K]
  have hm := one_le_idealNorm χ.modulus
  have hu := log_modulus_mono hm hd
  have hn : (1 : ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  have hp : 0 ≤ Real.log (1 + Real.log (idealNorm χ.modulus)) :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.log_nonneg hm))
  linarith only [hu.trans (le_mul_of_one_le_left (hp.trans hu) hn), h χ hχ hq Y (by linarith)]

theorem negativeReciprocals : Statements.NegativeReciprocals := by
  intro K _ _
  obtain ⟨C, hc, h⟩ := negativeReciprocals_sharp K
  refine ⟨C + 1, by positivity, fun χ hχ hq Y hy => ?_⟩
  have hm := one_le_idealNorm χ.modulus
  have hu := log_modulus_mono hm (show (1 : ℝ) ≤ 2 by norm_num)
  have hp : 0 ≤ Real.log (1 + Real.log (idealNorm χ.modulus)) :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.log_nonneg hm))
  linarith only [hu, mul_nonneg hc.le (hp.trans hu), h χ hχ hq Y (by linarith)]

theorem jointReciprocals : Statements.JointReciprocals :=
  jointReciprocals_of_negative negativeReciprocals

end B0198.Arithmetic
