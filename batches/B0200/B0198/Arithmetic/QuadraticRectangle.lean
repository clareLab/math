module

public import B0198.Arithmetic.RectangleExponent
public import B0198.Arithmetic.RectangleWeight
public import B0198.Arithmetic.WeightedRectangle
public import B0198.Arithmetic.IdealCountDegree

public section

namespace B0198.Arithmetic

open scoped ComplexConjugate

universe u

theorem quadraticRectangle_of_smooth (h : Statements.SmoothRaySum.{u}) :
    Statements.QuadraticRectangle.{u} := by
  intro n c hc
  obtain ⟨D, hd, hD⟩ := idealCount_diagonal.{u} n
  obtain ⟨P, hp, hP⟩ := rectangle_correlation h n
  let J := P * 2 ^ (10 * (n + 1))
  have hj : 0 < J := by unfold J; positivity
  refine ⟨1 + c ^ 2 * D + c ^ 3 * J, by positivity, ?_⟩
  intro K _ _ hn A B C₀ ha hb hC r s χ u v hr hs hi hχ hne hu hv
  have ha' := one_pos.trans_le ha
  have hb' := one_pos.trans_le hb
  let M := (absoluteDiscriminant K * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀))
  let L := (1 + Real.log B) ^ n
  let W (I : IntegralIdeal K) := intervalWeight (idealNorm I / B)
  let f (i : Fin r) (I : IntegralIdeal K) := (χ i).value I.val
  let t := idealsUpTo K (3 * B)
  have hl : 0 ≤ L := pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hb)) _
  have hm : 0 ≤ M := Real.rpow_nonneg
    (mul_nonneg (zero_le_one.trans (one_le_absoluteDiscriminant K)) ha'.le) _
  have hw (I) : W I ∈ Set.Icc (0 : ℝ) 1 := ⟨intervalWeight.nonneg, intervalWeight.le_one⟩
  have ht : s ⊆ t := fun I hI => (mem_idealsUpTo (by positivity) I).mpr (by
    linarith [(hi I hI).2])
  have he (I) (hI : I ∈ s) : W I = 1 :=
    intervalWeight_one ⟨(one_le_div hb').mpr (hi I hI).1, (div_le_iff₀ hb').mpr (hi I hI).2⟩
  have ho (i j) (hij : i ≠ j) :
      ‖∑ I ∈ t, (W I : ℂ) * (f i I * conj (f j I))‖ ≤ J * M ^ 2 * Real.sqrt B := by
    refine (hP K hn B hb _ _ (hne i j hij) (hχ j).1).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    unfold J M
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rayBound_product n ha hC (hχ i).2 (hχ j).2) hp.le
  have hh := weighted_rectangle ht f u v W hu hv hw he (fun i => (χ i).norm_le_one)
    (by positivity) ho
  apply rectangle_sqrt ha' hb' hc hd hj hl hm
  refine hh.trans (mul_le_mul hs ?_ (by positivity) (by positivity))
  exact add_le_add (mul_le_mul hr (hD K hn B hb) (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _) (by positivity))

end B0198.Arithmetic
