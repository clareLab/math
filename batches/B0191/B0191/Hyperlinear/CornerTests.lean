module

public import B0191.Hyperlinear.KazhdanCorners

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {G : Type} [Group G] {d : ℕ}

theorem unitary_difference_bound (V : UnitaryMatrix d) :
    ((4 : ℝ) • (1 : ComplexMatrix d) - star (V.val - 1) * (V.val - 1)).PosSemidef := by
  have he : (4 : ℝ) • (1 : ComplexMatrix d) = 1 + 1 + 1 + 1 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  have h : star (V.val + 1) * (V.val + 1) =
      (4 : ℝ) • (1 : ComplexMatrix d) - star (V.val - 1) * (V.val - 1) := by
    rw [he, star_add, star_sub, star_one, add_mul, sub_mul, mul_add, mul_sub,
      V.property.1, one_mul, one_mul, mul_one]
    abel
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def modelError (F : Finset G) (V : G → UnitaryMatrix d) (p : ComplexMatrix d) : ℝ :=
  ∑ g ∈ F, ∑ h ∈ F,
    (‖matrixVector (((V (g * h)).val - (V g).val * (V h).val) * p)‖ ^ 2 +
      ‖matrixVector (p * ((V (g * h)).val - (V g).val * (V h).val))‖ ^ 2)

theorem modelError_nonneg (F : Finset G) (V : G → UnitaryMatrix d) (p : ComplexMatrix d) :
    0 ≤ modelError F V p := by
  unfold modelError
  positivity

theorem modelError_sum {m : ℕ} (e : Fin m → ComplexMatrix d)
    (he : ∀ i, star (e i) = e i) {B : ℝ}
    (hu : ∀ X, (∑ i, ‖matrixVector (X * e i)‖ ^ 2) ≤ B * ‖matrixVector X‖ ^ 2)
    (F : Finset G) (V : G → UnitaryMatrix d) :
    (∑ i, modelError F V (e i)) ≤ B * modelError F V 1 := by
  have hl (X : ComplexMatrix d) :
      (∑ i, ‖matrixVector (e i * X)‖ ^ 2) ≤ B * ‖matrixVector X‖ ^ 2 := by
    have hh (i : Fin m) : ‖matrixVector (e i * X)‖ = ‖matrixVector (star X * e i)‖ := by
      rw [← matrixVector_star_norm, star_mul, he i]
    simp_rw [hh]
    simpa only [matrixVector_star_norm] using hu (star X)
  unfold modelError
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [Finset.sum_add_distrib, mul_add, mul_one, one_mul]
  exact add_le_add (hu _) (hl _)

theorem UnitaryModel.tendsto_modelError (U : UnitaryModel G) (F : Finset G) :
    Tendsto (fun n => modelError F (U.unitary n) 1) (hyperfilter ℕ) (𝓝 0) := by
  have ht (g h : G) := ((U.multiplicative g h).pow 2).add ((U.multiplicative g h).pow 2)
  simpa [modelError] using tendsto_finsetSum F fun g _ =>
    tendsto_finsetSum F fun h _ => ht g h

theorem exists_large_corner {ι : Type} [Fintype ι] (w z a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, z i ≤ 4 * w i)
    (hw' : ∑ i, w i ≤ 17) (hz' : 19 / 10 < ∑ i, z i)
    {ε : ℝ} (hε : 0 < ε) (ha' : ∑ i, a i ≤ ε / 40) :
    ∃ i, 0 < w i ∧ w i / 10 ≤ z i ∧ a i ≤ ε * w i := by
  by_contra! h
  have h₀ (i : ι) : ε * z i ≤ ε / 10 * w i + 4 * a i := by
    by_cases hw₀ : 0 < w i
    · by_cases hi : w i / 10 ≤ z i
      · linarith only [mul_le_mul_of_nonneg_left (hz i) hε.le, h i hw₀ hi,
          mul_pos hε hw₀]
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hi) hε.le, ha i]
    have := (hw i).antisymm (le_of_not_gt hw₀)
    linarith only [mul_le_mul_of_nonneg_left (hz i) hε.le, ha i, congrArg (ε * ·) this]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₀ i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  linarith only [ht, ha', hε, mul_le_mul_of_nonneg_left hw' hε.le,
    mul_lt_mul_of_pos_left hz' hε]

end

end B0191
