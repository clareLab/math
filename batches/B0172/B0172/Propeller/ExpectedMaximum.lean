module

public import B0172.Propeller.Attainment
public import B0172.Propeller.Duality
public import B0172.Propeller.FewCells

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem integral_maxInner_sq_le_of_maximal {j c : ℕ} [NeZero j] (hjc : j ≤ c)
    {B : Fin c → Set (EuclideanSpace ℝ (Fin n))}
    (hmax : ∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin n)), IsPartition B' →
      ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2)
    (w : Fin j → EuclideanSpace ℝ (Fin n)) :
    (∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      (∑ m, ‖moment (B m)‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
  have hV := isPartition_argmaxCell w
  have hext := hmax _ (isPartition_extend hV (Fin.castLEEmb hjc))
  rw [sum_extend (Fin.castLEEmb hjc) (fun s ↦ ‖moment s‖ ^ 2) norm_moment_empty] at hext
  rw [← sum_inner_moment_argmaxCell]
  have h1 : |∑ i, ⟪w i, moment (argmaxCell w i)⟫| ≤ ∑ i, ‖w i‖ * ‖moment (argmaxCell w i)‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖w i‖)
    (fun i ↦ ‖moment (argmaxCell w i)‖)
  calc (∑ i, ⟪w i, moment (argmaxCell w i)⟫) ^ 2
      = |∑ i, ⟪w i, moment (argmaxCell w i)⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, ‖w i‖ * ‖moment (argmaxCell w i)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖moment (argmaxCell w i)‖ ^ 2 := h2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ m, ‖moment (B m)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hext (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    _ = _ := mul_comm _ _

theorem maxInner_succAbove {m : ℕ} [NeZero m] (z : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (i : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    maxInner z x = max ⟪z i, x⟫ (maxInner (fun j ↦ z (i.succAbove j)) x) := by
  refine le_antisymm (maxInner_le fun j ↦ ?_) (max_le (inner_le_maxInner z x i)
    (maxInner_le fun j ↦ inner_le_maxInner z x _))
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨l, h⟩
  · rw [h]
    exact le_max_left _ _
  · rw [h]
    exact (inner_le_maxInner (fun j ↦ z (i.succAbove j)) x l).trans (le_max_right _ _)

theorem maxInner_add_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → EuclideanSpace ℝ (Fin n)) (c x : EuclideanSpace ℝ (Fin n)) :
    maxInner (fun j ↦ v j + c) x = maxInner v x + ⟪c, x⟫ := by
  refine le_antisymm (maxInner_le fun j ↦ ?_) ?_
  · rw [inner_add_left]
    linarith [inner_le_maxInner v x j]
  · obtain ⟨j, hj⟩ := exists_maxInner_eq v x
    rw [hj]
    have h := inner_le_maxInner (fun j ↦ v j + c) x j
    simp only [inner_add_left] at h
    linarith

theorem sub_sqrt_le_integral_posPart {m : ℕ} [NeZero m]
    {B : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin n))} (hB : IsPartition B)
    (hmax : ∀ B' : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin n)), IsPartition B' →
      ∑ l, ‖moment (B' l)‖ ^ 2 ≤ ∑ l, ‖moment (B l)‖ ^ 2) (i : Fin (m + 1)) :
    (∑ l, ‖moment (B l)‖ ^ 2) - √(∑ l, ‖moment (B l)‖ ^ 2) *
        √(∑ l, ‖moment (B l)‖ ^ 2 - (m + 1) / m * ‖moment (B i)‖ ^ 2) ≤
      ∫ x, max (⟪moment (B i), x⟫ - maxInner (fun j ↦ moment (B (i.succAbove j))) x) 0
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set F := ∑ l, ‖moment (B l)‖ ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hEz : ∫ x, maxInner (fun l ↦ moment (B l)) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      F := by
    have h := integral_maxInner_sq_le_of_maximal le_rfl hmax fun l ↦ moment (B l)
    have hge := sum_norm_moment_sq_le_expectedMaximum hB
    have hnn := expectedMaximum_nonneg fun l ↦ moment (B l)
    rw [expectedMaximum] at hge hnn
    refine le_antisymm ?_ hge
    nlinarith
  set M : EuclideanSpace ℝ (Fin n) → ℝ := maxInner fun j ↦ moment (B (i.succAbove j)) with hM
  have hpt : ∀ x, max (⟪moment (B i), x⟫ - M x) 0 =
      maxInner (fun l ↦ moment (B l)) x - M x := fun x ↦ by
    have e := maxInner_succAbove (fun l ↦ moment (B l)) i x
    rw [e, ← hM]
    rcases le_total ⟪moment (B i), x⟫ (M x) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_right h, sub_self]
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_left h]
  have hint : ∫ x, max (⟪moment (B i), x⟫ - M x) 0 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      F - ∫ x, M x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp_rw [hpt]
    rw [integral_sub (integrable_maxInner _) (integrable_maxInner _), hEz]
  set c : EuclideanSpace ℝ (Fin n) := (1 / (m : ℝ)) • moment (B i) with hc
  have hMw : ∫ x, M x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, maxInner (fun j ↦ moment (B (i.succAbove j)) + c) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp_rw [maxInner_add_const]
    rw [integral_add (integrable_maxInner _) (integrable_inner_stdGaussian c),
      integral_inner integrable_id_stdGaussian, integral_id_stdGaussian, inner_zero_right,
      add_zero]
  have hsumσ : ∑ j, moment (B (i.succAbove j)) = -moment (B i) := by
    have h := sum_moment hB
    rw [Fin.sum_univ_succAbove _ i] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  have hsq : ∑ j, ‖moment (B (i.succAbove j))‖ ^ 2 = F - ‖moment (B i)‖ ^ 2 := by
    rw [hF, Fin.sum_univ_succAbove _ i]
    ring
  have hw : ∑ j, ‖moment (B (i.succAbove j)) + c‖ ^ 2 = F - (m + 1) / m * ‖moment (B i)‖ ^ 2 := by
    have e : ∀ j, ‖moment (B (i.succAbove j)) + c‖ ^ 2 =
        ‖moment (B (i.succAbove j))‖ ^ 2 + 2 * ⟪moment (B (i.succAbove j)), c⟫ + ‖c‖ ^ 2 :=
      fun j ↦ norm_add_sq_real _ _
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsumσ, hsq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc, real_inner_smul_right, inner_neg_left, real_inner_self_eq_norm_sq, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hle := integral_maxInner_sq_le_of_maximal (Nat.le_succ m) hmax
    fun j ↦ moment (B (i.succAbove j)) + c
  rw [hw] at hle
  have hle' : ∫ x, maxInner (fun j ↦ moment (B (i.succAbove j)) + c) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        √F * √(F - (m + 1) / m * ‖moment (B i)‖ ^ 2) := by
    rw [← Real.sqrt_mul hF0]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hle)
  rw [hint, hMw]
  linarith

end B0172
