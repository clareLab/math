module

public import B0172.Propeller.Optimality
public import B0172.Stability.FiniteSupport
public import B0172.Propeller.Restriction

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem maxInner_vecCons_eq_of_eq_zero {N L : ℕ} (hLN : L ≤ N)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, L ≤ i → i < N → v i = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxInner (Matrix.vecCons 0 fun i : Fin N ↦ v i) x =
      maxInner (Matrix.vecCons 0 fun i : Fin L ↦ v i) x := by
  apply le_antisymm
  · refine maxInner_le fun l ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) l
    · simpa using inner_le_maxInner (Matrix.vecCons 0 fun i : Fin L ↦ v i) x 0
    · by_cases hi : (i : ℕ) < L
      · have := inner_le_maxInner (Matrix.vecCons 0 fun i : Fin L ↦ v i) x (Fin.succ ⟨i, hi⟩)
        simpa using this
      · rw [Matrix.cons_val_succ, hv i (not_lt.1 hi) i.isLt, inner_zero_left]
        simpa using inner_le_maxInner (Matrix.vecCons 0 fun i : Fin L ↦ v i) x 0
  · refine maxInner_le fun l ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) l
    · simpa using inner_le_maxInner (Matrix.vecCons 0 fun i : Fin N ↦ v i) x 0
    · have := inner_le_maxInner (Matrix.vecCons 0 fun i : Fin N ↦ v i) x
        (Fin.succ ⟨i, by omega⟩)
      simpa using this

theorem integral_maxInner_vecCons_eq {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → c i j = 0)
    {L N : ℕ} (hLN : L ≤ N) (h0 : ∀ i, L ≤ i → ∀ j, c i j = 0) :
    ∫ x, maxInner (Matrix.vecCons 0 fun i : Fin N ↦ coordinateVector c N i) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin N)) =
      ∫ x, maxInner (Matrix.vecCons 0 fun i : Fin L ↦ coordinateVector c L i) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin L)) := by
  have hv : ∀ i, L ≤ i → i < N → coordinateVector c N i = 0 := by
    intro i hi _
    ext j
    simp [coordinateVector, h0 i hi]
  simp_rw [maxInner_vecCons_eq_of_eq_zero hLN (fun i ↦ coordinateVector c N i) hv]
  refine integral_maxInner_eq fun a b ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, inner_zero_left, inner_zero_right]
  exact inner_coordinateVector_eq hc (by omega) i.isLt

theorem gram_of_three_cells {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hF : ∑ i, ‖moment (A i)‖ ^ 2 = 9 / (8 * π)) :
    ‖moment (A 0)‖ ^ 2 = 3 / (8 * π) ∧ ‖moment (A 1)‖ ^ 2 = 3 / (8 * π) ∧
      ‖moment (A 2)‖ ^ 2 = 3 / (8 * π) ∧ ⟪moment (A 0), moment (A 1)⟫ = -(3 / (16 * π)) := by
  set z : Fin 3 → EuclideanSpace ℝ (Fin n) := fun i ↦ moment (A i) with hzdef
  have hz : z 0 + z 1 + z 2 = 0 := by
    have := sum_moment hA
    simpa [Fin.sum_univ_three] using this
  have hle : ⟪z 0, z 0⟫ + ⟪z 1, z 1⟫ + ⟪z 2, z 2⟫ ≤
      phi 0 / 2 * (‖z 0 - z 1‖ + ‖z 1 - z 2‖ + ‖z 2 - z 0‖) := by
    have := sum_inner_moment_le hA z
    rw [Fin.sum_univ_three, integral_maxInner_three] at this
    exact this
  simp only [real_inner_self_eq_norm_sq] at hle
  have hF' : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 = 9 / (8 * π) := by
    rw [Fin.sum_univ_three] at hF
    exact hF
  have hdist := sum_dist_sq_three hz
  have hp := phi_pos 0
  have hp2 := phi_zero_sq
  have hFp : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 = 9 * phi 0 ^ 2 / 4 := by
    rw [hF', hp2]
    field_simp
    ring
  obtain ⟨hab, hbc, hap⟩ := eq_of_sum_le hp (norm_nonneg (z 0 - z 1)) (norm_nonneg (z 1 - z 2))
    (norm_nonneg (z 2 - z 0)) hle hdist hFp
  have hsq : ∀ x : ℝ, x = 3 * phi 0 / 2 → x ^ 2 = 9 / (8 * π) := by
    intro x hx
    rw [hx, div_pow, mul_pow, hp2]
    field_simp
    ring
  have e01 : ‖z 0 - z 1‖ ^ 2 = 9 / (8 * π) := hsq _ hap
  have e12 : ‖z 1 - z 2‖ ^ 2 = 9 / (8 * π) := hsq _ (hab ▸ hap)
  have e20 : ‖z 2 - z 0‖ ^ 2 = 9 / (8 * π) := hsq _ (hbc ▸ hab ▸ hap)
  have s0 : ⟪z 0, z 0 + z 1 + z 2⟫ = 0 := by rw [hz, inner_zero_right]
  have s1 : ⟪z 1, z 0 + z 1 + z 2⟫ = 0 := by rw [hz, inner_zero_right]
  have s2 : ⟪z 2, z 0 + z 1 + z 2⟫ = 0 := by rw [hz, inner_zero_right]
  simp only [inner_add_right, real_inner_self_eq_norm_sq] at s0 s1 s2
  rw [real_inner_comm (z 0) (z 1)] at s1
  rw [real_inner_comm (z 0) (z 2), real_inner_comm (z 1) (z 2)] at s2
  rw [norm_sub_sq_real] at e01 e12 e20
  rw [real_inner_comm (z 0) (z 2)] at e20
  have hpi : 0 < π := pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖z 0‖ ^ 2 = _
    have : 3 * ‖z 0‖ ^ 2 = 9 / (8 * π) := by linarith
    field_simp at this ⊢
    linarith
  · change ‖z 1‖ ^ 2 = _
    have : 3 * ‖z 1‖ ^ 2 = 9 / (8 * π) := by linarith
    field_simp at this ⊢
    linarith
  · change ‖z 2‖ ^ 2 = _
    have : 3 * ‖z 2‖ ^ 2 = 9 / (8 * π) := by linarith
    field_simp at this ⊢
    linarith
  · change ⟪z 0, z 1⟫ = _
    have : 6 * ⟪z 0, z 1⟫ = -(9 / (8 * π)) := by linarith
    field_simp at this ⊢
    linarith

theorem exists_three_rows (hP : PropellerEquality) {c : ℕ → ℕ → ℝ}
    (hc : IsLimitCoordinates c) :
    ∃ L a b e : ℕ, a < L ∧ b < L ∧ e < L ∧ a ≠ b ∧ b ≠ e ∧ a ≠ e ∧
      ‖coordinateVector c L a‖ ^ 2 = 3 / (8 * π) ∧ ‖coordinateVector c L b‖ ^ 2 = 3 / (8 * π) ∧
      ‖coordinateVector c L e‖ ^ 2 = 3 / (8 * π) ∧
      ⟪coordinateVector c L a, coordinateVector c L b⟫ = -(3 / (16 * π)) := by
  obtain ⟨L, hL⟩ := finite_support hP hc
  set w : Fin (L + 1) → EuclideanSpace ℝ (Fin L) :=
    Matrix.vecCons 0 fun j : Fin L ↦ coordinateVector c L j
  have hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin L))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ 9 / (8 * π) :=
    fun k' B hB ↦ (hP L k' B hB).1
  have hw : ∑ l, ‖w l‖ ^ 2 ≤ 9 / (8 * π) := by
    rw [Fin.sum_univ_succ]
    simpa [w] using hc.2.1 L
  have hΨ : 9 / (8 * π) ≤ ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin L)) := by
    by_contra h
    push Not at h
    have hε : 0 < 9 / (8 * π) - ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin L)) := by
      linarith
    obtain ⟨N₂, hN₂⟩ := exists_tailBound_le (half_pos hε)
    have h3 := hc.2.2.1 (max N₂ L)
    rw [integral_maxInner_vecCons_eq hc.1 (le_max_right _ _) hL] at h3
    have h4 := hN₂ (max N₂ L) (le_max_left _ _)
    change 9 / (8 * π) - tailBound (max N₂ L) ≤
      ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin L)) at h3
    linarith
  have hclose := sum_norm_moment_argmaxCell_sub_sq_le w hC hw (δ := 0) (by simpa using hΨ)
  have heq : ∀ l, moment (argmaxCell w l) = w l := by
    intro l
    have h0 : ∑ l, ‖moment (argmaxCell w l) - w l‖ ^ 2 = 0 :=
      le_antisymm (by simpa using hclose) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).1 h0 l
      (Finset.mem_univ l)
    simpa [sub_eq_zero] using this
  have hF : ∑ l, ‖moment (argmaxCell w l)‖ ^ 2 = 9 / (8 * π) := by
    refine le_antisymm (hC _ _ (isPartition_argmaxCell w)) ?_
    have h1 := sum_inner_moment_argmaxCell w
    have h2 : ∑ l, ⟪w l, moment (argmaxCell w l)⟫ = ∑ l, ‖moment (argmaxCell w l)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [heq l, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨_, u, v, σ, _, _, _, hae⟩ :=
    (hP L (L + 1) (argmaxCell w) (isPartition_argmaxCell w)).2 hF
  have hnull : ∀ l, (∀ j, σ j ≠ l) →
      stdGaussian (EuclideanSpace ℝ (Fin L)) (argmaxCell w l) = 0 := by
    intro l hl
    rw [measure_congr (hae l), propeller_apply_of_notMem u v σ hl, measure_empty]
  have hpart := isPartition_comp (isPartition_argmaxCell w) σ hnull
  have hF3 : ∑ j, ‖moment (argmaxCell w (σ j))‖ ^ 2 = 9 / (8 * π) :=
    (sum_comp σ hnull).trans hF
  obtain ⟨h0, h1, h2, h01⟩ := gram_of_three_cells hpart hF3
  simp only [heq] at h0 h1 h2 h01
  have hpos : (0 : ℝ) < 3 / (8 * π) := by positivity
  have hne : ∀ j, σ j ≠ 0 := by
    intro j hj
    have := (show ‖w (σ j)‖ ^ 2 = 3 / (8 * π) by
      fin_cases j
      · exact h0
      · exact h1
      · exact h2)
    rw [hj] at this
    simp only [w, Matrix.cons_val_zero, norm_zero] at this
    linarith
  have hwp : ∀ j, w (σ j) = coordinateVector c L ((σ j).pred (hne j) : ℕ) := by
    intro j
    have h := Fin.succ_pred (σ j) (hne j)
    calc w (σ j) = w (Fin.succ ((σ j).pred (hne j))) := by rw [h]
      _ = _ := by simp only [w, Matrix.cons_val_succ]
  have hdist : ∀ i j, i ≠ j → (((σ i).pred (hne i) : Fin L) : ℕ) ≠ ((σ j).pred (hne j) : ℕ) := by
    intro i j hij h
    apply hij
    apply σ.injective
    exact (Fin.pred_inj (ha := hne i) (hb := hne j)).1 (Fin.ext h)
  refine ⟨L, _, _, _, ((σ 0).pred (hne 0)).isLt, ((σ 1).pred (hne 1)).isLt,
    ((σ 2).pred (hne 2)).isLt, hdist 0 1 (by decide), hdist 1 2 (by decide),
    hdist 0 2 (by decide), ?_, ?_, ?_, ?_⟩
  · rw [← hwp]; exact h0
  · rw [← hwp]; exact h1
  · rw [← hwp]; exact h2
  · rw [← hwp, ← hwp]; exact h01

end B0172
