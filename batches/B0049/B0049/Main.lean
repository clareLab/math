module

public import B0049.Cone.Main
public import B0049.Cone.Sector
public import B0049.Median.Odd

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real

theorem cone_first_moment : Statements.ConeFirstMoment :=
  ⟨fun d _ K hK ↦ gaussianFirstMoment_bound d K hK,
    fun d hd p hp0 hp1 ↦ sector_equality d hd p hp0 hp1⟩

theorem medianValue_le (d k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℝ)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, 0 ≤ w i) :
    medianValue w x ≤ bestBlockValue w * firstIntrinsicVolume x := by
  classical
  have : NeZero k := ⟨by omega⟩
  exact medianValue_le_firstIntrinsicVolume w hw x

theorem medianValue_attained (k : ℕ) (hk : 2 ≤ k) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ β : Fin k → Fin 3, blockValue w β = bestBlockValue w ∧
      ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume (fun i ↦ y (β i)) ∧
        medianValue w (fun i ↦ y (β i)) =
          bestBlockValue w * firstIntrinsicVolume (fun i ↦ y (β i)) := by
  classical
  have : NeZero k := ⟨by omega⟩
  rcases (bestBlockValue_nonneg w hw).eq_or_lt with h0 | hpos
  · set i0 : Fin k := ⟨0, by omega⟩
    set i1 : Fin k := ⟨1, by omega⟩
    have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    obtain ⟨β, hβ0, hβ1⟩ : ∃ β : Fin k → Fin 3, β i0 = 0 ∧ β i1 = 1 :=
      ⟨fun i ↦ if i = i0 then 0 else 1, ite_eq_left rfl, ite_eq_right hne⟩
    set y : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, unitVec 0, unitVec 0]
    refine ⟨β, le_antisymm (blockValue_le_best w β) (h0 ▸ blockValue_nonneg w hw β), y, ?_, ?_⟩
    · have h := dist_le_firstIntrinsicVolume (fun i ↦ y (β i)) i0 i1
      simp only [hβ0, hβ1, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_sub, norm_neg, norm_unitVec] at h
      linarith
    · have hle := medianValue_le_firstIntrinsicVolume w hw (fun i ↦ y (β i))
      rw [← h0, zero_mul] at hle ⊢
      exact le_antisymm hle (medianValue_nonneg hw _)
  · obtain ⟨β, -, hβ⟩ := Finset.exists_max_image Finset.univ (blockValue w) Finset.univ_nonempty
    have hβ' : blockValue w β = bestBlockValue w :=
      le_antisymm (Finset.le_sup' _ (Finset.mem_univ β))
        (Finset.sup'_le _ _ fun β' _ ↦ hβ β' (Finset.mem_univ β'))
    exact ⟨β, hβ', medianValue_attained_of_eq w hw β hβ' hpos⟩

theorem odd_attained (m : ℕ) (hm : 1 ≤ m) :
    ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) ∧
      medianValue (fun _ ↦ 1) (fun i ↦ y (oddSplit m i)) =
        (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ : blockValue (fun _ ↦ (1 : ℝ)) (oddSplit m) =
      bestBlockValue (fun _ : Fin (2 * m + 1) ↦ (1 : ℝ)) := by
    rw [blockValue_oddSplit m hm, bestBlockValue_odd_eq m hm]
  have hpos : 0 < bestBlockValue (fun _ : Fin (2 * m + 1) ↦ (1 : ℝ)) := by
    rw [bestBlockValue_odd_eq m hm]
    linarith [lt_sq_div_sqrt hmR]
  rw [← bestBlockValue_odd_eq m hm]
  exact medianValue_attained_of_eq (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (oddSplit m) hβ hpos

theorem median_first_intrinsic_volume : Statements.MedianFirstIntrinsicVolume := by
  refine ⟨fun d k _ hk w x hw ↦ medianValue_le d k hk w x hw,
    fun k hk w hw ↦ medianValue_attained k hk w hw, fun m hm ↦ ⟨fun d _ x ↦ ?_, odd_attained m hm⟩⟩
  rw [← bestBlockValue_odd_eq m hm]
  exact medianValue_le d (2 * m + 1) (by omega) _ x fun _ ↦ zero_le_one

end B0049
