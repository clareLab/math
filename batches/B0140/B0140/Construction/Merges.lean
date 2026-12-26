module

public import B0140.Construction.Groupings

@[expose] public section

namespace B0140

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

theorem isSymTable_starCut (w : L → ℕ) : IsSymTable (starCut w) := by
  refine ⟨?_, fun X => ?_⟩
  · simp only [starCut, Finset.sum_empty, Finset.compl_empty]
    exact min_eq_left (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · simp only [starCut, compl_compl]
    exact min_comm _ _

theorem isSymTable_fullGhzTable : IsSymTable (fullGhzTable (L := L)) := by
  refine ⟨by simp [fullGhzTable], fun X => ?_⟩
  simp only [fullGhzTable, compl_compl]
  by_cases h : X.Nonempty ∧ Xᶜ.Nonempty
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩]

theorem IsSymTable.add {s t : Finset L → ℝ} (hs : IsSymTable s) (ht : IsSymTable t) :
    IsSymTable (s + t) :=
  ⟨by simp [hs.1, ht.1], fun X => by simp [hs.2 X, ht.2 X]⟩

theorem IsSymTable.smul {t : Finset L → ℝ} (ht : IsSymTable t) (c : ℝ) : IsSymTable (c • t) :=
  ⟨by simp [ht.1], fun X => by simp [ht.2 X]⟩

omit [Fintype L] [DecidableEq L] in
theorem sum_smul_apply {ι : Type} (s : Finset ι) (μ : ι → ℝ) (f : ι → Finset L → ℝ)
    (X : Finset L) : (∑ i ∈ s, μ i • f i) X = ∑ i ∈ s, μ i * f i X := by
  rw [Finset.sum_apply]
  rfl

variable {F : (Finset L → ℝ) → ℝ} {P : Finset (L → ℕ)} {d : L → ℕ}

theorem exists_decomposition_site (hF : IsLinearMap ℝ F)
    (hspan : ∀ s, IsSymTable s → F s = 0 → ∃ μ : (L → ℕ) → ℝ, s = ∑ w ∈ P, μ w • starCut w)
    (hghz : F fullGhzTable = -3) (i : L) (hγ : 1 ≤ F (starCut (addUnit d i))) :
    ∃ (μ : (L → ℕ) → ℝ) (c : ℝ), 0 ≤ c ∧ ∀ X, fullGhzTable X + 4 * starCut (addUnit d i) X =
      ∑ w ∈ P, μ w * starCut w X + c * starCut (addUnit d i) X := by
  set γ := F (starCut (addUnit d i))
  have hγ0 : γ ≠ 0 := by linarith
  have hsym : IsSymTable (fullGhzTable + (3 / γ) • starCut (addUnit d i)) :=
    isSymTable_fullGhzTable.add ((isSymTable_starCut _).smul _)
  have hzero : F (fullGhzTable + (3 / γ) • starCut (addUnit d i)) = 0 := by
    rw [hF.map_add, hF.map_smul, hghz, smul_eq_mul]
    field_simp
    ring
  obtain ⟨μ, hμ⟩ := hspan _ hsym hzero
  refine ⟨μ, 4 - 3 / γ, ?_, fun X => ?_⟩
  · have h3 : 3 / γ ≤ 3 := div_le_self (by norm_num) hγ
    linarith
  · have hX := congrFun hμ X
    rw [sum_smul_apply] at hX
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hX
    linarith

theorem exists_decomposition_pair (hF : IsLinearMap ℝ F)
    (hspan : ∀ s, IsSymTable s → F s = 0 → ∃ μ : (L → ℕ) → ℝ, s = ∑ w ∈ P, μ w • starCut w)
    (hsep : ∀ i j, i ≠ j → ∃ x, IsSymTable x ∧ (∀ X, (i ∈ X ↔ j ∈ X) → x X = 0) ∧ F x ≠ 0)
    (i j : L) : ∃ μ : (L → ℕ) → ℝ, i ≠ j → ∀ X, (i ∈ X ↔ j ∈ X) →
      fullGhzTable X = ∑ w ∈ P, μ w * starCut w X := by
  by_cases hij : i = j
  · exact ⟨0, fun h => absurd hij h⟩
  obtain ⟨x, hx, hx0, hFx⟩ := hsep i j hij
  have hsym : IsSymTable (fullGhzTable + (-(F fullGhzTable / F x)) • x) :=
    isSymTable_fullGhzTable.add (hx.smul _)
  have hzero : F (fullGhzTable + (-(F fullGhzTable / F x)) • x) = 0 := by
    rw [hF.map_add, hF.map_smul, smul_eq_mul]
    field_simp
    ring
  obtain ⟨μ, hμ⟩ := hspan _ hsym hzero
  refine ⟨μ, fun _ X hX => ?_⟩
  have h := congrFun hμ X
  rw [sum_smul_apply] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0 X hX, mul_zero, add_zero] at h
  exact h

theorem isMinCutTable_nonneg_combination (μ : (L → ℕ) → ℝ) (hμ : ∀ w ∈ P, 0 ≤ μ w)
    (ψ : L → L) :
    IsMinCutTable fun X => ∑ w ∈ P, μ w * starCut w (Finset.univ.filter fun x => ψ x ∈ X) :=
  isMinCutTable_finsetSum P _ fun w hw => by
    convert ((isMinCutTable_starCut w).pullback ψ).smul (hμ w hw) using 1

theorem mergeLabel_mem_iff {i j : L} (hij : i ≠ j) (X : Finset L) :
    i ∈ Finset.univ.filter (fun x => mergeLabel i j x ∈ X) ↔
      j ∈ Finset.univ.filter (fun x => mergeLabel i j x ∈ X) := by
  have h1 : mergeLabel i j i = i := ite_eq_right hij
  have h2 : mergeLabel i j j = i := ite_eq_left rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, iff_self]

theorem isMinCutTable_site_merge {M : ℕ} (i : L) (μ : (L → ℕ) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hμ : ∀ w ∈ P, |μ w| ≤ M)
    (hdec : ∀ X, fullGhzTable X + 4 * starCut (addUnit d i) X =
      ∑ w ∈ P, μ w * starCut w X + c * starCut (addUnit d i) X) :
    IsMinCutTable fun X => 2 * M * ∑ w ∈ P, starCut w X + fullGhzTable X +
      4 * starCut (addUnit d i) X := by
  have h1 := isMinCutTable_nonneg_combination (P := P) (fun w => 2 * M + μ w)
    (fun w hw => by have := abs_le.mp (hμ w hw); linarith) id
  have h2 := ((isMinCutTable_starCut (addUnit d i)).smul hc).add h1
  convert h2 using 1
  funext X
  have hX := hdec X
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id, Finset.filter_mem_eq_inter,
    Finset.univ_inter, add_mul, Finset.sum_add_distrib, Finset.mul_sum] at hX ⊢
  linarith

theorem isMinCutTable_pair_merge {M : ℕ} {i j : L} (hij : i ≠ j) (μ : (L → ℕ) → ℝ)
    (hμ : ∀ w ∈ P, |μ w| ≤ M)
    (hdec : ∀ X, (i ∈ X ↔ j ∈ X) → fullGhzTable X = ∑ w ∈ P, μ w * starCut w X) :
    IsMinCutTable fun X => mergedTable P M (Finset.univ.filter fun x => mergeLabel i j x ∈ X) := by
  have h1 := isMinCutTable_nonneg_combination (P := P) (fun w => 2 * M + μ w)
    (fun w hw => by have := abs_le.mp (hμ w hw); linarith) (mergeLabel i j)
  convert h1 using 1
  funext X
  rw [mergedTable, hdec _ (mergeLabel_mem_iff hij X)]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]

end B0140
