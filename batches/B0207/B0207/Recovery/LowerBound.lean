module

public import B0207.Recovery.LevelMaps

@[expose] public section

namespace B0207

noncomputable section

open scoped RealInnerProductSpace

variable {ι : Type*} {κ : ι → ℕ} {δ : ι → ℝ} {n : ℕ}

theorem inner_pairingVector_eq (K : ℕ) (D : ℝ) (b : BlockHilbert K) (x : ℝ × ℝ × ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪pairingVector K D b x, v⟫ = ∑ j : Fin 2, ⟪b, blockVector K x j⟫ / D * v j := by
  simp only [pairingVector, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

theorem list_sum_inner_le {K : ℕ} (b : BlockHilbert K) (D : ℝ)
    (F : ℝ × ℝ × ℝ → Fin n → ℝ) (k : Fin 2 → Fin n)
    (hF : ∀ x j, F x (k j) = ⟪b, blockVector K x j⟫ / D) {h : ℝ} (hh : 0 < h) {N : ℕ} {M : ℝ}
    (hN : M ≤ h * N) (hb : ∀ x i, |F x i| ≤ M) (w : WeightedPoints) :
    (w.map fun q => ⟪pairingVector K D b q.1, q.2⟫).sum ≤
      ∑ j : Fin 2, ∑ l ∈ partitionIndices n h N, gridCenter h N l (k j) *
        (w.map fun q => gridWeight h N l (F q.1) * q.2 j).sum + 2 * h * listLOneNorm w := by
  induction w with
  | nil => simp [listLOneNorm]
  | cons q w ih =>
    simp only [List.map_cons, List.sum_cons, listLOneNorm] at ih ⊢
    have hj : ∀ j : Fin 2, ⟪b, blockVector K q.1 j⟫ / D * q.2 j ≤
        ∑ l ∈ partitionIndices n h N,
          gridCenter h N l (k j) * (gridWeight h N l (F q.1) * q.2 j) + h * ‖q.2‖ := by
      intro j
      have e1 := abs_sub_sum_gridWeight_le hh hN (hb q.1) (k j)
      rw [hF] at e1
      have e2 : ∑ l ∈ partitionIndices n h N,
          gridCenter h N l (k j) * (gridWeight h N l (F q.1) * q.2 j) =
          (∑ l ∈ (gridIndices n N).filter (fun l => gridWeight h N l 0 = 0),
            gridWeight h N l (F q.1) * gridCenter h N l (k j)) * q.2 j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e2]
      have e3 : ⟪b, blockVector K q.1 j⟫ / D * q.2 j -
          (∑ l ∈ (gridIndices n N).filter (fun l => gridWeight h N l 0 = 0),
            gridWeight h N l (F q.1) * gridCenter h N l (k j)) * q.2 j ≤ h * ‖q.2‖ := by
        rw [← sub_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul e1 (abs_apply_le_norm _ _) (abs_nonneg _) hh.le
      linarith
    have hq : ⟪pairingVector K D b q.1, q.2⟫ ≤ ∑ j : Fin 2, ∑ l ∈ partitionIndices n h N,
        gridCenter h N l (k j) * (gridWeight h N l (F q.1) * q.2 j) + 2 * h * ‖q.2‖ := by
      rw [inner_pairingVector_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hj 0, hj 1]
    simp only [mul_add, Finset.sum_add_distrib]
    linarith

theorem sum_inner_le_lambdaSize [Fintype ι] (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2) {h : ℝ} (hh : 0 < h) {N : ℕ} {M : ℝ} (hN : M ≤ h * N)
    (hF : ∀ β x k, |scaledPairings κ δ a d β x k| ≤ M) {t : ι → ℝ} (ht : ∀ β, 0 ≤ t β)
    (b : ∀ β, BlockHilbert (κ β)) (k : Fin 2 → Fin n) (hak : ∀ j, a (k j) = b)
    (hdk : ∀ j, d (k j) = j) (W : ι → WeightedPoints) :
    ∑ β, t β * ⟪b β, synthesisVector κ δ W β⟫ ≤
      h * (N + 2) * lambdaSize κ δ a d h N t W + 2 * h * weightedEll t W := by
  have hβ : ∀ β, t β * ⟪b β, synthesisVector κ δ W β⟫ ≤
      ∑ l ∈ partitionIndices n h N, ∑ j : Fin 2,
        h * (N + 2) * |lambdaMap κ δ a d h N t W (β, l, j)| +
          2 * h * (t β * listLOneNorm (W β)) := by
    intro β
    have key := list_sum_inner_le (b β) (δ β) (scaledPairings κ δ a d β) k
      (fun x j => by simp only [scaledPairings, hak, hdk]) hh hN (hF β) (W β)
    rw [synthesisVector, inner_smul_blockSynthesis]
    refine (mul_le_mul_of_nonneg_left key (ht β)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq (by ring))
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun j _ => ?_
    have hc := abs_gridCenter_le hh (Finset.mem_filter.mp hl).1 (k j)
    have e : t β * (gridCenter h N l (k j) * ((W β).map fun q =>
        gridWeight h N l (scaledPairings κ δ a d β q.1) * q.2 j).sum) =
        gridCenter h N l (k j) * lambdaMap κ δ a d h N t W (β, l, j) := by
      simp only [lambdaMap]
      ring
    rw [e]
    calc _ ≤ |gridCenter h N l (k j) * lambdaMap κ δ a d h N t W (β, l, j)| := le_abs_self _
      _ = |gridCenter h N l (k j)| * |lambdaMap κ δ a d h N t W (β, l, j)| := abs_mul _ _
      _ ≤ h * (N + 2) * |lambdaMap κ δ a d h N t W (β, l, j)| :=
          mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  calc ∑ β, t β * ⟪b β, synthesisVector κ δ W β⟫ ≤ ∑ β, (∑ l ∈ partitionIndices n h N,
        ∑ j : Fin 2, h * (N + 2) * |lambdaMap κ δ a d h N t W (β, l, j)| +
          2 * h * (t β * listLOneNorm (W β))) := Finset.sum_le_sum fun β _ => hβ β
    _ = _ := by
      rw [Finset.sum_add_distrib, lambdaSize, weightedEll]
      simp only [Finset.mul_sum]

end

end B0207
