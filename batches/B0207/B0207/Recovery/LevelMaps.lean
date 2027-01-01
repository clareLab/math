module

public import B0207.Recovery.Functionals
public import B0207.Recovery.Partition
public import B0207.Block.Linearisation

@[expose] public section

namespace B0207

noncomputable section

open scoped RealInnerProductSpace

variable {ι : Type*} {κ : ι → ℕ} {δ : ι → ℝ} {n : ℕ}

def scaledPairings (κ : ι → ℕ) (δ : ι → ℝ) (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2) (β : ι) (x : ℝ × ℝ × ℝ) : Fin n → ℝ :=
  fun k => ⟪a k β, blockVector (κ β) x (d k)⟫ / δ β

def lambdaMap (κ : ι → ℕ) (δ : ι → ℝ) (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2) (h : ℝ) (N : ℕ) (t : ι → ℝ) (W : ι → WeightedPoints)
    (i : ι × (Fin n → ℕ) × Fin 2) : ℝ :=
  t i.1 * ((W i.1).map fun q =>
    gridWeight h N i.2.1 (scaledPairings κ δ a d i.1 q.1) * q.2 i.2.2).sum

def partitionIndices (n : ℕ) (h : ℝ) (N : ℕ) : Finset (Fin n → ℕ) :=
  (gridIndices n N).filter fun l => gridWeight h N l 0 = 0

def lambdaSize [Fintype ι] (κ : ι → ℕ) (δ : ι → ℝ) (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2) (h : ℝ) (N : ℕ) (t : ι → ℝ) (W : ι → WeightedPoints) : ℝ :=
  ∑ β, ∑ l ∈ partitionIndices n h N, ∑ j : Fin 2, |lambdaMap κ δ a d h N t W (β, l, j)|

theorem lambdaMap_append (a : Fin n → ∀ β, BlockHilbert (κ β)) (d : Fin n → Fin 2) (h : ℝ)
    (N : ℕ) (t : ι → ℝ) (W W' : ι → WeightedPoints) (i : ι × (Fin n → ℕ) × Fin 2) :
    lambdaMap κ δ a d h N t (fun β => W β ++ W' β) i =
      lambdaMap κ δ a d h N t W i + lambdaMap κ δ a d h N t W' i := by
  simp only [lambdaMap, List.map_append, List.sum_append, mul_add]

theorem lambdaMap_neg (a : Fin n → ∀ β, BlockHilbert (κ β)) (d : Fin n → Fin 2) (h : ℝ)
    (N : ℕ) (t : ι → ℝ) (W : ι → WeightedPoints) (i : ι × (Fin n → ℕ) × Fin 2) :
    lambdaMap κ δ a d h N t (fun β => smulPoints (-1) (W β)) i =
      -lambdaMap κ δ a d h N t W i := by
  simp only [lambdaMap, smulPoints]
  rw [← mul_neg]
  congr 1
  generalize W i.1 = w
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.map_cons, List.sum_cons, neg_add, ← ih]
    simp

theorem abs_apply_le_norm (v : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : |v j| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v j
  rwa [Real.norm_eq_abs] at this

theorem lambdaSize_le [Fintype ι] (a : Fin n → ∀ β, BlockHilbert (κ β)) (d : Fin n → Fin 2)
    (h : ℝ) (N : ℕ) {t : ι → ℝ} (ht : ∀ β, 0 ≤ t β) (W : ι → WeightedPoints) :
    lambdaSize κ δ a d h N t W ≤ 2 * weightedEll t W := by
  rw [weightedEll, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  simp only [lambdaMap]
  generalize W β = w
  induction w with
  | nil => simp [listLOneNorm]
  | cons q w ih =>
    set ρ : (Fin n → ℕ) → ℝ := fun l => gridWeight h N l (scaledPairings κ δ a d β q.1)
    have hρ0 : ∀ l, 0 ≤ ρ l := fun l => gridWeight_nonneg _ _ _ _
    have hs : ∑ l ∈ partitionIndices n h N, ρ l ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun l _ _ => hρ0 l).trans (sum_gridWeight_le_one _ _ _)
    have step : ∀ l (j : Fin 2), |t β * ((q :: w).map fun q =>
        gridWeight h N l (scaledPairings κ δ a d β q.1) * q.2 j).sum| ≤
        t β * (ρ l * ‖q.2‖) + |t β * (w.map fun q =>
          gridWeight h N l (scaledPairings κ δ a d β q.1) * q.2 j).sum| := by
      intro l j
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (ht β), abs_mul, abs_of_nonneg (hρ0 l)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_apply_le_norm _ _) (hρ0 l)) (ht β)
    calc _ ≤ ∑ l ∈ partitionIndices n h N, ∑ j : Fin 2, (t β * (ρ l * ‖q.2‖) +
          |t β * (w.map fun q => gridWeight h N l (scaledPairings κ δ a d β q.1) * q.2 j).sum|) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => step l j
      _ = 2 * (t β * ‖q.2‖) * ∑ l ∈ partitionIndices n h N, ρ l +
          ∑ l ∈ partitionIndices n h N, ∑ j : Fin 2, |t β * (w.map fun q =>
            gridWeight h N l (scaledPairings κ δ a d β q.1) * q.2 j).sum| := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          push_cast
          ring
      _ ≤ 2 * (t β * ‖q.2‖) * 1 + 2 * (t β * listLOneNorm w) := by
          have : 0 ≤ 2 * (t β * ‖q.2‖) := by have := ht β; positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hs this) ih
      _ = 2 * (t β * listLOneNorm (q :: w)) := by
          simp only [listLOneNorm, List.map_cons, List.sum_cons]
          ring

end

end B0207
