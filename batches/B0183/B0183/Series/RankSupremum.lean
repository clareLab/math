module

public import B0183.Series.ColumnRank

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module

universe u w

variable {k : Type u} [Field k] {X : Type w} (P : FiniteAction k X)
  {a c l : ℕ} (A : Mat (Series k X) a c)

def supRank : ℝ := ⨆ R : FiniteAction k X, R.ratio A

theorem ratio_le_supRank : P.ratio A ≤ supRank A :=
  le_ciSup (f := fun R : FiniteAction k X => R.ratio A)
    ⟨a, Set.forall_mem_range.mpr fun R => R.ratio_le A⟩ P

theorem supRank_nonneg : 0 ≤ supRank A :=
  ((trivial k X).ratio_nonneg A).trans ((trivial k X).ratio_le_supRank A)

theorem exists_ratio_gt {s : ℝ} (h : s < supRank A) :
    ∃ R : FiniteAction k X, s < R.ratio A := by
  let : Nonempty (FiniteAction k X) := ⟨trivial k X⟩
  by_contra! hn
  exact h.not_ge (ciSup_le hn)

theorem dim_pos_real : (0 : ℝ) < P.dim := by exact_mod_cast P.dim_pos

def columns : Set (Fin a → Series k X) :=
  {y | ∀ R : FiniteAction k X, R.augmentedRatio A y ≤ supRank A}

theorem mem_columns (j : Fin c) : (fun i => A i j) ∈ columns A := by
  intro R
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) R.dim_pos_real.le)
    (R.ratio_le_supRank A)
  refine Submodule.finrank_mono (sup_le le_rfl ?_)
  rintro _ ⟨v, rfl⟩
  refine ⟨Pi.single j v, funext fun i => ?_⟩
  simp [operatorMatrixMap_apply, columnAction, Pi.single_apply, apply_ite]

theorem columns_mul (y : Fin a → Series k X) (hy : y ∈ columns A) (s : k) :
    (fun i => y i * C s) ∈ columns A := by
  intro R
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) R.dim_pos_real.le) (hy R)
  refine Submodule.finrank_mono (sup_le_sup_left ?_ _)
  rintro _ ⟨v, rfl⟩
  refine ⟨s • v, funext fun i => ?_⟩
  change R.action (y i) (s • v) = R.action (y i * C s) v
  rw [map_mul, mul_apply_eq_comp, R.scalar]

theorem ratio_le_adjoin (u : Fin l → Fin a → Series k X) :
    P.ratio A ≤ P.ratio (adjoin A u) := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono ?_))
    P.dim_pos_real.le
  change P.imageSpace A ≤ P.imageSpace (adjoin A u)
  rw [imageSpace_adjoin]
  exact le_sup_left

theorem ratio_adjoin_bound (u : Fin l → Fin a → Series k X) (hu : ∀ i, u i ∈ columns A) :
    P.ratio (adjoin A u) ≤ supRank A + l * (supRank A - P.ratio A) := by
  let W := P.imageSpace A
  let L := fun i => range (columnAction P.action (u i))
  have h : (finrank k W : ℝ) ≤ supRank A * P.dim :=
    (div_le_iff₀ P.dim_pos_real).mp (P.ratio_le_supRank A)
  have he := finrank_sup_iSup_le W L (supRank A * P.dim)
    (supRank A * P.dim - finrank k W) h fun i => by
      rw [add_sub_cancel]
      exact (div_le_iff₀ P.dim_pos_real).mp (hu i P)
  rw [Fintype.card_fin] at he
  change (finrank k (P.imageSpace (adjoin A u)) : ℝ) / P.dim ≤ _
  rw [imageSpace_adjoin, div_le_iff₀ P.dim_pos_real, add_mul, mul_assoc, sub_mul, ratio,
    div_mul_cancel₀ _ P.dim_pos_real.ne']
  exact he

variable [Fintype X]

theorem ratio_adjoin_le (u : Fin l → Fin a → Series k X) (hu : ∀ i, u i ∈ columns A) :
    P.ratio (adjoin A u) ≤ supRank A := by
  by_contra! h
  let ε := (P.ratio (adjoin A u) - supRank A) / (l + 1 : ℝ)
  have hp : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_ratio_gt A (sub_lt_self _ hp)
  let R := P.tensor Q
  have h1 : P.ratio (adjoin A u) ≤ R.ratio (adjoin A u) := P.ratio_tensor_left Q _
  have h2 : Q.ratio A ≤ R.ratio A := P.ratio_tensor_right Q _
  have h3 := R.ratio_adjoin_bound A u hu
  have h4 : ε * (l + 1 : ℝ) = P.ratio (adjoin A u) - supRank A :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hQ.le.trans h2) (Nat.cast_nonneg (α := ℝ) l)]

end B0183.Series.FiniteAction
