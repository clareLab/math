module

public import B0188.ProP.ColumnLimit

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module Filter

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c)
  {ι : Type w}

local notation "A" => completedGroupAlgebra G k

def rankColumns (r : ℝ) : Set (Fin a → A) :=
  {y | ∀ U, integralRank (adjoinColumn M y) U ≤ r}

def adjoinColumns {l : ℕ} (y : Fin l → Fin a → A) : Mat A a (c + l) :=
  Matrix.of fun i => Fin.append (M i) (fun j => y j i)

variable (U : OpenNormalSubgroup G) {l : ℕ}

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem columnImage_adjoinColumns (y : Fin l → Fin a → A) :
    columnImage (adjoinColumns M y) U = columnImage M U ⊔ ⨆ j, cyclicImage U (y j) := by
  let B := MonoidAlgebra k (GroupQuotient U)
  let F := matrixColumns ((adjoinColumns M y).map (quotientEvaluation k U))
  let T := matrixColumns (M.map (quotientEvaluation k U))
  let L := fun i => columnAction (projectedColumn U k a (y i))
  have he (z : Fin (c + l) → B) :
      F z = T (fun j => z (Fin.castAdd l j)) + ∑ j, L j (z (Fin.natAdd c j)) := by
    funext i
    simp only [F, T, matrixColumns_apply, Matrix.map_apply, adjoinColumns, Matrix.of_apply,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply, Finset.sum_apply]
    rfl
  change range F = range T ⊔ ⨆ j, range (L j)
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [he]
    exact Submodule.mem_sup.mpr ⟨_, mem_range_self T _, _, Submodule.sum_mem _ (fun j _ =>
      (le_iSup (fun i => range (L i)) j) (mem_range_self _ _)), rfl⟩
  · refine sup_le ?_ (iSup_le fun j => ?_)
    · rintro _ ⟨z, rfl⟩
      exact ⟨Fin.append z 0, by simp [he]⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨Fin.append 0 (Pi.single j v), ?_⟩
      simp [he, Pi.single_apply, apply_ite]
      exact map_zero T

theorem integralRank_adjoinColumns_le (y : Fin l → Fin a → A) :
    integralRank M U ≤ integralRank (adjoinColumns M y) U := by
  rw [integralRank_image, integralRank_image, columnImage_adjoinColumns]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono le_sup_left))
    (Nat.cast_nonneg _)

variable {r : ℝ} (hu : ∀ U, integralRank M U ≤ r)

include hu in
theorem column_mem_rankColumns (j : Fin c) : (fun i => M i j) ∈ rankColumns M r := by
  intro V
  refine le_trans ?_ (hu V)
  rw [integralRank_image, integralRank_image, columnImage_adjoinColumn]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono
    (sup_le le_rfl ?_))) (Nat.cast_nonneg _)
  rintro _ ⟨z, rfl⟩
  refine ⟨Pi.single j z, funext fun i => ?_⟩
  rw [matrixColumns_apply]
  simp [Pi.single_apply, columnAction, projectedColumn, apply_ite]

theorem mul_mem_rankColumns {x : Fin a → A} (hx : x ∈ rankColumns M r) (z : A) :
    (fun i => x i * z) ∈ rankColumns M r := by
  intro V
  refine le_trans ?_ (hx V)
  rw [integralRank_image, integralRank_image, columnImage_adjoinColumn, columnImage_adjoinColumn]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono
    (sup_le_sup_left ?_ _))) (Nat.cast_nonneg _)
  rintro _ ⟨v, rfl⟩
  refine ⟨quotientEvaluation k V z * v, funext fun i => ?_⟩
  change quotientEvaluation k V (x i) * _ = quotientEvaluation k V (x i * z) * v
  rw [map_mul, mul_assoc]

variable [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p] (hG : IsProPGroup p G)
  (ha : ∀ η : ℝ, 0 < η → ∃ U, r - η ≤ integralRank M U)

include hG hu ha in
theorem rank_adjoinColumns_le (y : Fin l → Fin a → A) (hy : ∀ j, y j ∈ rankColumns M r) :
    integralRank (adjoinColumns M y) U ≤ r := by
  by_contra! h
  let ε := (integralRank (adjoinColumns M y) U - r) / (l + 1 : ℝ)
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨W, hw⟩ := ha ε he
  let V := U ⊓ W
  have h₁ : r - ε ≤ integralRank M V :=
    hw.trans (normalizedRank_antitone hG (M.map (toLocalization G k)) inf_le_right)
  have h₂ := integralRank_family_le M V y (adjoinColumns M y)
    (columnImage_adjoinColumns M V y).le ε
    (fun j => (hy j V).trans (by linarith))
  rw [Fintype.card_fin] at h₂
  have h₃ : integralRank (adjoinColumns M y) U ≤ integralRank (adjoinColumns M y) V :=
    normalizedRank_antitone hG _ inf_le_left
  have h₄ : ε * (l + 1 : ℝ) = integralRank (adjoinColumns M y) U - r :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [h₂, h₃, h₄, hu V, he]

omit [T2Space G] in
theorem rankColumns_of_adjoinColumns (y : Fin l → Fin a → A)
    {x : Fin a → A} (hx : x ∈ rankColumns (adjoinColumns M y) r) : x ∈ rankColumns M r := by
  intro V
  refine le_trans ?_ (hx V)
  rw [integralRank_image, integralRank_image, columnImage_adjoinColumn,
    columnImage_adjoinColumn, columnImage_adjoinColumns]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Submodule.finrank_mono (sup_le_sup_right le_sup_left _))) (Nat.cast_nonneg _)

end B0188
