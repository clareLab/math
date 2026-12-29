module

public import B0188.ProP.ApproximateDerivative
public import B0188.ProP.CompletedLimit

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module FoxDerivatives

universe u v w z

variable {k : Type u} [Field k] {ι : Type w} {Y : Type z} [AddCommGroup Y] [Module k Y]
  [FiniteDimensional k Y]

theorem finrank_sup_family_le [Fintype ι] (W : Submodule k Y) (F : ι → Submodule k Y)
    (δ : ℝ) (h : ∀ i, (finrank k (W ⊔ F i : Submodule k Y) : ℝ) ≤ finrank k W + δ) :
    (finrank k (W ⊔ ⨆ i, F i : Submodule k Y) : ℝ) ≤ finrank k W + Fintype.card ι * δ := by
  classical
  suffices ∀ s : Finset ι, (finrank k (W ⊔ ⨆ i ∈ s, F i : Submodule k Y) : ℝ) ≤
      finrank k W + s.card * δ by
    have hu : (⨆ i ∈ (Finset.univ : Finset ι), F i) = ⨆ i, F i :=
      le_antisymm (iSup_le fun i => iSup_le fun _ => le_iSup F i)
        (iSup_le fun i => le_iSup₂_of_le i (Finset.mem_univ _) le_rfl)
    have h' := this Finset.univ
    rw [hu, Finset.card_univ] at h'
    exact h'
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ :=
      bot_unique (iSup_le fun i => iSup_le fun hi => absurd hi (Finset.notMem_empty _))
    rw [he, sup_bot_eq]
    simp
  | @insert i s hi ih =>
    let U := W ⊔ ⨆ j ∈ s, F j
    have hl : W ≤ U ⊓ (W ⊔ F i) := le_inf le_sup_left le_sup_left
    have he := Submodule.finrank_sup_add_finrank_inf_eq U (W ⊔ F i)
    have hh : (finrank k (U ⊔ (W ⊔ F i) : Submodule k Y) : ℝ) + finrank k W ≤
        finrank k U + finrank k (W ⊔ F i : Submodule k Y) := by
      exact_mod_cast (Nat.add_le_add_left (Submodule.finrank_mono hl) _).trans he.le
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.iSup_insert,
      show W ⊔ (F i ⊔ ⨆ j ∈ s, F j) = U ⊔ (W ⊔ F i) by
        unfold U
        simp only [sup_assoc, sup_comm, sup_left_comm]
        rw [← sup_assoc W W, sup_idem]]
    change (finrank k U : ℝ) ≤ _ at ih
    linarith only [hh, ih, h i]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c) (U : OpenNormalSubgroup G)

def projectedColumn (k : Type u) [Field k] (a : ℕ) :
    (Fin a → completedGroupAlgebra G k) →ₗ[k] Fin a → MonoidAlgebra k (GroupQuotient U) :=
  LinearMap.pi fun i => (quotientEvaluation k U).toLinearMap ∘ₗ LinearMap.proj i

def columnImage :=
  range (matrixColumns (M.map (quotientEvaluation k U)))

def cyclicImage (U : OpenNormalSubgroup G) (y : Fin a → completedGroupAlgebra G k) :=
  range (columnAction (projectedColumn U k a y))

theorem integralRank_image :
    integralRank M U = (finrank k (columnImage M U) : ℝ) / Nat.card (GroupQuotient U) := by
  let _ := Fintype.ofFinite (GroupQuotient U)
  rw [integralRank_eq, columnImage, finrank_matrixColumns]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem columnImage_adjoinColumn (y : Fin a → completedGroupAlgebra G k) :
    columnImage (adjoinColumn M y) U = columnImage M U ⊔ cyclicImage U y := by
  rw [columnImage, map_adjoinColumn, matrixColumns_adjoinColumn]
  rfl

theorem integralRank_adjoinColumn (y : Fin a → completedGroupAlgebra G k) :
    integralRank M U ≤ integralRank (adjoinColumn M y) U := by
  rw [integralRank_image, integralRank_image, columnImage_adjoinColumn]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono le_sup_left))
    (Nat.cast_nonneg _)

theorem integralRank_family_le [Fintype ι] (y : ι → Fin a → completedGroupAlgebra G k)
    {d : ℕ} (N : Mat (completedGroupAlgebra G k) a d)
    (hn : columnImage N U ≤ columnImage M U ⊔ ⨆ i, cyclicImage U (y i)) (ε : ℝ)
    (hy : ∀ i, integralRank (adjoinColumn M (y i)) U ≤ integralRank M U + ε) :
    integralRank N U ≤ integralRank M U + Fintype.card ι * ε := by
  let D := (Nat.card (GroupQuotient U) : ℝ)
  have hd : 0 < D := by unfold D; exact_mod_cast Nat.card_pos
  have hh (i : ι) :
      (finrank k (columnImage M U ⊔ cyclicImage U (y i) : Submodule k _) : ℝ) ≤
        finrank k (columnImage M U) + ε * D := by
    have h := hy i
    rw [integralRank_image, integralRank_image, columnImage_adjoinColumn, div_le_iff₀ hd,
      add_mul, div_mul_cancel₀ _ hd.ne'] at h
    exact h
  rw [integralRank_image, integralRank_image, div_le_iff₀ hd,
    add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc]
  exact (Nat.cast_le.mpr (Submodule.finrank_mono hn)).trans
    (finrank_sup_family_le _ _ _ hh)

end B0188
