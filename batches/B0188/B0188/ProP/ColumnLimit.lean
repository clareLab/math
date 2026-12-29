module

public import B0188.ProP.ProjectedSpan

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

theorem integralRank_adjoinColumn_eq {V : OpenNormalSubgroup G} {x y : Fin a → A}
    (h : projectedColumn V k a x = projectedColumn V k a y) :
    integralRank (adjoinColumn M x) V = integralRank (adjoinColumn M y) V := by
  rw [integralRank_image, integralRank_image, columnImage_adjoinColumn, columnImage_adjoinColumn,
    cyclicImage, cyclicImage, h]

variable [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p] (hG : IsProPGroup p G)
  {r : ℝ} (hu : ∀ U, integralRank M U ≤ r)
  (ha : ∀ η : ℝ, 0 < η → ∃ U, r - η ≤ integralRank M U)

include hG hu ha in
theorem integralRank_completedLimit {l : Filter ι} (φ : Dual k (ι → k))
    (hφ : ∀ y, (∀ᶠ i in l, y i = 0) → φ y = 0)
    (x : ι → Fin a → A)
    (hx : ∀ U, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, integralRank (adjoinColumn M (x i)) U ≤ r + ε)
    (V : OpenNormalSubgroup G) :
    integralRank (adjoinColumn M (fun j => completedLimit φ (fun i => x i j))) V ≤ r := by
  classical
  let z := fun j => completedLimit φ (fun i => x i j)
  let d := (finrank k (Fin a → MonoidAlgebra k (GroupQuotient V)) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  by_contra! h
  let ε := (integralRank (adjoinColumn M z) V - r) / (2 * d + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨W, hw⟩ := ha ε he
  let U := V ⊓ W
  let B := {y : Fin a → A | integralRank (adjoinColumn M y) U ≤ r + ε}
  have hz : projectedColumn V k a z ∈ Submodule.span k (projectedColumn V k a '' B) := by
    change (fun j => quotientEvaluation k V (completedLimit φ (fun i => x i j))) ∈ _
    rw [completedLimit_apply]
    apply linearLimit_mem φ hφ
    exact (hx U ε he).mono fun i hi => Submodule.subset_span ⟨x i, hi, rfl⟩
  have h₁ : r - ε ≤ integralRank M U :=
    hw.trans (normalizedRank_antitone hG (M.map (toLocalization G k)) inf_le_right)
  obtain ⟨y, hy, h₂⟩ := exists_column_of_projected_span M V U B z hz (2 * ε)
    (by positivity) (fun y hy => (show integralRank (adjoinColumn M y) U ≤ r + ε from hy).trans
      (by linarith))
  have h₃ : integralRank (adjoinColumn M z) V ≤ integralRank (adjoinColumn M y) U := by
    rw [← integralRank_adjoinColumn_eq M hy]
    exact normalizedRank_antitone hG _ inf_le_left
  have h₄ : ε * (2 * d + 1) = integralRank (adjoinColumn M z) V - r :=
    div_mul_cancel₀ _ (by positivity)
  change integralRank (adjoinColumn M y) U ≤ integralRank M U + d * (2 * ε) at h₂
  linarith only [he, h₄, h₃, h₂, hu U]

end B0188
