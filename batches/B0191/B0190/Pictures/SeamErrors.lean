module

public import B0190.Pictures.CoordinateErrors

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open B0062

variable {α I : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {M N D : ℕ} {E : Finset (Diagram P G a a)} {L : Diagram P G a a}
  {F : ∀ x, Finset (G x)} {ε : ℝ} {z : L.Edge → ℕ}

namespace PermutationBlocks

variable (B : L.PermutationBlocks z F ε)

theorem label_error {x : α} {g h : G x} (hg : g ∈ F x) (hh : h ∈ F x) :
    (hammingDist (B.labelPermutation ⟨x, g * h⟩ * (B.labelPermutation ⟨x, g⟩)⁻¹)
      (B.labelPermutation ⟨x, h⟩) : ℝ) ≤ ε * Fintype.card B.Carrier := by
  rw [← hammingDist_mul_right (B.labelPermutation ⟨x, g⟩), inv_mul_cancel_right]
  let q := Equiv.refl L.Edge
  have he : B.labelPermutation ⟨x, h⟩ * B.labelPermutation ⟨x, g⟩ =
      Equiv.prodCongr q ((B.perm x g * B.perm x h)⁻¹) := by
    rw [mul_inv_rev]
    rfl
  rw [he]
  change (hammingDist (Equiv.prodCongr q ((B.perm x (g * h))⁻¹))
    (Equiv.prodCongr q ((B.perm x g * B.perm x h)⁻¹)) : ℝ) ≤ _
  rw [hammingDist_prodCongr_right, ← FiniteReadings.hammingDist_inverse, Nat.cast_mul]
  have hb := mul_le_mul_of_nonneg_left ((B.approximation x).2.2 g hg h hh)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card L.Edge))
  simpa only [Carrier, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_left_comm (Fintype.card L.Edge : ℝ) ε] using hb

end PermutationBlocks

namespace CompositeSites

variable [Fintype I] {d : I → Fin (M + 1) → ℕ} {Δ Γ Θ : E}
  (e : CompositeSites Δ.val Γ.val Θ.val)
  (B : L.PermutationBlocks z (labelsOf E) ε)
  (b : Configurations d (Fin a.length → B.Carrier × Fin N) D ≃ Fin D)

theorem seam_errors :
    ((Finset.univ.filter fun y => ¬ e.RespectsSeam B.labelPermutation (b.symm y).1.1).card :
      ℝ) ≤ a.length * (ε * D) := by
  let X (j : Fin a.length) := Δ.val.label (Δ.val.endEquiv j).val
  let Y (j : Fin a.length) := Γ.val.label (Γ.val.startEquiv j).val
  let Z (j : Fin a.length) := Θ.val.label (e.source (.inl (Δ.val.endEquiv j).val))
  let σ j := B.labelPermutation (Z j) * (B.labelPermutation (X j))⁻¹
  let τ j := B.labelPermutation (Y j)
  let Q (j : Fin a.length) (y : Fin D) :=
    σ j ((b.symm y).1.1 j).1 ≠ τ j ((b.symm y).1.1 j).1
  have hh (j) : ((Finset.univ.filter (Q j)).card : ℝ) ≤ ε * D := by
    have hm : (hammingDist (σ j) (τ j) : ℝ) ≤ ε * Fintype.card B.Carrier := by
      obtain ⟨x, g, h, hx, hy, hz⟩ := (e.seam (Δ.val.endEquiv j).val j
        (Equiv.apply_symm_apply _ _)).2
      have h₁ := mem_labelsOf Δ.property (Δ.val.endEquiv j).val
      have h₂ := mem_labelsOf Γ.property (Γ.val.startEquiv j).val
      change X j = _ at hx
      change Y j = _ at hy
      change Z j = _ at hz
      change (X j).2 ∈ labelsOf E (X j).1 at h₁
      change (Y j).2 ∈ labelsOf E (Y j).1 at h₂
      rw [hx] at h₁
      rw [hy] at h₂
      unfold σ τ
      rw [hx, hy, hz]
      exact B.label_error h₁ h₂
    have ht := card_coordinate_error b j (σ j) (τ j) ε hm
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) ht
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  have hc := card_exists_error Q (ε * D) hh
  rw [Fintype.card_fin] at hc
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hc
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra he
  exact (Finset.mem_filter.mp hy).2 fun j => not_not.mp fun hj => he ⟨j, hj⟩

end CompositeSites

end

end B0190.Statements.Diagram
