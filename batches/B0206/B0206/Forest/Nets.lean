module

public import B0206.Forest.Packing
public import B0206.Forest.Tree

@[expose] public section

namespace B0206.Forest

open B0206.Base

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
  (h2 : 2 ≤ σ.step)

include h2 in
theorem exists_net {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    ∃ Z : Finset (CoordinateSpace 𝔤), (∀ z ∈ Z, σ.coordinateDist 0 z ≤ M) ∧
      (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → r ≤ σ.coordinateDist z z') ∧
      ∀ x, σ.coordinateDist 0 x ≤ M → ∃ z ∈ Z, σ.coordinateDist z x < r := by
  classical
  by_contra hne
  push Not at hne
  have key : ∀ n : ℕ, ∃ Z : Finset (CoordinateSpace 𝔤), (∀ z ∈ Z, σ.coordinateDist 0 z ≤ M) ∧
      (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → r ≤ σ.coordinateDist z z') ∧ Z.card = n := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨Z, hZ1, hZ2, hZ3⟩ := ih
      obtain ⟨x, hx, hfar⟩ := hne Z hZ1 hZ2
      have hxZ : x ∉ Z := fun hx' => by
        have := hfar x hx'
        rw [coordinateDist_self] at this
        linarith
      refine ⟨insert x Z, ?_, ?_, by rw [Finset.card_insert_of_notMem hxZ, hZ3]⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hx
        · exact hZ1 z hz
      · intro z hz z' hz' hne'
        rw [Finset.mem_insert] at hz hz'
        rcases hz with hz | hz <;> rcases hz' with hz' | hz'
        · exact absurd (hz.trans hz'.symm) hne'
        · subst hz
          rw [σ.coordinateDist_comm h2]
          exact hfar z' hz'
        · subst hz'
          exact hfar z hz
        · exact hZ2 z hz z' hz' hne'
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (M + 1) / r + 1) ^ homDim σ)
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ := key n
  have h := card_le_of_separated σ h2 Z hr hZ2 0 (R := M + 1) (by linarith)
  rw [Finset.filter_true_of_mem fun z hz => by linarith [hZ1 z hz], hZ3] at h
  linarith

noncomputable def levelNet (M : ℝ) (j : ℤ) : Finset (CoordinateSpace 𝔤) :=
  if h : 0 < M then Classical.choose (exists_net σ h2 h (scale_pos j)) else ∅

theorem levelNet_spec {M : ℝ} (hM : 0 < M) (j : ℤ) :
    (∀ z ∈ levelNet σ h2 M j, σ.coordinateDist 0 z ≤ M) ∧
      (∀ z ∈ levelNet σ h2 M j, ∀ z' ∈ levelNet σ h2 M j, z ≠ z' →
        scale j ≤ σ.coordinateDist z z') ∧
      ∀ x, σ.coordinateDist 0 x ≤ M → ∃ z ∈ levelNet σ h2 M j, σ.coordinateDist z x < scale j := by
  unfold levelNet
  rw [dite_eq_left hM]
  exact Classical.choose_spec (exists_net σ h2 hM (scale_pos j))

noncomputable def levelParent (M : ℝ) (j : ℤ) (z : CoordinateSpace 𝔤) : CoordinateSpace 𝔤 :=
  if h : 0 < M ∧ σ.coordinateDist 0 z ≤ M then
    Classical.choose ((levelNet_spec σ h2 h.1 (j - 1)).2.2 z h.2) else 0

theorem levelParent_spec {M : ℝ} (hM : 0 < M) (j : ℤ) {z : CoordinateSpace 𝔤}
    (hz : σ.coordinateDist 0 z ≤ M) :
    levelParent σ h2 M j z ∈ levelNet σ h2 M (j - 1) ∧
      σ.coordinateDist (levelParent σ h2 M j z) z < scale (j - 1) := by
  unfold levelParent
  rw [dite_eq_left ⟨hM, hz⟩]
  exact Classical.choose_spec ((levelNet_spec σ h2 hM (j - 1)).2.2 z hz)

noncomputable def netTree (bottom top : ℤ) {M : ℝ} (hM : 0 < M) : NetTree σ where
  bottom := bottom
  top := top
  net := levelNet σ h2 M
  parentPoint := levelParent σ h2 M
  parentPoint_mem j z _ hz := (levelParent_spec σ h2 hM j ((levelNet_spec σ h2 hM j).1 z hz)).1
  coordinateDist_parentPoint_lt j z _ hz :=
    (levelParent_spec σ h2 hM j ((levelNet_spec σ h2 hM j).1 z hz)).2

end B0206.Forest
