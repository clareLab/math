module

public import B0190.Pictures.SeparatingReadings

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open B0062

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {M N D : ℕ}

def testedRelations (E : Finset (Diagram P G a a)) (r : FreeGroup (Diagram P G a a)) : Prop :=
  (∃ Δ ∈ E, ∃ Γ ∈ E, (Δ.Isomorphic Γ ∨ Δ.IsDipoleDeletion Γ) ∧
    r = FreeGroup.of Δ * (FreeGroup.of Γ)⁻¹) ∨
  ∃ Δ ∈ E, ∃ Γ ∈ E, ∃ Θ ∈ E, Δ.IsComposite Γ Θ ∧
    r = FreeGroup.of Δ * FreeGroup.of Γ * (FreeGroup.of Θ)⁻¹

theorem testedRelations.mono {E F : Finset (Diagram P G a a)} {r : FreeGroup (Diagram P G a a)}
    (h : testedRelations E r) (he : E ⊆ F) : testedRelations F r := by
  rcases h with ⟨Δ, hd, Γ, hg, h⟩ | ⟨Δ, hd, Γ, hg, Θ, ht, h⟩
  · exact .inl ⟨Δ, he hd, Γ, he hg, h⟩
  · exact .inr ⟨Δ, he hd, Γ, he hg, Θ, he ht, h⟩

theorem exists_diagram_test (L : Diagram P G a a) (F : Finset (FreeGroup (Diagram P G a a)))
    (hf : (F : Set _) ⊆ diagramRelations P G a) :
    ∃ E : Finset (Diagram P G a a), L ∈ E ∧ ∀ r ∈ F, testedRelations E r := by
  induction F using Finset.induction_on with
  | empty => exact ⟨{L}, by simp⟩
  | insert r F hr ih =>
    obtain ⟨E, hL, he⟩ := ih fun _ h => hf (Finset.mem_insert_of_mem h)
    have aux : ∃ T : Finset (Diagram P G a a), testedRelations T r := by
      rcases hf (Finset.mem_insert_self _ _) with ⟨Δ, Γ, h⟩ | ⟨Δ, Γ, Θ, h⟩
      · exact ⟨{Δ, Γ}, .inl ⟨Δ, by simp, Γ, by simp, h⟩⟩
      · exact ⟨{Δ, Γ, Θ}, .inr ⟨Δ, by simp, Γ, by simp, Θ, by simp, h⟩⟩
    obtain ⟨T, ht⟩ := aux
    refine ⟨E ∪ T, Finset.mem_union_left _ hL, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ht.mono Finset.subset_union_right
    · exact (he s hs).mono Finset.subset_union_left

structure RespectsRelations (E : Finset (Diagram P G a a))
    (σ : Diagram P G a a → Equiv.Perm (Fin D))
    (δ : ℝ) : Prop where
  isomorphic : ∀ Δ ∈ E, ∀ Γ ∈ E, Δ.Isomorphic Γ → (hammingDist (σ Δ) (σ Γ) : ℝ) ≤ δ
  deletion : ∀ Δ ∈ E, ∀ Γ ∈ E, Δ.IsDipoleDeletion Γ → (hammingDist (σ Δ) (σ Γ) : ℝ) ≤ δ
  composite : ∀ Δ ∈ E, ∀ Γ ∈ E, ∀ Θ ∈ E, Δ.IsComposite Γ Θ →
    (hammingDist (σ Δ * σ Γ) (σ Θ) : ℝ) ≤ δ

theorem RespectsRelations.bound {E : Finset (Diagram P G a a)}
    {σ : Diagram P G a a → Equiv.Perm (Fin D)} {δ : ℝ} (h : RespectsRelations E σ δ)
    {r : FreeGroup (Diagram P G a a)} (hr : testedRelations E r) :
    (hammingDist (FreeGroup.lift σ r) 1 : ℝ) ≤ δ := by
  rcases hr with ⟨Δ, hd, Γ, hg, ht, rfl⟩ | ⟨Δ, hd, Γ, hg, Θ, ht, hc, rfl⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [← hammingDist_mul_right (σ Γ), inv_mul_cancel_right, one_mul]
    exact ht.elim (h.isomorphic Δ hd Γ hg) (h.deletion Δ hd Γ hg)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [← hammingDist_mul_right (σ Θ), inv_mul_cancel_right, one_mul]
    exact h.composite Δ hd Γ hg Θ ht hc

theorem exists_parameters (v n : ℕ) {ε C : ℝ} (hε : 0 < ε) (hc : 0 < C) :
    ∃ (δ : ℝ) (N M : ℕ), 0 < δ ∧ 0 < N ∧ 2 * v * n ≤ M + 1 ∧
      C * (δ + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)) ≤ ε := by
  let δ := ε / (4 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  let M := k + 2 * v * n
  have hm : (k : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (show k ≤ M + 1 by unfold M; omega)
  have hh : 1 / (k : ℝ) ≤ δ := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact ((div_lt_iff₀ hδ).mp hk).le
  have ht := (one_div_le_one_div_of_le hpos hm).trans hh
  refine ⟨δ, k, M, hδ, by exact_mod_cast hpos, by unfold M; omega, ?_⟩
  calc
    _ ≤ C * (4 * δ) := mul_le_mul_of_nonneg_left (by
      rw [show 2 / (M + 1 : ℝ) = 2 * (1 / (M + 1 : ℝ)) by ring]
      linarith) hc.le
    _ = ε := by unfold δ; field_simp

theorem isSofic_of_readings (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsSofic (G x))
    (ht : ∀ (L : Diagram P G a a) (E : Finset (Diagram P G a a)), L ∈ E →
      ∃ C : ℝ, 0 < C ∧ ∀ (z : L.Edge → ℕ) (δ : ℝ), 0 < δ →
        ∀ (N M D : ℕ), 0 < N → 0 < D →
        ∀ (B : L.PermutationBlocks z (labelsOf E) δ) (A : RuleModel P B.Carrier N M)
          (R : FiniteReadings E A B.labelPermutation hn D), Nonempty B.Carrier →
          RespectsRelations E R.permutation
            (C * (δ + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D)) :
    B0062.Statements.IsSofic (pictureProduct P G g a) := by
  apply isSofic_pictureProduct hn
  intro L hL F hf
  obtain ⟨E, he, hr⟩ := exists_diagram_test L F hf
  obtain ⟨C, hc, hb⟩ := ht L E he
  obtain ⟨z, n, hp, ha⟩ := exists_separating_readings hn hL hs E he
  refine ⟨1 / (2 * n), by positivity, ?_⟩
  intro ε hε
  obtain ⟨δ, N, M, hδ, hN, hM, hle⟩ := exists_parameters L.cells n hε hc
  obtain ⟨B, A, D, R, hB, hD, hsep⟩ := ha δ hδ N M hN hM
  refine ⟨D, R.permutation, hD, fun r h => ?_, hsep⟩
  exact ((hb z δ hδ N M D hN hD B A R hB).bound (hr r h)).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

end

end B0190.Statements.Diagram
