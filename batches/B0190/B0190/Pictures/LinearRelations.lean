module

public import B0190.Pictures.LinearReadings

@[expose] public section

namespace B0190.Statements.Diagram

open B0187

noncomputable section

open scoped Classical
open Matrix

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {M N D : ℕ} {E : Finset (Diagram P G a a)}

def rankDistance (x y : GL (Fin D) k) : ℝ := ((y.val - x.val).rank : ℝ)

theorem rankDistance_comm (x y : GL (Fin D) k) : rankDistance x y = rankDistance y x := by
  unfold rankDistance
  rw [← neg_sub, rank_neg_real]

theorem rankDistance_triangle (x y z : GL (Fin D) k) :
    rankDistance x z ≤ rankDistance x y + rankDistance y z := by
  unfold rankDistance
  have h := rank_add_le_real (y.val - x.val) (z.val - y.val)
  rwa [show y.val - x.val + (z.val - y.val) = z.val - x.val by abel] at h

theorem rankDistance_mul_left (x y z : GL (Fin D) k) :
    rankDistance (x * y) (x * z) = rankDistance y z := by
  rw [rankDistance, Units.val_mul, Units.val_mul, ← mul_sub, rank_unit_mul]
  rfl

theorem rankDistance_mul_right (x y z : GL (Fin D) k) :
    rankDistance (y * x) (z * x) = rankDistance y z := by
  rw [rankDistance, Units.val_mul, Units.val_mul, ← sub_mul, rank_mul_unit]
  rfl

theorem rankDistance_inv (x y : GL (Fin D) k) : rankDistance x⁻¹ y⁻¹ = rankDistance x y := by
  rw [← rankDistance_mul_left x, mul_inv_cancel, ← rankDistance_mul_right y, one_mul,
    inv_mul_cancel_right, rankDistance_comm]

structure RespectsLinearRelations (E : Finset (Diagram P G a a))
    (σ : Diagram P G a a → GL (Fin D) k) (δ : ℝ) : Prop where
  isomorphic : ∀ Δ ∈ E, ∀ Γ ∈ E, Δ.Isomorphic Γ → rankDistance (σ Δ) (σ Γ) ≤ δ
  deletion : ∀ Δ ∈ E, ∀ Γ ∈ E, Δ.IsDipoleDeletion Γ → rankDistance (σ Δ) (σ Γ) ≤ δ
  composite : ∀ Δ ∈ E, ∀ Γ ∈ E, ∀ Θ ∈ E, Δ.IsComposite Γ Θ →
    rankDistance (σ Δ * σ Γ) (σ Θ) ≤ δ

theorem RespectsLinearRelations.bound {σ : Diagram P G a a → GL (Fin D) k} {δ : ℝ}
    (h : RespectsLinearRelations E σ δ) {r : FreeGroup (Diagram P G a a)}
    (hr : testedRelations E r) : matrixLength (FreeGroup.lift σ r) ≤ δ := by
  rcases hr with ⟨Δ, hd, Γ, hg, ht, rfl⟩ | ⟨Δ, hd, Γ, hg, Θ, ht, hc, rfl⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, matrixLength_mul_inv]
    exact ht.elim (h.isomorphic Δ hd Γ hg) (h.deletion Δ hd Γ hg)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, matrixLength_mul_inv]
    exact h.composite Δ hd Γ hg Θ ht hc

theorem isLinearSofic_of_readings (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsLinearSofic k (G x))
    (ht : ∀ (L : Diagram P G a a) (E : Finset (Diagram P G a a)), L ∈ E →
      ∃ C : ℝ, 0 < C ∧ ∀ (z : L.Edge → ℕ) (δ : ℝ), 0 < δ →
        ∀ (N M D : ℕ), 0 < N → 0 < D →
        ∀ (B : L.MatrixBlocks k z (labelsOf E) δ) (A : RuleModel P B.Carrier N M)
          (p : ((x : α) × G x) → Equiv.Perm B.Carrier)
          (R : FiniteReadings E A p hn D), Nonempty B.Carrier →
          B.Matches p → (∀ x, p ⟨x, 1⟩ = 1) →
          RespectsLinearRelations E (R.matrix B.representation)
            (C * (δ + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D)) :
    B0062.Statements.IsLinearSofic k (pictureProduct P G g a) := by
  apply isLinearSofic_pictureProduct hn
  intro L hL F hf
  obtain ⟨E, he, hr⟩ := exists_diagram_test L F hf
  obtain ⟨C, hc, hb⟩ := ht L E he
  obtain ⟨z, n, hp, ha⟩ := exists_linear_readings k hn hL hs E he
  refine ⟨1 / (2 * n), by positivity, ?_⟩
  intro ε hε
  obtain ⟨δ, N, M, hδ, hN, hM, hle⟩ := exists_parameters L.cells n hε hc
  obtain ⟨B, A, p, D, R, hB, hD, hm, h₁, hsep⟩ := ha δ hδ N M hN hM
  refine ⟨D, FreeGroup.lift (R.matrix B.representation), hD, fun r h => ?_, ?_⟩
  · exact ((hb z δ hδ N M D hN hD B A p R hB hm h₁).bound (hr r h)).trans
      (mul_le_mul_of_nonneg_right hle (by positivity))
  · intro r hr
    rw [Finset.mem_singleton.mp hr, FreeGroup.lift_apply_of]
    exact hsep

end

end B0190.Statements.Diagram
