module

public import B0190.Pictures.IsomorphicPaths

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical
open B0062

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)

theorem hammingDist_inverse (σ τ : Equiv.Perm (Fin D)) :
    hammingDist σ τ = hammingDist σ⁻¹ τ⁻¹ := by
  rw [← hammingDist_mul_left σ⁻¹ σ τ, inv_mul_cancel,
    ← hammingDist_mul_right τ σ⁻¹ τ⁻¹, inv_mul_cancel, hammingDist_comm]

variable [Nonempty V] [NeZero N] {Δ Γ : Diagram P G a a}

theorem distance_of_solution (hΔ : Δ ∈ E) {l : List (Fin Δ.cells)} (hl : Δ.CellOrder ∅ l)
    (σ : Equiv.Perm (Fin D))
    (h : ∀ x y, R.Solution ⟨Δ, hΔ⟩ l x y → σ⁻¹ x = y) :
    (hammingDist (R.evaluate ⟨Δ, hΔ⟩ l) σ : ℝ) ≤ Δ.cells * (1 / (M + 1 : ℝ)) * D := by
  rw [hammingDist_inverse]
  have hb : hammingDist (R.evaluate ⟨Δ, hΔ⟩ l)⁻¹ σ⁻¹ * (M + 1) ≤ Δ.cells * D := by
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (R.card_no_solution ⟨Δ, hΔ⟩ hl)
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs =>
      (Finset.mem_filter.mp hx).2 (h x _ hs).symm⟩
  rw [show (Δ.cells : ℝ) * (1 / (M + 1 : ℝ)) * D = Δ.cells * D / (M + 1 : ℝ) by ring,
    le_div_iff₀ (by positivity)]
  exact_mod_cast hb

theorem isomorphic_bound (hΔ : Δ ∈ E) (hΓ : Γ ∈ E) (h : Δ.Isomorphic Γ) :
    (hammingDist (R.permutation Δ) (R.permutation Γ) : ℝ) ≤
      ((Γ.cells * (Γ.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) + Δ.cells * (1 / (M + 1 : ℝ)) * D := by
  obtain ⟨e⟩ := h.nonempty
  have hl := e.order_empty Δ.cellOrder_chosen
  let σ := R.evaluate ⟨Γ, hΓ⟩ (Δ.chosenOrder.map e.cell)
  have he : (hammingDist (R.permutation Δ) σ : ℝ) ≤ Δ.cells * (1 / (M + 1 : ℝ)) * D := by
    rw [R.permutation_eq hΔ]
    exact R.distance_of_solution hΔ Δ.cellOrder_chosen σ (fun _ _ hs =>
      R.solution_eq ⟨Γ, hΓ⟩ hl
        (Isomorphism.solution (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) e hs))
  rw [hammingDist_comm]
  have hb := hammingDist_triangle (R.permutation Γ) σ (R.permutation Δ)
  rw [hammingDist_comm σ (R.permutation Δ)] at hb
  exact le_trans (by exact_mod_cast hb) (add_le_add (R.permutation_bound hΓ hl) he)

end

end B0190.Statements.Diagram.FiniteReadings
