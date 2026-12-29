module

public import B0190.Pictures.SeamErrors

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical
open B0062

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}

theorem composite_distance [∀ x, Group (G x)] (R : FiniteReadings E A p hn D) {Δ Γ Θ : E}
    {l : List (Fin Δ.val.cells)} {k : List (Fin Γ.val.cells)}
    (e : CompositeSites Δ.val Γ.val Θ.val) (hl : Δ.val.CellOrder ∅ l)
    (hk : Γ.val.CellOrder ∅ k) :
    hammingDist (R.evaluate Δ l * R.evaluate Γ k)
      (R.evaluate Θ (l.map e.first ++ k.map e.second)) ≤
    (Finset.univ.filter fun x => ¬ R.Solution Δ l x ((R.evaluate Δ l)⁻¹ x)).card +
    (Finset.univ.filter fun y => ¬ R.Solution Γ k y ((R.evaluate Γ k)⁻¹ y)).card +
    (Finset.univ.filter fun y => ¬ e.RespectsSeam p (R.boundary.symm y).1.1).card := by
  let σ := R.evaluate Δ l
  let τ := R.evaluate Γ k
  let ρ := R.evaluate Θ (l.map e.first ++ k.map e.second)
  let U := Finset.univ.filter fun x => ¬ R.Solution Δ l x (σ⁻¹ x)
  let W := Finset.univ.filter fun y => ¬ R.Solution Γ k y (τ⁻¹ y)
  let Z := Finset.univ.filter fun y => ¬ e.RespectsSeam p (R.boundary.symm y).1.1
  have hh : (Finset.univ.filter fun x => (σ * τ)⁻¹ x ≠ ρ⁻¹ x) ⊆
      U ∪ W.image σ ∪ Z.image σ := by
    intro x hx
    by_contra he
    have hu : R.Solution Δ l x (σ⁻¹ x) := by
      by_contra h
      exact he (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have hw : R.Solution Γ k (σ⁻¹ x) (τ⁻¹ (σ⁻¹ x)) := by
      by_contra h
      exact he (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Equiv.apply_symm_apply _ _⟩)))
    have hz : e.RespectsSeam p (R.boundary.symm (σ⁻¹ x)).1.1 := by
      by_contra h
      exact he (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Equiv.apply_symm_apply _ _⟩))
    apply (Finset.mem_filter.mp hx).2
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    exact (R.solution_eq Θ (e.order hl hk) (CompositeSites.solution
      (Δ := Δ) (Γ := Γ) (Θ := Θ) e hz hu hw)).symm
  rw [hammingDist_inverse]
  exact (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _)) Finset.card_image_le))

theorem solution_error [Nonempty V] [NeZero N] (R : FiniteReadings E A p hn D)
    (Δ : E) {l} (hl : Δ.val.CellOrder ∅ l) :
    ((Finset.univ.filter fun x => ¬ R.Solution Δ l x ((R.evaluate Δ l)⁻¹ x)).card : ℝ) ≤
      Δ.val.cells * (1 / (M + 1 : ℝ)) * D := by
  rw [show (Δ.val.cells : ℝ) * (1 / (M + 1 : ℝ)) * D =
    Δ.val.cells * D / (M + 1 : ℝ) by ring, le_div_iff₀ (by positivity)]
  exact_mod_cast R.card_no_solution Δ hl

variable [∀ x, Group (G x)] {L : Diagram P G a a} {ε : ℝ} {z : L.Edge → ℕ}
  {B : L.PermutationBlocks z (labelsOf E) ε} {T : RuleModel P B.Carrier N M}

theorem composite_bound [Nonempty B.Carrier] [NeZero N]
    (R : FiniteReadings E T B.labelPermutation hn D)
    {Δ Γ Θ : Diagram P G a a} (hΔ : Δ ∈ E) (hΓ : Γ ∈ E) (hΘ : Θ ∈ E)
    (h : Δ.IsComposite Γ Θ) :
    (hammingDist (R.permutation Δ * R.permutation Γ) (R.permutation Θ) : ℝ) ≤
      (Δ.cells * (1 / (M + 1 : ℝ)) * D + Γ.cells * (1 / (M + 1 : ℝ)) * D +
        a.length * (ε * D)) + ((Θ.cells * (Θ.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) := by
  obtain ⟨e⟩ := h.sites
  let i : E := ⟨Δ, hΔ⟩
  let j : E := ⟨Γ, hΓ⟩
  let k : E := ⟨Θ, hΘ⟩
  let l := Δ.chosenOrder.map e.first ++ Γ.chosenOrder.map e.second
  have he := R.composite_distance (Δ := i) (Γ := j) (Θ := k) e Δ.cellOrder_chosen
    Γ.cellOrder_chosen
  have hs := CompositeSites.seam_errors (Δ := i) (Γ := j) (Θ := k) e B R.boundary
  have ha := add_le_add (add_le_add (R.solution_error i Δ.cellOrder_chosen)
    (R.solution_error j Γ.cellOrder_chosen)) hs
  have hb := R.permutation_bound hΘ (e.order Δ.cellOrder_chosen Γ.cellOrder_chosen)
  rw [hammingDist_comm] at hb
  rw [R.permutation_eq hΔ, R.permutation_eq hΓ]
  have ht := (Nat.cast_le (α := ℝ)).mpr he
  rw [Nat.cast_add, Nat.cast_add] at ht
  refine le_trans ?_ (add_le_add (ht.trans ha) hb)
  exact_mod_cast hammingDist_triangle (R.evaluate i Δ.chosenOrder * R.evaluate j Γ.chosenOrder)
    (R.evaluate k l) (R.permutation Θ)

end

end B0190.Statements.Diagram.FiniteReadings
