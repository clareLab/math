module

public import B0202.Statements.Main
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace B0202

noncomputable section

open B0191 Statements SoficGroups SoficGroups.KunThomInvariantOrthogonal
open scoped InnerProductSpace

variable {G : Type} [Group G]

theorem isGapPair_of_kazhdanPair (S : Finset G) (Q : KazhdanPair.{0,0} G) (hS : S.Nonempty)
    (hq : Q.generators ⊆ S) : IsGapPair S (Q.kazhdanConstant ^ 2 / (4 * S.card)) := by
  have hK := Q.positive
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  refine ⟨hS, by positivity, ?_⟩
  intro H _ _ _ π ξ hξ
  have he : 4 * S.card * (Q.kazhdanConstant ^ 2 / (4 * S.card)) = Q.kazhdanConstant ^ 2 := by
    field_simp
  rw [he]
  by_cases h0 : ξ = 0
  · rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨g, hg, hgap⟩ := kazhdan_generator_displacement_of_orthogonal_invariants Q π ξ h0 hξ
  calc Q.kazhdanConstant ^ 2 * ‖ξ‖ ^ 2 = (Q.kazhdanConstant * ‖ξ‖) ^ 2 := by ring
    _ ≤ ‖π g ξ - ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hgap 2
    _ ≤ ∑ s ∈ S, ‖π s ξ - ξ‖ ^ 2 :=
        Finset.single_le_sum (f := fun s => ‖π s ξ - ξ‖ ^ 2) (fun _ _ => sq_nonneg _) (hq hg)

def Statements.IsGapPair.kazhdanPair {S : Finset G} {κ : ℝ} (h : IsGapPair S κ) :
    KazhdanPair.{0,0} G where
  generators := S
  kazhdanConstant := 2 * Real.sqrt κ
  positive := by have := Real.sqrt_pos.mpr h.2.1; positivity
  invariant := by
    intro H _ _ _ π ξ hξ hs
    by_contra hne
    push Not at hne
    have hi : ∀ y : H, (∀ g, π g y = y) → ⟪y, ξ⟫_ℂ = 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · rw [hy0, inner_zero_left]
      · obtain ⟨g, hg⟩ := hne y hy0
        exact absurd (hy g) hg
    have hg := h.2.2 H π ξ hi
    have hlt : ∑ s ∈ S, ‖π s ξ - ξ‖ ^ 2 < ∑ _s ∈ S, (2 * Real.sqrt κ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty h.1 fun s hs' =>
        pow_lt_pow_left₀ (hs s hs') (norm_nonneg _) two_ne_zero
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt h.2.1.le] at hlt
    rw [hξ, one_pow, mul_one] at hg
    norm_num at hlt
    linarith

theorem Statements.IsGapPair.closure_eq_top {S : Finset G} {κ : ℝ} (h : IsGapPair S κ) :
    Subgroup.closure (S : Set G) = ⊤ :=
  closure_kazhdanPair h.kazhdanPair

theorem Statements.IsGapPair.countable {S : Finset G} {κ : ℝ} (h : IsGapPair S κ) :
    Countable G := by
  have hs : Set.range (fun s : S => (s : G)) = (S : Set G) := by
    ext x
    simp
  have hr : (FreeGroup.lift (fun s : S => (s : G))).range = ⊤ := by
    rw [FreeGroup.range_lift_eq_closure, hs]
    exact h.closure_eq_top
  exact (MonoidHom.range_eq_top.mp hr).countable

def KazhdanGapPair : Prop :=
  (∀ (G : Type) [Group G] (S : Finset G) (Q : SoficGroups.KazhdanPair.{0,0} G),
    S.Nonempty → Q.generators ⊆ S → IsGapPair S (Q.kazhdanConstant ^ 2 / (4 * S.card))) ∧
  ∀ (G : Type) [Group G] (S : Finset G) (κ : ℝ), IsGapPair S κ →
    (∃ Q : SoficGroups.KazhdanPair.{0,0} G, Q.generators = S ∧
      Q.kazhdanConstant = 2 * Real.sqrt κ) ∧ Subgroup.closure (S : Set G) = ⊤

theorem kazhdanGapPair : KazhdanGapPair := by
  refine ⟨fun G _ S Q hS hq => isGapPair_of_kazhdanPair S Q hS hq, ?_⟩
  intro G _ S κ h
  exact ⟨⟨h.kazhdanPair, rfl, rfl⟩, h.closure_eq_top⟩

end

end B0202
