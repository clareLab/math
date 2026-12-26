module

public import B0139.Commutant.Layers

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

theorem invariant_subspace_approximation (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h)
    (hκ : 0 < κ) (hG : HasSpectralGap U κ) :
    ∀ n : ℕ, ∀ R : Submodule ℂ V, IsInvariantUnder U R → finrank ℂ R = n →
      ∀ W : Submodule ℂ V, W ≤ R →
        ((∀ Y, IsInvariantUnder U Y → Y ≤ R → 2 * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ Y) →
          κ * h * finrank ℂ W ≤ 2 * mapDefect U W) ∧
        ∃ Y, IsInvariantUnder U Y ∧ Y ≤ R ∧ κ * h * subspaceDistance W Y ≤ 2 * mapDefect U W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hR hRn W hWR
  have hκh : 0 < κ * h := mul_pos hκ (by exact_mod_cast hh)
  have hD0 := mapDefect_nonneg U W
  by_cases hR0 : R = ⊥
  · have hW0 : W = ⊥ := le_bot_iff.1 (hR0 ▸ hWR)
    subst hW0
    refine ⟨fun _ => by simp [hD0], ⊥, isInvariantUnder_bot U, bot_le, ?_⟩
    have h0 : finrank ℂ ↥((⊥ : Submodule ℂ V) ⊓ ⊥) = 0 :=
      Submodule.finrank_eq_zero.2 (le_bot_iff.1 inf_le_left)
    simp [subspaceDistance, h0, hD0]
  obtain ⟨Y1, hY1, hY1R, hY10, hmax⟩ := exists_top_subspace U W R hR hR0
  set W1 := W ⊓ Y1
  set W2 := W.map (projectionOnto Y1ᗮ)
  set R' := Y1ᗮ ⊓ R
  have hR' : IsInvariantUnder U R' := hY1.orthogonal.inf hR
  have hdimR : finrank ℂ Y1 + finrank ℂ R' = finrank ℂ R :=
    Submodule.finrank_add_inf_finrank_orthogonal hY1R
  have hY1pos : 0 < finrank ℂ Y1 :=
    Nat.pos_of_ne_zero fun h0 => hY10 (Submodule.finrank_eq_zero.1 h0)
  have hlt : finrank ℂ R' < n := by omega
  have hW2R' : W2 ≤ R' := map_projectionOnto_le hY1R hWR
  obtain ⟨ihA, ihB⟩ := ih _ hlt R' hR' rfl W2 hW2R'
  have hlay := mapDefect_layers hY1 W
  have hWdim := finrank_eq_map_add_inf Y1 W
  have hW1Y1 : W1 ≤ Y1 := inf_le_right
  have hss1 : ∀ Y, IsInvariantUnder U Y → Y ≤ Y1 →
      finrank ℂ Y1 * finrank ℂ ↥(W1 ⊓ Y) ≤ finrank ℂ W1 * finrank ℂ Y := by
    intro Y hY hYY1
    have e : W1 ⊓ Y = W ⊓ Y := by
      simp only [W1]
      rw [inf_assoc, inf_eq_right.2 hYY1]
    rw [e]
    by_cases hY0 : Y = ⊥
    · subst hY0
      simp
    · have := hmax Y hY (hYY1.trans hY1R) hY0
      linarith [Nat.mul_comm (finrank ℂ ↥(W ⊓ Y)) (finrank ℂ Y1)]
  have hsemi := semistable_mapDefect_of_le U hh hκ hG hY1 hW1Y1 hss1
  have hlayer : ∀ Y'', IsInvariantUnder U Y'' → Y'' ≤ R' →
      finrank ℂ ↥(W2 ⊓ Y'') * finrank ℂ Y1 ≤ finrank ℂ W1 * finrank ℂ Y'' := by
    intro Y'' hY'' hY''R'
    have hY''o : Y'' ≤ Y1ᗮ := hY''R'.trans inf_le_left
    have hsum := finrank_inf_sup_layers (W := W) hY''o
    have hsup := finrank_sup_orthogonal hY''o
    by_cases hY''0 : Y'' = ⊥
    · subst hY''0
      simp
    · have hne : Y1 ⊔ Y'' ≠ ⊥ := fun h0 => hY10 (le_bot_iff.1 (h0 ▸ le_sup_left))
      have := hmax (Y1 ⊔ Y'') (hY1.sup hY'') (sup_le hY1R (hY''R'.trans inf_le_right)) hne
      rw [hsum, hsup] at this
      nlinarith
  have hY1r : (0 : ℝ) < finrank ℂ Y1 := by exact_mod_cast hY1pos
  have partA : (∀ Y, IsInvariantUnder U Y → Y ≤ R → 2 * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ Y) →
      κ * h * finrank ℂ W ≤ 2 * mapDefect U W := by
    intro hyp
    have h1 : 2 * finrank ℂ W1 ≤ finrank ℂ Y1 := hyp Y1 hY1 hY1R
    have h2 : κ * h * finrank ℂ W1 ≤ 2 * mapDefect U W1 := by
      have h1' : (2 : ℝ) * finrank ℂ W1 ≤ finrank ℂ Y1 := by exact_mod_cast h1
      have hW1n : (0 : ℝ) ≤ finrank ℂ W1 := Nat.cast_nonneg _
      have : κ * h * finrank ℂ W1 * (finrank ℂ Y1 / 2) ≤ finrank ℂ Y1 * mapDefect U W1 := by
        refine le_trans ?_ hsemi
        have : (finrank ℂ Y1 : ℝ) / 2 ≤ finrank ℂ Y1 - finrank ℂ W1 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    have hyp2 : ∀ Y'', IsInvariantUnder U Y'' → Y'' ≤ R' →
        2 * finrank ℂ ↥(W2 ⊓ Y'') ≤ finrank ℂ Y'' := by
      intro Y'' hY'' hY''R'
      have := hlayer Y'' hY'' hY''R'
      have h3 : 2 * finrank ℂ ↥(W2 ⊓ Y'') * finrank ℂ Y1 ≤ finrank ℂ Y'' * finrank ℂ Y1 := by
        nlinarith
      exact Nat.le_of_mul_le_mul_right h3 hY1pos
    have h4 := ihA hyp2
    have hWdim' : (finrank ℂ W : ℝ) = finrank ℂ W2 + finrank ℂ W1 := by exact_mod_cast hWdim
    have hD1 := mapDefect_nonneg U W1
    rw [hWdim']
    linarith
  refine ⟨partA, ?_⟩
  by_cases hall : ∀ Y, IsInvariantUnder U Y → Y ≤ R → 2 * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ Y
  · refine ⟨⊥, isInvariantUnder_bot U, bot_le, ?_⟩
    have := partA hall
    have h0 : finrank ℂ ↥(W ⊓ (⊥ : Submodule ℂ V)) = 0 :=
      Submodule.finrank_eq_zero.2 (inf_bot_eq W)
    simpa [subspaceDistance, h0] using this
  · push Not at hall
    obtain ⟨Y0, hY0, hY0R, hY0lt⟩ := hall
    have hY00 : Y0 ≠ ⊥ := by
      intro h0
      subst h0
      have h0' : finrank ℂ ↥(W ⊓ (⊥ : Submodule ℂ V)) = 0 :=
        Submodule.finrank_eq_zero.2 (inf_bot_eq W)
      rw [h0'] at hY0lt
      simp at hY0lt
    have hm := hmax Y0 hY0 hY0R hY00
    have hbig : finrank ℂ Y1 < 2 * finrank ℂ W1 := by
      have hpos : 0 < finrank ℂ ↥(W ⊓ Y0) := by omega
      nlinarith
    obtain ⟨Y', hY', hY'R', hY'd⟩ := ihB
    have hY'o : Y' ≤ Y1ᗮ := hY'R'.trans inf_le_left
    refine ⟨Y1 ⊔ Y', hY1.sup hY', sup_le hY1R (hY'R'.trans inf_le_right), ?_⟩
    have hdist : subspaceDistance W (Y1 ⊔ Y') =
        ((finrank ℂ Y1 : ℝ) - finrank ℂ W1) + subspaceDistance W2 Y' := by
      rw [subspaceDistance, subspaceDistance, finrank_inf_sup_layers (W := W) hY'o,
        finrank_sup_orthogonal hY'o]
      have hWdim' : (finrank ℂ W : ℝ) = finrank ℂ W2 + finrank ℂ W1 := by exact_mod_cast hWdim
      push_cast
      rw [hWdim']
      ring
    have h2 : κ * h * ((finrank ℂ Y1 : ℝ) - finrank ℂ W1) ≤ 2 * mapDefect U W1 := by
      have hbig' : (finrank ℂ Y1 : ℝ) < 2 * finrank ℂ W1 := by exact_mod_cast hbig
      have hgap : (0 : ℝ) ≤ finrank ℂ Y1 - finrank ℂ W1 := by
        have : finrank ℂ W1 ≤ finrank ℂ Y1 := Submodule.finrank_mono hW1Y1
        have : (finrank ℂ W1 : ℝ) ≤ finrank ℂ Y1 := by exact_mod_cast this
        linarith
      have : κ * h * (finrank ℂ Y1 / 2) * ((finrank ℂ Y1 : ℝ) - finrank ℂ W1) ≤
          finrank ℂ Y1 * mapDefect U W1 := by
        refine le_trans ?_ hsemi
        have : (finrank ℂ Y1 : ℝ) / 2 ≤ finrank ℂ W1 := by linarith
        have := mul_le_mul_of_nonneg_right this hgap
        nlinarith
      nlinarith
    rw [hdist]
    linarith

end B0139
