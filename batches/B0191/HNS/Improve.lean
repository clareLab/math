module

public import HNS.LocalModel
public import NonSoficSlice

/-!
# Improvement of almost-centralizers on a core with local relations

The improvement theorem of the OpenAI development asks for a map `φ : G → Perm V`
given by word evaluation that is multiplicative, off an exceptional set, for
pairs of bounded word length.  `LocalRel` supplies exactly that.  The result:
there is a radius `r` such that every expanding permutation system with
`r`-local relations off a small set has the improvement property at every
tolerance in the admissible range.
-/

@[expose] public section

namespace HNS

open Finset

/-- **Improvement from local relations.** -/
theorem exists_radius_hasImprovement {G : Type} [Group G]
    (P : SoficGroups.KazhdanPair.{0, 0} G) (S : Finset G) (hone : (1 : G) ∈ S)
    (hcover : P.generators ⊆ S) (hsymm : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g)
    (hwS : ∀ s : ↥S, w (s : G) = [s])
    (h α : ℝ) (hh : 0 < h) (hα : 0 < α) :
    ∃ r : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
      (ρ : ↥S → Equiv.Perm V) (B : Finset V) (t : ℕ),
      ρ ⟨1, hone⟩ = 1 →
      (∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
        (bdry ρ A : ℝ)) →
      LocalRel ρ B r →
      (5 * (4 + h * (216 / ((S.card : ℝ) *
        (1 - SoficGroups.KunThomInvariantOrthogonal.kazhdanMarkovContractionFactor P S) ^ 2) +
          1 / (S.card : ℝ))) * (t : ℝ) ≤ h * (Fintype.card V : ℝ)) →
      0 < t →
      α ≤ h * (t : ℝ) / (2 * (h + 8 * (S.card : ℝ)) * (Fintype.card V : ℝ)) →
      2 * (S.card : ℝ) * (B.card : ℝ) ≤ (t : ℝ) →
      SoficGroups.HasAlmostCentralizerImprovement ρ t := by
  obtain ⟨r, hr⟩ :=
    SoficGroups.KunUniformCompletedRootRadiusImprovement.exists_uniform_radius_hasAlmostCentralizerImprovement
      P S hone hcover hsymm w h α hh hα
  refine ⟨r, ?_⟩
  intro V _ _ _ ρ B t hρone hexp hloc hrange htpos hα' hB
  refine hr V ρ (fun g ↦ evalWord ρ (w g)) t B (fun g ↦ rfl) ?_ ?_ hexp hrange ?_
  · -- φ 1 = 1
    have h1 : w (1 : G) = [⟨1, hone⟩] := hwS ⟨1, hone⟩
    change evalWord ρ (w 1) = 1
    rw [h1, evalWord_cons, evalWord_nil, mul_one, hρone]
  · -- φ s = ρ s
    intro i
    change evalWord ρ (w (i : G)) = ρ i
    rw [hwS i, evalWord_cons, evalWord_nil, mul_one]
  · right
    refine ⟨by exact_mod_cast htpos, hα', hB, ?_⟩
    intro a g hlen x hx
    change evalWord ρ (w (a * g)) x = (evalWord ρ (w a) * evalWord ρ (w g)) x
    rw [← evalWord_append]
    apply hloc.rel _ _ (by omega) (by rw [List.length_append]; omega) _ x hx
    rw [wordValue_append, hw, hw, hw]

end HNS
