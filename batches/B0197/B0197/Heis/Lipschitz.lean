module

public import B0197.Heis.Metric
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem heisDist_mul_horiz_le (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    heisDist g (g * horiz p) ≤ horizNorm p := by
  have h := heisDist_le_pathLength (g := g) [p] (by rw [pathProd_cons, pathProd_nil, mul_one])
  simpa [pathLength_cons, pathLength_nil] using h

theorem norm_sub_le_pathLength {E : Type*} [SeminormedAddCommGroup E] (f : Heis k → E) {M : ℝ}
    (h : ∀ g p, ‖f (g * horiz p) - f g‖ ≤ M * horizNorm p)
    (l : List ((Fin k → ℝ) × (Fin k → ℝ))) (g : Heis k) :
    ‖f (g * pathProd l) - f g‖ ≤ M * pathLength l := by
  induction l generalizing g with
  | nil => simp [pathProd_nil, pathLength_nil]
  | cons p l ih =>
    rw [pathProd_cons, pathLength_cons, ← mul_assoc]
    have h1 := ih (g * horiz p)
    have h2 := h g p
    have h3 := norm_sub_le_norm_sub_add_norm_sub (f (g * horiz p * pathProd l)) (f (g * horiz p))
      (f g)
    linarith

theorem norm_sub_le_heisDist {E : Type*} [SeminormedAddCommGroup E] (hk : 0 < k)
    (f : Heis k → E) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ g p, ‖f (g * horiz p) - f g‖ ≤ M * horizNorm p) (g g' : Heis k) :
    ‖f g' - f g‖ ≤ M * heisDist g g' := by
  have key : ∀ l : List ((Fin k → ℝ) × (Fin k → ℝ)), g * pathProd l = g' →
      ‖f g' - f g‖ ≤ M * pathLength l := fun l hl => by
    rw [← hl]
    exact norm_sub_le_pathLength f h l g
  rcases hM.lt_or_eq with hM' | hM'
  · have : ‖f g' - f g‖ / M ≤ heisDist g g' :=
      le_heisDist (pathLengths_nonempty hk g g') fun l hl => by
        rw [div_le_iff₀ hM', mul_comm]
        exact key l hl
    rwa [div_le_iff₀ hM', mul_comm] at this
  · subst hM'
    obtain ⟨s, hs⟩ := pathLengths_nonempty hk g g'
    obtain ⟨l, hl, -⟩ := mem_pathLengths.1 hs
    have := key l hl
    rw [zero_mul] at this ⊢
    exact this

theorem heisDist_mul_central (g h : Heis k) (c : ℝ) :
    heisDist (g * ⟨0, 0, c⟩) (h * ⟨0, 0, c⟩) = heisDist g h := by
  have hz : ∀ u : Heis k, u * ⟨0, 0, c⟩ = ⟨0, 0, c⟩ * u := fun u => by
    ext i
    · simp [Heis.mul_x]
    · simp [Heis.mul_y]
    · simp only [Heis.mul_t, symp, Pi.zero_apply, mul_zero, zero_mul, sub_zero,
        Finset.sum_const_zero, zero_div, add_zero]
      ring
  rw [hz g, hz h, heisDist_mul_left]

end

end B0197
