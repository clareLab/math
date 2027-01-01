module

public import B0206.Defs.Targets

@[expose] public section

namespace B0206.Optimal

open B0206.Base B0206.Statements

theorem wordDistR_nonneg (g h : DiscreteHeisenberg) : 0 ≤ wordDistR g h :=
  Nat.cast_nonneg _

theorem heisenbergBallsUniform_of_equiv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) {C : ℝ}
    (h : HeisenbergBallsUniform X C) :
    HeisenbergBallsUniform Y
      (‖(e : X →L[ℝ] Y)‖ * C * (‖(e.symm : Y →L[ℝ] X)‖ + 1)) := by
  intro N
  obtain ⟨f, c, hc, hf⟩ := h N
  set s := ‖(e.symm : Y →L[ℝ] X)‖ with hsdef
  have hs : 0 ≤ s := norm_nonneg _
  refine ⟨fun g => e (f g), c / (s + 1), div_pos hc (by linarith), fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hf x hx y hy
  have hd := wordDistR_nonneg x y
  have hsub : e (f x) - e (f y) = e (f x - f y) := (map_sub e _ _).symm
  have hinv : ‖f x - f y‖ ≤ (s + 1) * ‖e (f x) - e (f y)‖ := by
    rw [hsub]
    calc ‖f x - f y‖ = ‖(e.symm : Y →L[ℝ] X) (e (f x - f y))‖ := by simp
      _ ≤ s * ‖e (f x - f y)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (s + 1) * ‖e (f x - f y)‖ := by nlinarith [norm_nonneg (e (f x - f y))]
  have hfwd : ‖e (f x) - e (f y)‖ ≤ ‖(e : X →L[ℝ] Y)‖ * ‖f x - f y‖ := by
    rw [hsub]
    exact ContinuousLinearMap.le_opNorm (e : X →L[ℝ] Y) _
  constructor
  · dsimp only
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  · dsimp only
    have he := norm_nonneg (e : X →L[ℝ] Y)
    calc ‖e (f x) - e (f y)‖ ≤ ‖(e : X →L[ℝ] Y)‖ * ‖f x - f y‖ := hfwd
      _ ≤ ‖(e : X →L[ℝ] Y)‖ * (C * c * wordDistR x y) := mul_le_mul_of_nonneg_left h2 he
      _ = ‖(e : X →L[ℝ] Y)‖ * C * (s + 1) * (c / (s + 1)) * wordDistR x y := by
          field_simp

theorem heisenbergBallsNotSuperReflexive : Statements.HeisenbergBallsNotSuperReflexive := by
  intro hI X _ _ _ C hC hSR
  obtain ⟨Y, _, _, _, _, ⟨e₁⟩⟩ := hI.uniformConvexity X hSR
  obtain ⟨W, _, _, _, p, K, hp, hK, hW, ⟨e₂⟩⟩ := hI.powerType Y
  exact hI.ballDistortion W p K hp hK hW _ (heisenbergBallsUniform_of_equiv (e₁.trans e₂) hC)

end B0206.Optimal
