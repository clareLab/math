module

public import B0194.Lattice.SupermodularMaximizer

@[expose] public noncomputable section

namespace B0194.IsSelectionProblem

open Filter Topology

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]
  {μ φ : L → ℝ} {ν ψ : M → ℝ} (h : IsSelectionProblem μ φ)
include h

theorem greatestMaximizer_antitone : Antitone h.greatestMaximizer := by
  intro s t hst
  let X := h.greatestMaximizer s
  let Y := h.greatestMaximizer t
  apply h.le_greatestMaximizer_of_le
  have ha := h.objective_add_le s X Y
  have hb : objective μ φ t (X ⊓ Y) ≤ objective μ φ t Y :=
    h.objective_le_greatestMaximizer t _
  have hc := mul_le_mul_of_nonneg_left (h.dimension.mono (inf_le_right : X ⊓ Y ≤ Y))
    (sub_nonneg.mpr hst)
  change objective μ φ s X ≤ objective μ φ s (X ⊔ Y)
  unfold objective at *
  linarith

theorem tendsto_dim_greatestMaximizer (t : ℝ) :
    Tendsto (fun n : ℕ => μ (h.greatestMaximizer (t - 1 / (n + 1 : ℝ))))
      atTop (𝓝 (μ (h.greatestMaximizer t))) := by
  let s := fun n : ℕ => t - 1 / (n + 1 : ℝ)
  let X := fun n => h.greatestMaximizer (s n)
  have ha : Antitone X := by
    intro m n hmn
    apply h.greatestMaximizer_antitone
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hmn) 1)) _
  have hs : Tendsto s atTop (𝓝 t) := by
    simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t
  have hd := h.dimension.tendsto_iInf X ha
  have he : (⨅ n, X n) = h.greatestMaximizer t := by
    refine le_antisymm (h.le_greatestMaximizer _ _ fun Z => ?_) (le_iInf fun n => ?_)
    · exact le_of_tendsto_of_tendsto'
        (tendsto_const_nhds.sub (hs.mul (tendsto_const_nhds (x := μ Z))))
        ((h.tendsto_iInf X ha).sub (hs.mul hd))
        (fun n => h.objective_le_greatestMaximizer (s n) Z)
    · exact h.greatestMaximizer_antitone (sub_le_self _ (by positivity))
  rwa [he] at hd

theorem dim_greatestMaximizer_le (k : IsSelectionProblem ν ψ) (t : ℝ)
    (he : ∀ s, objective μ φ s (h.greatestMaximizer s) =
      objective ν ψ s (k.greatestMaximizer s)) :
    μ (h.greatestMaximizer t) ≤ ν (k.greatestMaximizer t) := by
  refine ge_of_tendsto' (k.tendsto_dim_greatestMaximizer t) fun n => ?_
  let s := t - 1 / (n + 1 : ℝ)
  have hp : 0 < t - s := sub_pos.mpr (sub_lt_self _ (by positivity))
  have hl := (h.bracket (t := t) (s := s)).1
  rw [he, he] at hl
  exact le_of_mul_le_mul_left (hl.trans (k.bracket (t := t) (s := s)).2) hp

end B0194.IsSelectionProblem
