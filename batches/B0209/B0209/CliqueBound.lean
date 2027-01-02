module

public import B0209.Statements.Main
public import B0189.Petz.RadiusLower
public import B0189.Petz.RadiusBasic

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements

theorem edgeless_sInf_lower {a : ℝ} (ha : 1 < a) (k : ℕ) :
    (k : ℝ) ≤ sInf (powerTraceValues (a - 1)⁻¹ (edgeless k).rel) := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
  induction k with
  | zero =>
    rw [Nat.cast_zero]
    exact sInf_powerTraceValues_nonneg _ _
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ sInf (powerTraceValues (a - 1)⁻¹ (edgeless 1).rel) :=
      le_csInf (powerTraceValues_nonempty hq (edgeless 1).refl)
        (fun c hc => one_le_of_mem_powerTraceValues ha (G := edgeless 1) one_pos hc)
    have he : powerTraceValues (a - 1)⁻¹ (edgeless (k + 1)).rel =
        powerTraceValues (a - 1)⁻¹ (sumRel (edgeless k) (edgeless 1)) := by
      apply powerTraceValues_congr finSumFinEquiv
      intro x y
      change finSumFinEquiv x = finSumFinEquiv y ↔ _
      rw [finSumFinEquiv.injective.eq_iff]
      rcases x with x | x <;> rcases y with y | y <;> simp [sumRel, edgeless]
    rw [he, Nat.cast_succ]
    refine le_csInf (by
      rw [← he]
      exact powerTraceValues_nonempty hq (edgeless (k + 1)).refl) fun c hc => ?_
    have h2 := le_of_mem_powerTraceValues_sumRel hq (edgeless k) (edgeless 1) hc
    linarith

theorem cliqueRadiusBound (G : Graph) (k : ℕ) (f : Fin k ↪ Fin G.n)
    (hf : ∀ i j, i ≠ j → ¬ G.rel (f i) (f j)) (a : ℝ) (ha : 1 < a) :
    (k : ℝ) ≤ petzRenyiRadius a G := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
  rw [petzRenyiRadius_eq_sInf_powerTraceValues ha]
  refine le_csInf (powerTraceValues_nonempty hq G.refl) fun c hc => ?_
  refine (edgeless_sInf_lower ha k).trans (csInf_le (powerTraceValues_bddBelow _ _) ?_)
  obtain ⟨hc0, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  exact ⟨hc0, d, T, fun i => B (f i), hd, hT, fun i => hB _,
    fun i j h => hR _ _ (hf i j h), fun i => hcB _⟩

end B0209
