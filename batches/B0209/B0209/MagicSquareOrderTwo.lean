module

public import B0209.MagicSquareRadius

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare Matrix

theorem magic_radius_two {G : Graph} (hG : IsCloneGraph G squareMultiplicity) :
    petzRenyiRadius 2 G ≤ (80328 - 342 * Real.sqrt 1018) / 289 := by
  obtain ⟨u, hud⟩ : ∃ u, u = Real.sqrt 1018 := ⟨_, rfl⟩
  rw [← hud]
  have hu2 : u ^ 2 = 1018 := by rw [hud]; exact Real.sq_sqrt (by norm_num)
  have hu0 : 0 ≤ u := by rw [hud]; exact Real.sqrt_nonneg _
  have hu31 : 31 < u := by nlinarith
  have hu32 : u < 32 := by nlinarith
  obtain ⟨t, htd⟩ : ∃ t, t = (181 + 4 * u) / 289 := ⟨_, rfl⟩
  have h289 : 289 * t = 181 + 4 * u := by rw [htd]; ring
  have ht1 : 1 < t := by linarith
  have ht2 : t < 15 / 14 := by linarith
  have htpos : 0 < t := by linarith
  have hkey : 289 * t ^ 2 - 362 * t + 57 = 0 := by
    have h1 : 289 * t - 181 - 4 * u = 0 := by linarith
    linear_combination (1 / 289) * (289 * t - 181 + 4 * u) * h1 + (16 / 289) * hu2
  have h31 : 0 < 3 * t + 1 := by linarith
  have h11 : 0 < t + 1 := by linarith
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = 1 - t⁻¹ := ⟨_, rfl⟩
  have htinv : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
  have hδ0 : 0 ≤ δ := by rw [hδd]; linarith
  have hδ1 : δ < 1 := by rw [hδd]; linarith [inv_pos.mpr htpos]
  have e0 : (1 - δ)⁻¹ = t := by rw [hδd, sub_sub_cancel, inv_inv]
  have ht0 : t ≠ 0 := htpos.ne'
  have e1 : (1 - ((1 : ℕ) : ℝ) * δ / 4)⁻¹ = 4 * t / (3 * t + 1) := by
    rw [hδd, inv_eq_iff_eq_inv, inv_div]
    field_simp
    ring
  have e2 : (1 - ((2 : ℕ) : ℝ) * δ / 4)⁻¹ = 2 * t / (t + 1) := by
    rw [hδd, inv_eq_iff_eq_inv, inv_div]
    field_simp
    ring
  have e4 : (1 - ((4 : ℕ) : ℝ) * δ / 4)⁻¹ = t := by
    rw [← e0]
    congr 1
    push_cast
    ring
  have hX : 4 * t / (3 * t + 1) = 44 / 59 + u / 118 := by
    rw [div_eq_iff h31.ne', htd]
    linarith [hu2]
  have hY : 2 * t / (t + 1) = (119 + 2 * u) / 177 := by
    rw [div_eq_iff h11.ne', htd]
    linarith [hu2]
  have hA12 : 236 * (4 * t / (3 * t + 1)) - 177 * (2 * t / (t + 1)) = 57 := by
    rw [hX, hY]
    ring
  have hA4 : 63 ≤ 59 * t + 240 - 236 * (4 * t / (3 * t + 1)) := by
    rw [hX, htd]
    linarith
  have hκ : 59 * (t + 3) + 4 * (60 - 59 * (4 * t / (3 * t + 1))) = (80328 - 342 * u) / 289 := by
    rw [hX, htd]
    ring
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = 4 * (60 - 59 * (4 * t / (3 * t + 1))) := ⟨_, rfl⟩
  have hβp : 0 < β := by
    have : 4 * t / (3 * t + 1) < 60 / 59 := by
      rw [div_lt_iff₀ h31]
      linarith
    rw [hβd]
    linarith
  have hq1 : (0 : ℝ) < 1 := one_pos
  have hW := ((tilted_witness hδ0 hδ1 hq1).smul hq1 (by norm_num : (0 : ℝ) < 59)).add
    (classical_witness hq1 (fun _ : Fin 12 => β / 12) (fun _ => div_pos hβp (by norm_num))
      typeTwoSet typeTwo_compatible)
  have hW' := hW.congr (κ' := (80328 - 342 * u) / 289) (by
      rw [Real.rpow_one, e0, ← hκ, ← hβd]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring)
    (β' := fun s => 59 * (1 - (overlap s : ℝ) * δ / 4)⁻¹ + twoCount (overlap s) * (β / 12))
    (fun s => by
      rw [sum_ite_const, typeTwo_count, Real.rpow_one])
  have hκp : 0 < (80328 - 342 * u) / 289 := by
    exact div_pos (by linarith) (by norm_num)
  have hmem := magic_clone_membership hG hq1 hκp hW' (fun s => by
    rw [multiplicity_eq]
    push_cast
    rcases overlap_cases s with h | h | h | h <;> rw [h]
    · norm_num [twoCount]
    · rw [e1]
      norm_num [twoCount]
      linarith
    · rw [e2]
      norm_num [twoCount]
      linarith
    · rw [e4]
      norm_num [twoCount]
      linarith)
  exact radius_le_of_mem (by norm_num) (by rw [show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num]; exact hmem)

end B0209
