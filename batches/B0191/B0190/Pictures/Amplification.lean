module

public import B0190.Pictures.Simultaneous

@[expose] public section

namespace B0190

open B0187

noncomputable section

open Matrix

variable {H k : Type*} [Group H] [Field k] {m : ℕ}

theorem tensorPowerHom_upper (l : ℕ) (φ : H →* GL (Fin m) k) (hm : 0 < m)
    (x : H) (ε : ℝ) (hε : 0 < ε) (hx : matrixLength (φ x) ≤ ε / (l + 1) * m) :
    matrixLength (tensorPowerHom l φ x) ≤ ε * ((m : ℝ) * 3) ^ l := by
  have h := rank_tensorPower_sub_le (padding (φ x).val) 1 l
  rw [tensorPower_one, rank_padding_sub_one, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  push_cast at h
  rw [tensorPowerHom_length]
  refine h.trans ?_
  have h₁ : matrixLength (φ x) / (m * 3) ≤ ε / (l + 1) := by
    rw [div_le_iff₀ (by positivity)]
    exact hx.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h₂ : (l : ℝ) * (ε / (l + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ l * ((m : ℝ) * 3) ^ l * (ε / (l + 1)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = l * (ε / (l + 1)) * ((m : ℝ) * 3) ^ l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem tensorPowerHom_lower (l : ℕ) (φ : H →* GL (Fin m) k) (hm : 0 < m)
    (x : H) (c : ℝ) (hx : c * m ≤ matrixLength (φ x)) (hl : (1 - c) ^ l ≤ 1 / 4) :
    1 / 4 * ((m : ℝ) * 3) ^ l ≤ matrixLength (tensorPowerHom l φ x) := by
  have hρ : (((φ x).val - 1).rank : ℝ) ≤ m := by
    exact_mod_cast (rank_le_card_height ((φ x).val - 1)).trans_eq (Fintype.card_fin m)
  have he : 3 * ((padding (φ x).val - 1).rank : ℝ) ≤ Fintype.card (Fin m × Fin 3) := by
    rw [rank_padding_sub_one]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have h := rank_tensorPower_sub_one_ge (padding (φ x).val) (by simp [hm]) he l
  rw [rank_padding_sub_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  push_cast at h
  rw [tensorPowerHom_length]
  refine le_trans ?_ h
  let r := matrixLength (φ x)
  have h₀ : 0 ≤ 1 - 3 * r / (m * 3) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    unfold r matrixLength
    linarith
  have h₁ : 1 - 3 * r / (m * 3) ≤ 1 - c := by
    apply sub_le_sub_left
    rw [le_div_iff₀ (by positivity)]
    unfold r
    linarith
  have h₂ := (pow_le_pow_left₀ h₀ h₁ l).trans hl
  have h₃ : (1 : ℝ) / 4 ≤ (1 - (1 - 3 * r / (m * 3)) ^ l) / 3 := by linarith
  exact mul_le_mul_of_nonneg_right h₃ (by positivity)

theorem Separates.uniform {E F : Finset H} (h : Separates k E F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (φ : H →* GL (Fin m) k), 0 < m ∧
      (∀ r ∈ E, matrixLength (φ r) ≤ ε * m) ∧ ∀ x ∈ F, 1 / 4 * m ≤ matrixLength (φ x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith : 1 - c < 1)
  obtain ⟨m, φ, hm, he, hf⟩ := h (ε / (l + 1)) (by positivity)
  have hcard : (Fintype.card (Fin l → Fin m × Fin 3) : ℝ) = ((m : ℝ) * 3) ^ l := by simp
  refine ⟨_, tensorPowerHom l φ, by simp [hm], ?_, ?_⟩
  · intro r hr
    rw [hcard]
    exact tensorPowerHom_upper l φ hm r ε hε (he _ hr)
  · intro x hx
    rw [hcard]
    exact tensorPowerHom_lower l φ hm x c (hf _ hx) hl.le

end

end B0190
