module

public import B0178.Configuration.PrismVariation

@[expose] public section

namespace B0178

variable {N : ℕ} {i j : Fin (prismSize N)}

theorem prismPosition_parity (i : Fin (prismSize N)) : prismPosition i % 2 = i.val % 2 := by
  unfold prismPosition prismSize
  split <;> omega

theorem prismPosition_next (h : prismPosition j = prismPosition i + 1) : j = prismNext i := by
  apply Fin.ext
  rw [prismNext_val]
  unfold prismPosition at h
  have := i.isLt
  have := j.isLt
  split_ifs at * <;> omega

theorem exists_rungParam_of_not_dvd {r : ℕ}
    (hr : 2 ≤ r) (hr' : r ≤ prismSize N) (hm : ¬ 4 ∣ r) :
    ∃ k : RungParam N, prismPosition k.val = r := by
  unfold prismSize at hr'
  have hlt : r < prismSize N := by unfold prismSize; omega
  refine ⟨⟨⟨r, hlt⟩, ?_, by simp; omega⟩, ?_⟩
  · simp [IsMissing]
    omega
  · simp [prismPosition, show r ≠ 0 by omega]

theorem exists_rungParam_between (h : prismPosition i + 2 ≤ prismPosition j) :
    ∃ k : RungParam N,
      prismPosition i < prismPosition k.val ∧ prismPosition k.val ≤ prismPosition j := by
  have hi := prismPosition_pos i
  have hj := prismPosition_le j
  by_cases hm : 4 ∣ prismPosition j
  · obtain ⟨k, hk⟩ := exists_rungParam_of_not_dvd (N := N) (r := prismPosition j - 1)
      (by omega) (by omega) (by omega)
    exact ⟨k, by omega, by omega⟩
  · obtain ⟨k, hk⟩ := exists_rungParam_of_not_dvd (by omega) hj hm
    exact ⟨k, by omega, by omega⟩

theorem exists_rungParam_between_ne (h : prismPosition i + 3 ≤ prismPosition j) (r : ℕ) :
    ∃ k : RungParam N, prismPosition i < prismPosition k.val ∧
      prismPosition k.val ≤ prismPosition j ∧ prismPosition k.val ≠ r := by
  have hi := prismPosition_pos i
  have hj := prismPosition_le j
  have hex : ∃ t : ℕ, prismPosition i < t ∧ t ≤ prismPosition j ∧ t ≠ r ∧ ¬ 4 ∣ t := by
    by_cases h₁ : prismPosition j ≠ r ∧ ¬ 4 ∣ prismPosition j
    · exact ⟨prismPosition j, by omega, le_rfl, h₁⟩
    by_cases h₂ : prismPosition j - 1 ≠ r ∧ ¬ 4 ∣ prismPosition j - 1
    · exact ⟨prismPosition j - 1, by omega, by omega, h₂⟩
    exact ⟨prismPosition j - 2, by omega, by omega, by omega, by omega⟩
  obtain ⟨t, ht, ht', hne, hm⟩ := hex
  obtain ⟨k, hk⟩ := exists_rungParam_of_not_dvd (by omega) (ht'.trans hj) hm
  exact ⟨k, by omega, by omega, by omega⟩

theorem exists_rungParam_outside (h : j ≠ prismPrev i) :
    ∃ k : RungParam N, prismPosition k.val ≤ prismPosition i ∨
      prismPosition j < prismPosition k.val := by
  by_cases hj : j.val = 0
  · have hi : i.val ≠ 1 := by
      intro hi
      apply h
      apply Fin.ext
      simp [prismPrev_val, hj, hi]
    have hsize : 2 ≤ prismSize N := by unfold prismSize; omega
    obtain ⟨k, hk⟩ := exists_rungParam_of_not_dvd le_rfl hsize (by decide)
    refine ⟨k, Or.inl ?_⟩
    rw [hk]
    unfold prismPosition
    split <;> omega
  · let k : RungParam N := ⟨prismZero N, not_isMissing_prismZero N, by simp [prismZero]⟩
    exact ⟨k, Or.inr (by simp [k, prismPosition, hj, prismZero])⟩

end B0178
