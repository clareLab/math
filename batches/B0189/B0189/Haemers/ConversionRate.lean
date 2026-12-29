module

public import B0189.Haemers.RateLimit

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Filter Topology

def conversionValues (G : Graph) (E : Set ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ n m h : ℕ, 0 < n ∧ 0 < m ∧ h ∈ E ∧
    IsFittingPencilDegeneration G n m h ∧ x = (m : ℝ) / n}

def conversionRate (E : Set ℕ) (G : Graph) : ℝ := sSup (conversionValues G E)

theorem conversionValues_bdd (G : Graph) (E : Set ℕ) :
    relativeCapacity ClassicalCohomomorphism haemersBound G ∈
      upperBounds (conversionValues G E) := by
  rintro _ (rfl | ⟨n, m, h, hn, hm, _, hd, rfl⟩)
  · exact relativeCapacity_nonneg le_rfl (classical_le_quantum.trans quantum_le_idempotent)
      fractionalHaemersBound_le_haemersBound G
  · exact (auxiliaryGraphs G n m h hn hm hd).1

theorem conversionRate_le (E : Set ℕ) :
    conversionRate E ≤ relativeCapacity ClassicalCohomomorphism haemersBound :=
  fun G => csSup_le (show (conversionValues G E).Nonempty from ⟨0, Or.inl rfl⟩)
    (fun _ hx => conversionValues_bdd G E hx)

open Polynomial in
theorem shift_degeneration {G : Graph} {n m : ℕ}
    (hd : IsFittingPencilDegeneration G n m 0) (a : ℕ) :
    IsFittingPencilDegeneration G n m a := by
  obtain ⟨U, V, W, hw, hs, ho⟩ := hd
  refine ⟨fun v i t => X ^ a * U v i t, V, W, hw, ?_, ?_⟩
  · intro i j
    have h := hs i j
    rw [pow_zero, one_mul] at h
    rw [← h]
    simp only [dotProduct, mul_assoc, ← Finset.mul_sum]
  · intro v w hne hr i j
    rw [pow_succ]
    have h := ho v w hne hr i j
    rw [Nat.zero_add, pow_one] at h
    simpa only [dotProduct, mul_assoc, ← Finset.mul_sum] using
      mul_dvd_mul_left (X ^ a) h

theorem code_le_conversionRate {G H : Graph} {m : ℕ} {E : Set ℕ} (hE : E.Nonempty)
    (hc : 0 < H.n) (hm : IdempotentCohomomorphism (edgeless m) (strongProduct G H)) :
    (m : ℝ) ≤ conversionRate E G * fractionalHaemersBound ℂ H := by
  have hb : BddAbove (conversionValues G E) := ⟨_, conversionValues_bdd G E⟩
  have hp : 0 ≤ conversionRate E G := le_csSup hb (Or.inl rfl)
  refine le_mul_csInf (fractionalHaemersValues_nonempty ℂ H) hp ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  by_cases hz : m = 0
  · subst m
    rw [Nat.cast_zero]
    positivity
  obtain ⟨d, hd, he⟩ := fittingPencilDegeneration_of_code hm hM
  have hr := rank_pos_of_fit hc ht hM
  obtain ⟨a, ha⟩ := hE
  have hs : (↑(m * (t * d) : ℕ) : ℝ) / ↑(M.rank * d : ℕ) ≤ conversionRate E G :=
    le_csSup hb (Or.inr ⟨_, _, _, by positivity, by positivity, ha, shift_degeneration he a, rfl⟩)
  rw [div_le_iff₀ (by positivity)] at hs
  simp only [Nat.cast_mul] at hs
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (t : ℝ))]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by positivity)
  simpa only [mul_assoc] using hs

theorem conversionRate_limit (G : Graph) (hg : 0 < G.n) {E : Set ℕ} (hE : E.Nonempty) :
    Tendsto (fun k : ℕ => conversionRate E (strongPower G k) ^ (k : ℝ)⁻¹) atTop
      (𝓝 (relativeCapacity ClassicalCohomomorphism haemersBound G)) := by
  refine rate_limit hg ?_ (conversionRate_le E)
  intro D H hc m hm
  have he := code_le_conversionRate hE hc
    ((classical_le_quantum.trans quantum_le_idempotent) _ _ hm)
  have hp : 0 ≤ conversionRate E D :=
    le_csSup (show BddAbove (conversionValues D E) from ⟨_, conversionValues_bdd D E⟩) (Or.inl rfl)
  exact (div_le_iff₀ (one_pos.trans_le (one_le_haemersBound hc))).mpr
    (he.trans (mul_le_mul_of_nonneg_left (fractionalHaemersBound_le_haemersBound H) hp))

end B0189

end
