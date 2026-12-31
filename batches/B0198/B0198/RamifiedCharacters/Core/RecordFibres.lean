module

public import B0198.RamifiedCharacters.Core.PairRectangle

@[expose] public section

noncomputable section

namespace B0198.Moment

theorem norm_sum_fibre_le {ι κ : Type} (R : Finset ι) (Q : Finset κ) (J F : ι → κ → ℂ)
    (hJ : ∀ p ∈ R, ∀ p' ∈ R, ∀ q ∈ Q, ∀ q' ∈ Q, J p q = J p' q')
    (hJ1 : ∀ p ∈ R, ∀ q ∈ Q, ‖J p q‖ ≤ 1) (B₀ : ℝ) (hB : ‖∑ p ∈ R, ∑ q ∈ Q, F p q‖ ≤ B₀) :
    ‖∑ p ∈ R, ∑ q ∈ Q, J p q * F p q‖ ≤ B₀ := by
  have h0 : 0 ≤ B₀ := (norm_nonneg _).trans hB
  rcases R.eq_empty_or_nonempty with hR | ⟨p₀, hp₀⟩
  · rw [hR, Finset.sum_empty, norm_zero]
    exact h0
  rcases Q.eq_empty_or_nonempty with hQ | ⟨q₀, hq₀⟩
  · simp only [hQ, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    exact h0
  have e : ∑ p ∈ R, ∑ q ∈ Q, J p q * F p q = J p₀ q₀ * ∑ p ∈ R, ∑ q ∈ Q, F p q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq => by rw [hJ p hp p₀ hp₀ q hq q₀ hq₀]
  rw [e, norm_mul]
  calc ‖J p₀ q₀‖ * ‖∑ p ∈ R, ∑ q ∈ Q, F p q‖ ≤ 1 * B₀ :=
        mul_le_mul (hJ1 p₀ hp₀ q₀ hq₀) hB (norm_nonneg _) zero_le_one
    _ = B₀ := one_mul B₀

theorem norm_sum_le_of_records {ι κ ρ σ : Type} [DecidableEq ρ] [DecidableEq σ] (R : Finset ι)
    (Q : Finset κ) (s : Finset ρ) (t : Finset σ) (f : ι → ρ) (g : κ → σ)
    (hf : ∀ p ∈ R, f p ∈ s) (hg : ∀ q ∈ Q, g q ∈ t) (J F : ι → κ → ℂ)
    (hJ : ∀ p ∈ R, ∀ p' ∈ R, ∀ q ∈ Q, ∀ q' ∈ Q, f p = f p' → g q = g q' → J p q = J p' q')
    (hJ1 : ∀ p ∈ R, ∀ q ∈ Q, ‖J p q‖ ≤ 1) (B₀ : ℝ)
    (hB : ∀ r r', ‖∑ p ∈ R with f p = r, ∑ q ∈ Q with g q = r', F p q‖ ≤ B₀) :
    ‖∑ p ∈ R, ∑ q ∈ Q, J p q * F p q‖ ≤ s.card * t.card * B₀ := by
  refine (norm_sum_le_sum_fibres R Q s t f g hf hg _).trans ?_
  calc ∑ r ∈ s, ∑ r' ∈ t,
        ‖∑ p ∈ R with f p = r, ∑ q ∈ Q with g q = r', J p q * F p q‖
      ≤ ∑ r ∈ s, ∑ r' ∈ t, B₀ := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_
        refine norm_sum_fibre_le _ _ J F (fun p hp p' hp' q hq q' hq' => ?_)
          (fun p hp q hq => hJ1 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1)
          B₀ (hB r r')
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hp1', hp2'⟩ := Finset.mem_filter.1 hp'
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
        obtain ⟨hq1', hq2'⟩ := Finset.mem_filter.1 hq'
        exact hJ p hp1 p' hp1' q hq1 q' hq1' (hp2.trans hp2'.symm) (hq2.trans hq2'.symm)
    _ = s.card * t.card * B₀ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring

end B0198.Moment
