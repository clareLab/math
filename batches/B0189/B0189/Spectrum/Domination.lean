module

public import B0189.Spectrum.FiniteCover

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {φ : Graph → ℝ} {K : Set (Graph → ℝ)}

theorem exists_graph_of_finset (hp : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (s : Finset Graph) (T : ℝ) (ht : 0 ≤ T) :
    ∃ (C : Graph) (n : ℕ), 0 < n ∧ φ C ≤ s.card * (n : ℝ) ∧
      ∀ ψ ∈ asymptoticSpectrum ClassicalCohomomorphism,
        (∃ D ∈ s, 4 * φ D < ψ D) → T * n < ψ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨edgeless 0, 1, one_pos, ?_, ?_⟩
    · simp [spectralPoint_edgeless hp]
    · simp
  | @insert D s hd ih =>
    obtain ⟨A, a, ha, hA, hu⟩ := exists_scale hp D T ht
    obtain ⟨B, b, hb, hB, hv⟩ := ih
    let C := disjointUnion (strongProduct (edgeless b) A) (strongProduct (edgeless a) B)
    have he (ψ) (hψ : ψ ∈ asymptoticSpectrum ClassicalCohomomorphism) :
        ψ C = b * ψ A + a * ψ B := by
      unfold C
      rw [hψ.2.1, hψ.2.2.1, hψ.2.2.1, spectralPoint_edgeless hψ,
        spectralPoint_edgeless hψ]
    refine ⟨C, a * b, Nat.mul_pos ha hb, ?_, ?_⟩
    · rw [he φ hp, Finset.card_insert_of_notMem hd, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg b))
        (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg a))).trans_eq (by ring)
    · intro ψ hψ h
      rw [he ψ hψ, Nat.cast_mul]
      obtain ⟨E, hE, hlt⟩ := h
      rcases Finset.mem_insert.mp hE with rfl | hm
      · have hx := mul_lt_mul_of_pos_left (hu ψ hψ hlt) (by positivity : 0 < (b : ℝ))
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (spectralPoint_nonneg hψ B)]
      · have hx := mul_lt_mul_of_pos_left (hv ψ hψ ⟨E, hm, hlt⟩)
          (by positivity : 0 < (a : ℝ))
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (spectralPoint_nonneg hψ A)]

theorem exists_graph_of_compact (hp : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (hc : IsCompact K) (hs : K ⊆ asymptoticSpectrum ClassicalCohomomorphism)
    (hn : ∀ ψ ∈ K, ¬ ψ ≤ φ) (T : ℝ) (ht : 0 ≤ T) :
    ∃ (C : Graph) (n : ℕ), 0 < n ∧ φ C ≤ n ∧ ∀ ψ ∈ K, T * n < ψ C := by
  obtain ⟨s, hu⟩ := exists_finite_cover hp hc hs hn
  obtain ⟨C, n, hp', hv, hw⟩ := exists_graph_of_finset hp s (T * (s.card + 1)) (by positivity)
  refine ⟨C, (s.card + 1) * n, by positivity, ?_, fun ψ hψ => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact hw ψ (hs hψ) (hu ψ hψ)

theorem exists_dominated_of_compact (hp : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (hc : IsCompact K) (hs : K ⊆ asymptoticSpectrum ClassicalCohomomorphism)
    (h : ∀ G, ∃ ψ ∈ K, ψ G ≤ φ G) : ∃ ψ ∈ K, ψ ≤ φ := by
  by_contra hn
  have he : ∀ ψ ∈ K, ¬ ψ ≤ φ := fun ψ hψ hle => hn ⟨ψ, hψ, hle⟩
  obtain ⟨C, n, _, hu, hw⟩ := exists_graph_of_compact hp hc hs he 1 zero_le_one
  obtain ⟨ψ, hψ, hle⟩ := h C
  have hh := hw ψ hψ
  rw [one_mul] at hh
  exact hh.not_ge (hle.trans hu)

end B0189

end
