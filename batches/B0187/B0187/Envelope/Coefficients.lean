module

public import B0187.Algebra.Sequence
public import B0187.Envelope.Growth
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

namespace B0187

noncomputable section

open Statements Module Submodule

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

set_option maxHeartbeats 800000 in
theorem exists_coefficients (k : Type*) [Field k] [Algebra k A] (s : ℕ → A) :
    ∃ β : ℕ → A, (∀ j < 2, β j = 0) ∧ (∀ i, ∃ j, β j = s i) ∧
      (HasLocallySubexponentialGrowth k A →
        HasLocallySubexponentialGrowth k (envelopeSubalgebra k β)) := by
  classical
  let P := fun (i : ℕ) (β : ℕ → A) => HasLocallySubexponentialGrowth k A →
    ∃ n : ℕ, 0 < n ∧ (finrank k ↥(span k (columnGenerators β) ^ n) : ℝ) ≤
      Real.exp (1 / (i + 1 : ℝ) * n)
  have hp : ∀ i m (b : ℕ → A), ∃ q ≥ m, (∀ j ≥ m, b j = 0) →
      ∀ a : ℕ → A, (∀ j < q, a j = b j) → P i a := by
    intro i m b
    by_cases h : HasLocallySubexponentialGrowth k A ∧ ∀ j ≥ m, b j = 0
    · obtain ⟨q, hq, n, hn, hl⟩ := exists_growth_cutoff h.1 h.2
        (show 0 < 1 / (i + 1 : ℝ) by positivity)
      refine ⟨q, by omega, fun _ a ha _ => ⟨n, hn, ?_⟩⟩
      have hh := hl (a - b) fun j hj => by rw [Pi.sub_apply, ha j hj, sub_self]
      rwa [add_comm b, sub_add_cancel] at hh
    · exact ⟨m, le_rfl, fun hb _ _ hg => (h ⟨hg, hb⟩).elim⟩
  obtain ⟨β, hβ, hs, h⟩ := exists_sequence_of_prefix s P hp
  refine ⟨β, hβ, hs, fun hg => growth_adjoin_of_pow (fg_span (columnGenerators_finite β))
    (columnGenerators_one_le β) (fun _ hx => subset_span (Set.mem_insert_of_mem _ hx)) ?_⟩
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, hl⟩ := h i hg
  exact ⟨n, hn, hl.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi.le
    (Nat.cast_nonneg _)))⟩

theorem exists_spanning_coefficients (h : HasCountableDimension k A) :
    ∃ β : ℕ → A, (∀ j < 2, β j = 0) ∧ span k (Set.range β) = ⊤ ∧
      (Countable A → Function.Surjective β) ∧
      (HasLocallySubexponentialGrowth k A →
        HasLocallySubexponentialGrowth k (envelopeSubalgebra k β)) := by
  classical
  have he : ∃ s : ℕ → A, span k (Set.range s) = ⊤ ∧ (Countable A → Function.Surjective s) := by
    by_cases hc : Countable A
    · obtain ⟨s, hs⟩ := exists_surjective_nat A
      exact ⟨s, by rw [Set.range_eq_univ.mpr hs, span_univ], fun _ => hs⟩
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, hs, fun h' => (hc h').elim⟩
  obtain ⟨s, hs, hc⟩ := he
  obtain ⟨β, hz, hb, hg⟩ := exists_coefficients k s
  refine ⟨β, hz, top_unique (hs.ge.trans (span_mono ?_)), ?_, hg⟩
  · rintro _ ⟨i, rfl⟩
    exact hb i
  · intro h' a
    obtain ⟨i, rfl⟩ := hc h' a
    exact hb i

end

end B0187
