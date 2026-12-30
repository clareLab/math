module

public import B0191.Hyperlinear.SeparatedModels
public import B0191.Statements.Estimates

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {G : Type} [Group G]

omit [Group G] in
theorem HasScalarGap.sum_bound {d : ℕ} {S : Finset G} {v : G → Bool → UnitaryMatrix d}
    {k : ℝ} (h : HasScalarGap S v k) (X : ComplexMatrix d) :
    k * hilbertSchmidtSq (X - (X.trace / d) • (1 : ComplexMatrix d)) / d ≤
      (∑ j : S × Bool, hilbertSchmidtSq
        ((v j.1 j.2).val * X - X * (v j.1 j.2).val)) / d := by
  have hh := h X
  rw [matrixVector_norm_sq, ← mul_div_assoc, Spectral.commutatorEnergy,
    Fintype.card_fin] at hh
  refine hh.trans ?_
  have he (A : ComplexMatrix d) : Spectral.hilbertSchmidtSq A = hilbertSchmidtSq A := by
    simp only [Spectral.hilbertSchmidtSq, hilbertSchmidtSq, Complex.sq_norm]
  simp only [he]
  rcases Nat.eq_zero_or_pos (Fintype.card (S × Bool)) with hm | hm
  · rw [hm, Nat.cast_zero, mul_zero, zero_mul, div_zero]
    unfold hilbertSchmidtSq
    positivity
  have hc : (1 : ℝ) ≤ Fintype.card (S × Bool) := by exact_mod_cast hm
  by_cases hd : d = 0
  · simp [hd]
  apply div_le_div_of_nonneg_left
  · unfold hilbertSchmidtSq
    positivity
  · positivity
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)

theorem CornerLift.finite_tests {a : G} {M : CornerModel G a} (L : CornerLift M)
    (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, (∀ b, ∀ g ∈ F, ∀ h ∈ F,
        ‖matrixVector (matrixDefect (fun x => L.unitary i x b) g h)‖ ^ 2 ≤ ε) ∧
      (∀ b, 1 / 21 ≤ ‖matrixVector ((L.unitary i a b).val - 1)‖ ^ 2) ∧
      ∀ g, g ∈ F ∨ g ∈ M.generators →
        ‖matrixVector ((L.unitary i g true).val - (L.unitary i g false).val)‖ ^ 2 ≤ ε := by
  classical
  have hf (b : Bool) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ F, ∀ h ∈ F,
      ‖matrixVector (matrixDefect (fun x => L.unitary i x b) g h)‖ ^ 2 ≤ ε := by
    refine (eventually_all_finset F).mpr fun g _ => (eventually_all_finset F).mpr fun h _ => ?_
    have ht := (L.multiplicative g h b).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    exact (ht.eventually (gt_mem_nhds hε)).mono fun _ h => le_of_lt h
  have hs : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ F ∪ M.generators,
      ‖matrixVector ((L.unitary i g true).val - (L.unitary i g false).val)‖ ^ 2 ≤ ε :=
    (eventually_all_finset _).mpr fun g _ =>
      ((L.signs g).eventually (gt_mem_nhds hε)).mono fun _ h => le_of_lt h
  obtain ⟨i, ht, hf', hu, hv, hw⟩ := ((hf true).and ((hf false).and
    ((L.separation true).and ((L.separation false).and hs)))).exists
  refine ⟨i, ?_, ?_, fun g hg => hw g (Finset.mem_union.mpr hg)⟩
  · rintro (_ | _)
    · exact hf'
    · exact ht
  · rintro (_ | _)
    · exact hv
    · exact hu

theorem unitaryApproximationGap : UnitaryApproximationGap := by
  intro G _ _ hT hH
  obtain ⟨S, k, hs, hk, h⟩ := exists_cornerModel hT hH
  refine ⟨S, k ^ 2, hs, sq_pos_of_pos hk, ?_⟩
  intro a ha F ε hε
  obtain ⟨M, hm, hm'⟩ := h a ha
  obtain ⟨L⟩ := exists_cornerLift M
  obtain ⟨i, ht, hu, hv⟩ := L.finite_tests F hε
  rw [← hm, ← hm']
  refine ⟨L.size i, L.unitary i, L.positive i, L.identity i, ?_, ?_, ?_,
    (L.scalar_gap i).sum_bound⟩
  · simpa only [matrixVector_norm_sq, matrixDefect, hilbertSchmidtSq] using ht
  · simpa only [matrixVector_norm_sq, hilbertSchmidtSq] using hu
  · simpa only [matrixVector_norm_sq, hilbertSchmidtSq] using hv

end

end B0191
