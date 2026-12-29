module

public import B0182.Range.DegreeOne
public import B0182.Correspondence.Inverse
public import B0182.Range.Criteria

@[expose] public section

namespace B0182

open MeasureTheory Metric

attribute [local instance] shiftAction measurableConstVAdd_closedBall

theorem strongInverse_of_forall_nat {m k : ℕ} [NeZero m] {ι : Type*} (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (h : ∀ σ : ℕ → ι, Statements.StrongInverse m k fun j => G (σ j)) :
    Statements.StrongInverse m k G := by
  intro η hη ε hε ha
  by_contra hne
  choose σ hσ using fun M => not_forall.1 (not_exists.1 hne M)
  obtain ⟨M, hM⟩ := h σ η hη ε hε ha
  exact hσ M (hM M)

theorem strongInverse_one_of_torsion {m : ℕ} [NeZero m] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hG : ∀ i (g : G i), m • g = 0) :
    Statements.StrongInverse m 1 G := by
  refine strongInverse_of_inverse G hG fun ν hsys herg hpos => ?_
  have := hsys.isProbabilityMeasure
  have := hsys.vaddInvariantMeasure
  let : ∀ n, Fintype (supportedBelow m n) := fun n =>
    @Fintype.ofFinite _ (finite_supportedBelow m n)
  exact exists_isPolynomial_one_of_ghkPow_pos herg (supportedBelow m)
    (fun _ _ h => supportedBelow_mono h) exists_mem_supportedBelow measurable_evalZero
    norm_evalZero_le hpos

theorem strongInverseTorsion_one (m : ℕ) [NeZero m] :
    Statements.StrongInverse m 1 fun G : Statements.TorsionGroup m => G.carrier :=
  strongInverse_of_forall_nat _ fun σ =>
    strongInverse_one_of_torsion (fun j => (σ j).carrier) fun j => (σ j).torsion

theorem strongInverse_primeField_one (p : ℕ) [Fact p.Prime] :
    Statements.StrongInverse p 1 fun n : ℕ => Fin n → ZMod p := by
  refine strongInverse_one_of_torsion _ fun n g => ?_
  funext i
  simp

end B0182
