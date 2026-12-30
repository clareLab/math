module

public import B0193.Arithmetic.ClassTraceComparison
public import B0193.Arithmetic.AdjacentTraceCriterion
public import B0193.Arithmetic.LatticeInertia

public section

open scoped MvPowerSeries.WithPiTopology Pointwise

namespace B0193

theorem integral_criterion : Statements.IntegralCriterion := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G V X j R T W U
  have hw := lattice_inertia p (d + 2) K Ω π cπ sπ (by omega)
  obtain ⟨ν, μ, cν, cμ, ha, hi, fg, hw', hu'⟩ :=
    adjacent_trace_criterion p d K Ω π cπ sπ hw
  let T' := fun (m : ℕ) (q : G →* Multiplicative (PadicInt p) ×
      Multiplicative (ZMod (p ^ (m + 1)))) (n : ℕ) =>
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    letI : TopologicalSpace D := ⊥
    Continuous q ∧ Function.Surjective q ∧ π.ker ≤ q.ker ∧
      (∃ w ∈ finiteInertia K Ω, q w ≠ 1) ∧
      (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
        (axisHom p D n).range ≤ (P.inertia G).map q) ∧
      ∃ τ : G, q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) ∧
        (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
          (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) ∧
        let A := fun k => traceCokernel p p (axisSubgroup q (n + k))
          (MulAut.conj τ).toMonoidHom
        ∃ k, Finite (A k) ∧ Finite (A (k + 1)) ∧ Nat.card (A k) = Nat.card (A (k + 1))
  have ht : T = T' := by
    funext m q n
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    let : TopologicalSpace D := ⊥
    let : DiscreteTopology D := ⟨rfl⟩
    apply propext
    constructor
    · rintro ⟨cq, sq, hk, hI, τ, hτ, hd, h, k, he⟩
      have h₀ := axis_trace_card q cq h τ p (n + k)
      have h₁ := axis_trace_card q cq h τ p (n + (k + 1))
      rw [← Nat.add_assoc] at h₁
      refine ⟨cq, sq, hk, finite_inertia_image π q n hw hI, hI, τ, hτ, hd, k, h₀.1, ?_⟩
      dsimp only
      rw [← Nat.add_assoc]
      exact ⟨h₁.1, h₀.2.trans (he.trans h₁.2.symm)⟩
    · rintro ⟨cq, sq, hk, _, hI, τ, hτ, hd, k, _, _, he⟩
      let h := fun i => (axis_fixed_field p K Ω D q cq i).2
      have h₀ := axis_trace_card q cq h τ p (n + k)
      have h₁ := axis_trace_card q cq h τ p (n + (k + 1))
      have he' := h₀.2.symm.trans (he.trans h₁.2)
      rw [← Nat.add_assoc] at he'
      exact ⟨cq, sq, hk, hI, τ, hτ, hd, h, k, he'⟩
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, ?_⟩
  unfold W U
  rw [ht]
  exact ⟨hw', hu'⟩

end B0193
