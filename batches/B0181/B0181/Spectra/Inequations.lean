module

public import B0181.Spectra.Descent

@[expose] public section

open B0178

namespace B0181

open DifferencePolynomial DifferenceSystem

theorem frobeniusPowerDescent :
  ∀ (p : ℕ) [Fact p.Prime] (m k : ℕ) (n : Fin k → ℤ)
    (e : Set (DifferencePolynomial m k)) (d : List (DifferencePolynomial m k))
    (K : Type) [Field K] [CharP K p] (σ : K ≃+* K), (∀ z, σ z = z ^ p) →
    ∀ x : Fin m → K, (∀ f ∈ e, f.eval (fun i => σ ^ n i) x = 0) →
      (∀ f ∈ d, f.eval (fun i => σ ^ n i) x ≠ 0) →
      ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (τ : L ≃+* L)
        (y : Fin m → L), (∀ z, τ z = z ^ p) ∧
        (∀ f ∈ e, f.eval (fun i => τ ^ n i) y = 0) ∧
        ∀ f ∈ d, f.eval (fun i => τ ^ n i) y ≠ 0 := by
  intro p hp m k n e d K _ _ σ hσ x he hd
  let τ := fun i => σ ^ n i
  let u := Fin.cons (α := fun _ : Fin (m + 1) => K) ((product d).eval τ x)⁻¹ x
  have hu : u ∘ Fin.succ = x := by ext i; simp [u]
  let E := {f | f ∈ inverseEquations [] d} ∪ (rename Fin.succ id '' e)
  have hE : ∀ f ∈ E, f.eval τ u = 0 := by
    rintro f (hf | ⟨g, hg, rfl⟩)
    · apply (eval_inverseEquations [] d τ u).mpr _ f hf
      rw [hu]
      exact ⟨inv_mul_cancel₀ ((eval_product_ne_zero _ _ _).mpr hd), by simp⟩
    · rw [eval_rename, hu]
      exact he g hg
  obtain ⟨L, _, _, _, v, hv⟩ := exists_finite_solution_zpow σ hσ E n u hE
  let ρ := frobeniusEquiv L p
  let π := fun i => ρ ^ n i
  refine ⟨L, inferInstance, inferInstance, inferInstance, ρ, v ∘ Fin.succ, fun z => rfl, ?_, ?_⟩
  · intro f hf
    have h := hv _ (Or.inr ⟨f, hf, rfl⟩)
    rw [eval_rename] at h
    exact h
  · have h := (eval_inverseEquations [] d π v).mp fun f hf => hv f (Or.inl hf)
    exact (eval_product_ne_zero _ _ _).mp (right_ne_zero_of_mul_eq_one h.1)

end B0181
