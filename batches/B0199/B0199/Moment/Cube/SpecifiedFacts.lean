module

public import B0199.Moment.Cube.Conditions

@[expose] public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem Shape.labelledRep_spec (fr : Shape D d m) (x : ActiveTuple m D.F) (k : ℕ)
    (ℓ : fr.StrictLabel k)
    (h : ∃ θ, θ ∈ representatives D d.lattice k (fr.twistAt x) ∧ fr.strictLabel k x θ = ℓ) :
    fr.labelledRep x k ℓ ∈ representatives D d.lattice k (fr.twistAt x) ∧
      fr.strictLabel k x (fr.labelledRep x k ℓ) = ℓ :=
  Classical.epsilon_spec h

theorem specifiedFacts_of_injective (hinj : StrictLabelInjective) : SpecifiedFacts := by
  intro D d m fr spec x hx
  obtain ⟨hadm, -, -, hsample, hreg₁, hreg₂, hfirst, hU₀, hUR, hHR, -, τ, hτ, hlab, hcol,
    hfull, -⟩ := hx
  obtain ⟨hmem, hℓ⟩ := fr.labelledRep_spec x 2 spec.column ⟨τ, hτ, hlab⟩
  have huniq : ∀ θ ∈ representatives D d.lattice 2 (fr.twistAt x),
      fr.strictLabel 2 x θ = spec.column → θ = fr.labelledRep x 2 spec.column :=
    fun θ hθ hθℓ => hinj D d m fr x 2 (by norm_num) hadm θ hθ _ hmem (hθℓ.trans hℓ.symm)
  have hτeq := huniq τ hτ hlab
  refine ⟨hsample, hreg₁, hreg₂, hU₀, hUR, hHR, hmem, hℓ, huniq, ?_, ?_, ?_⟩
  · rw [← hτeq]
    exact hcol
  · rw [← hτeq]
    exact hfull
  · rw [hℓ]
    exact hfirst

end B0199.Moment.Cube
