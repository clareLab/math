module

public import B0198.RamifiedCharacters.Arithmetic.IsotropyTransfer
public import B0198.RamifiedCharacters.Algebra.NormalizedForm

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField B0198.Twists

theorem normalized_isotropy : Statements.NormalizedIsotropy := by
  intro F L _ _ _ _ _ n ρ S C β hβ iso T hT
  obtain ⟨T₀, ⟨⟨M₀, hM₀⟩, _⟩, c₀, hc₀, _, cup₀⟩ := iso
  obtain ⟨⟨M, hM⟩, stable⟩ := hT
  subst hM₀ hM
  obtain ⟨c, hc, bound, x, hx, y, hy, hxy⟩ := normalized_form 2 n M β hβ
  refine ⟨c, hc, bound, ⟨x, hx, y, hy, hxy⟩, ?_⟩
  intro v hv ψ u w hu hw hCu hCw k hk
  let Z : Submodule ℚ_[2] (decomposition L v → Space n) :=
    Submodule.map (cocycles (localTwist L ρ v ψ)).subtype
      (Submodule.comap (Submodule.mkQ _) (C v ψ))
  have memZ : ∀ u : cocycles (localTwist L ρ v ψ), Submodule.Quotient.mk u ∈ C v ψ →
      u.1 ∈ Z := fun u h => ⟨u, h, rfl⟩
  have neg : ∀ z ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}, -z ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : ∀ i, ‖s i‖ ≤ 1 := hs
    exact ⟨-s, fun i => by simpa using hs' i, by simp⟩
  have hσ : ∀ g, ∀ z ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1},
      localTwist L ρ v ψ g z ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := by
    intro g z hz
    have h : ρ g.1 z ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := stable g.1 z hz
    change ((ψ g : ℤ) : ℚ_[2]) • ρ g.1 z ∈ _
    rcases Int.units_eq_one_or (ψ g) with e | e
    · rw [e, Units.val_one, Int.cast_one, one_smul]
      exact h
    · rw [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      exact neg _ h
  refine isotropy_transfer F L (decomposition L v) n (localTwist L ρ v ψ) β Z M₀ M c₀ c hc₀ hσ
    bound ?_ u.1 (memZ u hCu) w.1 (memZ w hCw) hu hw k hk
  rintro _ ⟨u', hu', rfl⟩ _ ⟨w', hw', rfl⟩ hu'' hw'' k hk
  exact cup₀ v hv ψ u' w' hu'' hw'' hu' hw' k hk

end B0198.RamifiedCharacters
