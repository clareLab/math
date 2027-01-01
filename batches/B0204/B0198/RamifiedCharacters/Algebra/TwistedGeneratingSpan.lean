module

public import B0198.RamifiedCharacters.Algebra.GeneratingSpan
import Mathlib.Algebra.Ring.Int.Units

public section

namespace B0198.RamifiedCharacters

variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

theorem twisted_action_mul (ρ : G →* V →ₗ[K] V) (χ : G →* ℤˣ) :
    let T := fun g => ((χ g : ℤ) : K) • ρ g
    (∀ x, T 1 x = x) ∧ ∀ g h x, T (g * h) x = T g (T h x) := by
  intro T
  constructor
  · intro x
    simp [T]
  intro g h x
  simp [T, mul_smul]
  exact smul_comm _ _ _

theorem twisted_generating_span : Statements.TwistedGeneratingSpan := by
  intro K G I V _ _ _ _ _ ρ χ split T c hc gen w
  obtain ⟨one, mul⟩ := twisted_action_mul ρ χ
  refine generating_span T one mul ?_ c hc ?_ w
  · intro L stable
    have old (g : G) (x : V) (hx : x ∈ L) : ρ g x ∈ L := by
      have h := stable g x hx
      rcases Int.units_eq_one_or (χ g) with e | e <;> simpa [T, e] using h
    obtain ⟨U, comp, keep⟩ := split L old
    exact ⟨U, comp.symm, fun g x hx => U.smul_mem _ (keep g x hx)⟩
  intro e idem commute hv
  by_contra ne
  refine gen e ?_ (LinearMap.ext idem) ne hv
  intro g x
  have h := commute g x
  rcases Int.units_eq_one_or (χ g) with eq | eq <;> simpa [T, eq] using h

end B0198.RamifiedCharacters
