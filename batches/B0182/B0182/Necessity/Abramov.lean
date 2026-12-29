module

public import B0182.BoundedGroup.Surjection
public import B0182.ShiftSystem.Factors

@[expose] public section

namespace B0182

open MeasureTheory

theorem not_forall_isAbramov_of_surjective {Γ : Type} [AddCommGroup Γ] {p : ℕ} [Fact p.Prime]
    {e k : ℕ} (hcase : (e = 1 ∧ p + 3 ≤ k) ∨ (2 ≤ e ∧ 2 ≤ k))
    {ψ : Γ →+ (ℕ →₀ ZMod (p ^ e))} (hψ : Function.Surjective ψ) :
    ¬ ∀ (X : Type) [MeasurableSpace X] [AddAction Γ X] (μ : Measure X),
      Statements.IsSystem Γ μ → Statements.IsErgodicAction Γ μ →
        Statements.IsOfOrderAtMost Γ μ k → Statements.IsAbramov Γ μ k := by
  intro hall
  obtain ⟨X, Y, mX, mY, aX, aY, μ, ν, π, hsX, -, heX, hoX, hnX, -⟩ :=
    nonAbramovFactors_pullback ψ hψ (nonAbramovFactors p e k hcase)
  exact hnX (@hall X mX aX μ hsX heX hoX)

theorem abramovBoundedExponent_necessary (Γ : Type) [AddCommGroup Γ] [Countable Γ]
    (hexp : ∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) (k : ℕ) (hk : 2 ≤ k)
    (hall : ∀ (X : Type) [MeasurableSpace X] [AddAction Γ X] (μ : Measure X),
      Statements.IsSystem Γ μ → Statements.IsErgodicAction Γ μ →
        Statements.IsOfOrderAtMost Γ μ k → Statements.IsAbramov Γ μ k) :
    ∀ p : ℕ, p.Prime → (Statements.primary Γ p).Infinite →
      ((p • ·) '' Statements.primary Γ p).Finite ∧ k ≤ p + 2 := by
  intro p hp hinf
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, hm, hmΓ⟩ := hexp
  refine ⟨?_, ?_⟩
  · by_contra hfin
    obtain ⟨ψ, hψ⟩ := exists_surjective_finsupp_zmod_prime_sq hm hmΓ hfin
    exact not_forall_isAbramov_of_surjective (e := 2) (Or.inr ⟨le_rfl, hk⟩) hψ hall
  · by_contra hlt
    push Not at hlt
    obtain ⟨ψ, hψ⟩ := exists_surjective_finsupp_zmod_prime hm hmΓ hinf
    have hs := surjective_mapRange_castHom (m := p) (n := p ^ 1) (by simp)
    exact not_forall_isAbramov_of_surjective (e := 1) (Or.inl ⟨rfl, by omega⟩)
      (ψ := (Finsupp.mapRange.addMonoidHom
        (ZMod.castHom (by simp) (ZMod (p ^ 1))).toAddMonoidHom).comp ψ)
      (hs.comp hψ) hall

end B0182
