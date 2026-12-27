module

public import B0166.Frobenius.Span

@[expose] public section

noncomputable section

namespace B0166

open Module Finset

variable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

omit [IsAlgClosed K] in
theorem powerSpan_one {M : Type} [AddCommGroup M] [Module K M] (μ : BilinearProduct K M) :
    powerSpan μ 1 = ⊤ := by
  rw [powerSpan, eq_top_iff]
  intro x _
  exact Submodule.subset_span ⟨x, power_one μ x⟩

theorem frobenius_span_closed : ∀ (a : ℕ) (M : Type) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (μ : BilinearProduct K M), IsCommAssocProduct μ →
      IsNilpotentProduct (binaryProduct μ) → p ^ a * finrank K (powerSpan μ (p ^ a)) ≤
        finrank K M := by
  intro a
  induction a with
  | zero =>
    intro M _ _ _ μ _ _
    rw [pow_zero, powerSpan_one, finrank_top, one_mul]
  | succ a ih =>
    intro M _ _ _ μ hμ hnil
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hR : ∀ x ∈ powerSpan μ p, ∀ y ∈ powerSpan μ p, μ x y ∈ powerSpan μ p :=
      fun x hx y hy => by
        have := powerSpan_mul_mem μ hμ p 1 (x := x) (y := y) (by rw [pow_one]; exact hx)
          (by rw [pow_one]; exact hy)
        rwa [pow_one] at this
    let μR := restrictProduct μ (powerSpan μ p) hR
    have hμR := restrict_commAssoc μ (powerSpan μ p) hR hμ
    have hnilR : IsNilpotentProduct (binaryProduct μR) := by
      obtain ⟨k, hk⟩ := hnil
      exact ⟨k, restrict_productsVanish μ (powerSpan μ p) hR hk⟩
    have h1 := ih (powerSpan μ p) μR hμR hnilR
    have h2 := frobenius_span_bound_closed μ hμ p hnil
    have hmap : (powerSpan μR (p ^ a)).map (powerSpan μ p).subtype =
        powerSpan μ (p ^ (a + 1)) := by
      rw [show powerSpan μR (p ^ a) = Submodule.span K (Set.range (power μR (p ^ a))) from rfl,
        Submodule.map_span, show powerSpan μ (p ^ (a + 1)) =
          Submodule.span K (Set.range (power μ (p ^ (a + 1)))) from rfl]
      apply congrArg (Submodule.span K)
      ext w
      constructor
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
        obtain ⟨x, hx⟩ := exists_power_eq_of_mem μ hμ p 1 (by rw [pow_one]; exact r.2)
        rw [pow_one] at hx
        refine ⟨x, ?_⟩
        rw [Submodule.subtype_apply, restrict_power, ← hx, pow_succ',
          power_mul μ hμ hp1 (one_le_prime_pow p a)]
      · rintro ⟨x, rfl⟩
        refine ⟨power μR (p ^ a) ⟨power μ p x, Submodule.subset_span ⟨x, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
        rw [Submodule.subtype_apply, restrict_power, pow_succ',
          power_mul μ hμ hp1 (one_le_prime_pow p a)]
    have h3 : finrank K (powerSpan μ (p ^ (a + 1))) = finrank K (powerSpan μR (p ^ a)) := by
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm
    rw [h3, pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left _ h1).trans h2

end B0166
