module

public import B0181.Flock.GateEquations
public import B0181.Representation.GateProducts
public import B0178.Representation.DirectSum

@[expose] public section

open B0178

namespace B0181.GateSystem

variable {Λ A M R K : Type} [Field K] (S : GateSystem Λ A M) (r : R → Λ)

def commutatorSystem : GateSystem (Λ ⊕ R × Fin 4) A (M ⊕ R × Fin 3) where
  one := .inl S.one
  summand₁ g := .inl (S.summand₁ g)
  summand₂ g := .inl (S.summand₂ g)
  sum g := .inl (S.sum g)
  factor₁
    | .inl g => .inl (S.factor₁ g)
    | .inr (s, i) => ![.inr (s, 0), .inr (s, 1), .inl (r s)] i
  factor₂
    | .inl g => .inl (S.factor₂ g)
    | .inr (s, i) => ![.inr (s, 1), .inr (s, 0), .inr (s, 3)] i
  product
    | .inl g => .inl (S.product g)
    | .inr (s, i) => ![.inr (s, 2), .inr (s, 3), .inr (s, 2)] i

variable {S r}

theorem isAdmissible_commutatorSystem (hS : S.IsAdmissible) (hr : ∀ s, r s ≠ S.one) :
    (S.commutatorSystem r).IsAdmissible := by
  constructor
  · intro g
    simpa [commutatorSystem] using hS.1 g
  · rintro (g | ⟨s, i⟩)
    · simpa [commutatorSystem] using hS.2 g
    · fin_cases i <;> simp [commutatorSystem, hr s]

theorem SatisfiesEquations.of_commutatorSystem {σ : K ≃+* K}
    {w : Λ ⊕ R × Fin 4 → ℤ} {c : Λ ⊕ R × Fin 4 → K}
    (h : (S.commutatorSystem r).SatisfiesEquations σ w c) :
    S.SatisfiesEquations σ (w ∘ Sum.inl) (c ∘ Sum.inl) ∧ ∀ s, w (.inl (r s)) = 0 := by
  refine ⟨⟨fun s => h.ne_zero (.inl s), h.one, h.weight_one,
    fun g => h.weight_product (.inl g), fun g => h.product (.inl g), h.sum⟩, fun s => ?_⟩
  have h₀ := h.weight_product (.inr (s, 0))
  have h₁ := h.weight_product (.inr (s, 1))
  have h₂ := h.weight_product (.inr (s, 2))
  simp [commutatorSystem] at h₀ h₁ h₂
  omega

theorem linearCharacteristicSet_commutatorSystem [Finite Λ] [Finite A] [Finite M] [Finite R]
    [Nonempty R] (hS : (S.commutatorSystem r).IsAdmissible) :
    linearCharacteristicSet ((S.commutatorSystem r).matroid hS) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro p ⟨L, _, m, v, -, hv⟩
  obtain ⟨c, hc, -, -, hp⟩ := exists_injective_of_linear (f := v) (K := L) hS hv
  obtain ⟨s⟩ := ‹Nonempty R›
  have h₀ := hp (.inr (s, 0))
  have h₁ := hp (.inr (s, 1))
  simp [commutatorSystem] at h₀ h₁
  have he := hc (h₀.trans ((mul_comm _ _).trans h₁.symm))
  simp at he

end B0181.GateSystem
