module

public import B0181.Configuration.PartialSums

@[expose] public section

open B0178

namespace B0181.DifferenceGateSystem

open SumIndex

variable {Λ K A M J T : Type} {n : ℕ} [NeZero n] [Field K]
  (S : DifferenceGateSystem Λ A M J T) (t : Fin n → Bool × Λ)

def withSum : DifferenceGateSystem (Λ ⊕ SumIndex n) (A ⊕ Fin n ⊕ Fin n ⊕ Fin n) M J T where
  one := .inl S.one
  summand₁
    | .inl g => .inl (S.summand₁ g)
    | .inr (.inl i) => .inr (if (t i).1 then initial i else shifted i)
    | .inr (.inr (.inl i)) => .inr (shifted i)
    | .inr (.inr (.inr i)) => .inr (backward i.succ)
  summand₂
    | .inl g => .inl (S.summand₂ g)
    | .inr (.inl i) => .inl (t i).2
    | .inr (.inr (.inl i)) => .inr (parameter i)
    | .inr (.inr (.inr i)) => .inr (parameter i)
  sum
    | .inl g => .inl (S.sum g)
    | .inr (.inl i) => .inr (if (t i).1 then shifted i else initial i)
    | .inr (.inr (.inl i)) => .inr (forward i.succ)
    | .inr (.inr (.inr i)) => .inr (terminal i)
  factor₁ g := .inl (S.factor₁ g)
  factor₂ g := .inl (S.factor₂ g)
  product g := .inl (S.product g)
  operator := S.operator
  argument g := .inl (S.argument g)
  value g := .inl (S.value g)

variable {S t}

theorem IsAdmissible.withSum (hs : S.IsAdmissible) (t : Fin n → Bool × Λ) :
    (S.withSum t).IsAdmissible := by
  refine ⟨fun g => ?_, fun g => ?_, fun _ _ he => hs.2.2 (Sum.inl_injective he)⟩
  · simpa [DifferenceGateSystem.withSum] using hs.1 g
  · simpa [DifferenceGateSystem.withSum] using hs.2.1 g

theorem IsSolution.of_withSum {σ : J → K ≃+* K} {v : Λ ⊕ SumIndex n → K}
    (hv : (S.withSum t).IsSolution σ v) :
    S.IsSolution σ (v ∘ Sum.inl) ∧ ∑ i, signedValue (v ∘ Sum.inl) (t i) = 0 := by
  refine ⟨⟨hv.one, fun g => hv.sum (.inl g), hv.product, hv.apply⟩, sum_eq_zero ?_⟩
  intro i
  refine ⟨?_, hv.sum (.inr (.inr (.inl i))), hv.sum (.inr (.inr (.inr i)))⟩
  have he := hv.sum (.inr (.inl i))
  cases h : (t i).1 <;> simp [withSum, signedValue, h] at he ⊢
  · rw [he, add_neg_cancel_right]
  · exact he

theorem IsInjectiveSolution.exists_withSum [Finite Λ] [Infinite K] {p : ℕ} {m : J → ℕ}
    {v : Λ → K} (hv : S.IsInjectiveSolution p m v) (ht : ∑ i, signedValue v (t i) = 0) :
    ∃ c : Λ ⊕ SumIndex n → K, (S.withSum t).IsInjectiveSolution p m c ∧ c ∘ Sum.inl = v := by
  let x := fun i => signedValue v (t i)
  have hx (i : Fin n) : x i ≠ 0 := by simp [x, signedValue]; split <;> simp [hv.ne_zero]
  obtain ⟨y, hy, hy₀⟩ := exists_injective_evaluate hv.injective hv.ne_zero hx
  let w := evaluate v x y
  have h : SatisfiesSum t w := satisfiesSum_evaluate v t y ht
  refine ⟨w, ⟨hy, hy₀, hv.one, ?_, hv.product, hv.apply, hv.distinct, hv.positive⟩, rfl⟩
  rintro (g | i | i | i)
  · exact hv.sum g
  · have H := (h i).1
    cases he : (t i).1 <;> simp [withSum, signedValue, he] at H ⊢
    · rw [H, add_assoc, neg_add_cancel, add_zero]
    · exact H
  · exact (h i).2.1
  · exact (h i).2.2

end B0181.DifferenceGateSystem
