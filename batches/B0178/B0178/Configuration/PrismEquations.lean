module

public import B0178.Configuration.Prism

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ}

theorem card_isMissing (N : ℕ) :
    (Finset.univ.filter (IsMissing N)).card = N := by
  let f (i : ℕ) (hi : i ∈ Finset.range N) : Fin (prismSize N) :=
    ⟨4 * (i + 1), by rw [Finset.mem_range] at hi; unfold prismSize; omega⟩
  refine Eq.trans ?_ (Finset.card_range N)
  symm
  apply Finset.card_bij f
  · intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have := Finset.mem_range.mp hi
    unfold IsMissing f
    simp only
    omega
  · intro i hi j hj hij
    have := congrArg Fin.val hij
    simp only [f] at this
    omega
  · intro j hj
    have hm := (Finset.mem_filter.mp hj).2
    unfold IsMissing at hm
    refine ⟨j.val / 4 - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    simp only [f]
    omega

def prismPrevEquiv (N : ℕ) : Equiv.Perm (Fin (prismSize N)) where
  toFun := prismPrev
  invFun := prismNext
  left_inv := prismNext_prismPrev
  right_inv := prismPrev_prismNext

theorem prism_sum_sub_prev {R : Type} [AddCommGroup R] (f : Fin (prismSize N) → R) :
    ∑ i, (f (prismPrev i) - f i) = 0 := by
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (prismPrevEquiv N) f)

def SatisfiesPrismEquations {R : Type} [AddCommGroup R] (x : PrismPoint N l → R) : Prop :=
  ∀ c i, x (xVertex c i) = if i.val % 2 = 0 then x (edge c (prismPrev i)) - x (edge c i)
    else x (edge c i) - x (edge c (prismPrev i))

theorem SatisfiesPrismEquations.nsmul_eq_zero {R : Type} [AddCommGroup R]
    {x : PrismPoint N l → R} (h : SatisfiesPrismEquations x) :
    N • (x X1 - x A) = 0 := by
  let f (i : Fin (prismSize N)) := x (edge 0 i) - x (edge 1 i)
  have he (i : Fin (prismSize N)) :
      f (prismPrev i) - f i = if IsMissing N i then x X1 - x A else 0 := by
    have h₀ := h 0 i
    have h₁ := h 1 i
    unfold f
    by_cases hm : IsMissing N i
    · have hpar : i.val % 2 = 0 := by unfold IsMissing at hm; omega
      simp [xVertex, hm, hpar] at h₀ h₁ ⊢
      rw [h₀, h₁]
      abel
    · simp only [xVertex, hm, ↓reduceDIte, ↓reduceIte] at h₀ h₁ ⊢
      have hh := h₀.symm.trans h₁
      split at hh
      · rw [show ∀ a b c d : R, a - b - (c - d) = a - c - (b - d) by
          intros; abel, hh, sub_self]
      · rw [show ∀ a b c d : R, a - b - (c - d) = d - b - (c - a) by
          intros; abel, hh, sub_self]
  have hs := prism_sum_sub_prev f
  simp_rw [he] at hs
  rw [← Finset.sum_filter, Finset.sum_const, card_isMissing] at hs
  exact hs

theorem SatisfiesPrismEquations.ringChar_dvd {K : Type} [Field K]
    {x : PrismPoint N l → K} (h : SatisfiesPrismEquations x) (h₁ : x X1 ≠ x A) :
    ringChar K ∣ N := by
  have he := h.nsmul_eq_zero
  rw [nsmul_eq_mul, mul_eq_zero] at he
  exact (CharP.cast_eq_zero_iff K (ringChar K) N).mp (he.resolve_right (sub_ne_zero.mpr h₁))

end B0178
