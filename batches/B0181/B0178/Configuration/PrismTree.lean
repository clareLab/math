module

public import B0178.Configuration.PrismEquations

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ}

theorem prism_tree_induction {C : PrismPoint N l → Prop}
    (hA : C A) (h₁ : C X1) (hq : ∀ q, C (ofParam q))
    (h₀ : ∀ c, C (base c) → C (edge c (prismZero N)))
    (hprev : ∀ c i, C (xVertex c i) → C (edge c i) → C (edge c (prismPrev i)))
    (hx : ∀ c i, C (edge c (prismPrev i)) → C (edge c i) → C (xVertex c i)) :
    (∀ c i, C (edge c i)) ∧ ∀ i, C (rung i) := by
  have hfree (c : Fin 2) (i : Fin (prismSize N)) (hi : i.val ≠ 1) : C (xVertex c i) := by
    unfold xVertex
    split_ifs with h
    · exact h₁
    · exact hA
    · exact hq (.inl ⟨i, h, hi⟩)
  have he (c : Fin 2) (i : Fin (prismSize N)) : C (edge c i) := by
    have hz := h₀ c (hq (.inr c))
    have ht := hprev c (prismZero N) (hfree c _ (by simp [prismZero])) hz
    suffices hm : ∀ j : Fin (prismSize N), j.val ≠ 0 → C (edge c j) by
      by_cases hi : i.val = 0
      · rw [show i = prismZero N from Fin.ext hi]
        exact hz
      exact hm i hi
    intro j hj
    induction j using WellFounded.induction
        (measure (fun u : Fin (prismSize N) => prismSize N - u.val)).wf with
    | h j ih =>
      by_cases hj' : j.val + 1 < prismSize N
      · let k : Fin (prismSize N) := ⟨j.val + 1, hj'⟩
        have hk : (measure (fun u : Fin (prismSize N) => prismSize N - u.val)).rel k j := by
          change prismSize N - (j.val + 1) < prismSize N - j.val
          omega
        have he : prismPrev k = j := by
          apply Fin.ext
          simp [prismPrev_val, k]
        rw [← he]
        exact hprev c k (hfree c k (by simp [k, hj])) (ih k hk (by simp [k]))
      · have he : j = prismPrev (prismZero N) := by
          apply Fin.ext
          rw [prismPrev_val]
          simp only [prismZero, ↓reduceIte]
          omega
        rwa [he]
  refine ⟨he, fun i => ?_⟩
  have hi := hx 0 i.val (he _ _) (he _ _)
  simpa [xVertex, i.property] using hi

theorem exists_failure_of_prism_equations {R : Type} [AddCommGroup R]
    (x : PrismPoint 1 l → R) (hne : x X1 ≠ x A) :
    ¬ SatisfiesPrismEquations x := by
  intro h
  have ht := h.nsmul_eq_zero
  rw [one_smul, sub_eq_zero] at ht
  exact hne ht

end B0178
