module

public import B0178.Configuration.PrismPowers

@[expose] public section

namespace B0178

open PrismPoint Function

variable {N l : ℕ} {R : Type} [AddCommGroup R]

abbrev RungParam (N : ℕ) := {i : Fin (prismSize N) // ¬ IsMissing N i ∧ i.val ≠ 1}

theorem signedParameter_sub_update (t : PrismParam N → R) (k : RungParam N)
    (u v : R) (j : Fin (prismSize N)) :
    signedParameter (update t (.inl k) u) j - signedParameter (update t (.inl k) v) j =
      if j = k.val then prismSign k.val (u - v) else 0 := by
  by_cases hj : j = k.val
  · subst j
    simp [signedParameter, k.property.1, k.property.2, prismSign]
    split <;> abel
  · unfold signedParameter
    split_ifs with h
    · have hne : (⟨j, h⟩ : RungParam N) ≠ k := fun he => hj (congrArg Subtype.val he)
      simp [hne]
    · simp

theorem prismIncrement_sub_update (t : PrismParam N → R) (b : R) (k : RungParam N)
    (u v : R) (c : Fin 2) (j : Fin (prismSize N)) :
    prismIncrement (update t (.inl k) u) b c j - prismIncrement (update t (.inl k) v) b c j =
      (if j = k.val then prismSign k.val (u - v) else 0) -
        (if j = prismOne N then prismSign k.val (u - v) else 0) := by
  unfold prismIncrement
  rw [add_sub_add_right_eq_sub, sub_sub_sub_comm, signedParameter_sub_update]
  by_cases h : j = prismOne N
  · simp only [h, ↓reduceIte, ← Finset.sum_sub_distrib, signedParameter_sub_update,
      Finset.sum_ite_eq', Finset.mem_univ]
  · simp [h]

def prismPosition (i : Fin (prismSize N)) : ℕ :=
  if i.val = 0 then prismSize N else i.val

theorem prismPosition_pos (i : Fin (prismSize N)) : 0 < prismPosition i := by
  unfold prismPosition
  split <;> omega

theorem prismPosition_le (i : Fin (prismSize N)) : prismPosition i ≤ prismSize N := by
  unfold prismPosition
  split <;> omega

theorem prismPosition_injective (N : ℕ) : Injective (@prismPosition N) := by
  intro i j h
  apply Fin.ext
  unfold prismPosition at h
  split_ifs at h <;> omega

theorem prismFlow_edge_sub_update (t : PrismParam N → R) (b : R) (k : RungParam N)
    (u v : R) (c : Fin 2) (i : Fin (prismSize N)) :
    prismFlow (l := l) (update t (.inl k) u) b (edge c i) -
      prismFlow (l := l) (update t (.inl k) v) b (edge c i) =
      if prismPosition i < prismPosition k.val then prismSign k.val (u - v) else 0 := by
  rw [prismFlow, prismFlow, sub_sub_sub_comm, sub_sub_sub_comm
    (prismIncrement _ _ _ (prismZero N)), prismIncrement_sub_update]
  simp only [update_of_ne (show (Sum.inr c : PrismParam N) ≠ .inl k by simp),
    sub_self, sub_zero, prismIntegral, ← Finset.sum_sub_distrib, prismIncrement_sub_update]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, prismPosition, prismZero,
    prismOne, Fin.ext_iff]
  split_ifs <;> first | contradiction | omega | abel

theorem prismFlow_edge_sub_update_base (t : PrismParam N → R) (b : R) (c d : Fin 2)
    (u v : R) (i : Fin (prismSize N)) :
    prismFlow (l := l) (update t (.inr d) u) b (edge c i) -
      prismFlow (l := l) (update t (.inr d) v) b (edge c i) =
      if c = d then v - u else 0 := by
  have he (r : R) : prismIncrement (update t (.inr d) r) b c = prismIncrement t b c := by
    funext j
    simp [prismIncrement, signedParameter]
  rw [prismFlow, prismFlow, he, he]
  by_cases h : c = d
  · simp [h]
  · simp [h]

end B0178
