module

public import B0178.Representation.PrismLines

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l}

theorem detThree_of_common_pair {a b c d : Fin 3 → K} (hb : b 2 = 1) (hc : c 2 = 1)
    (hne : b ≠ c) (ha : detThree a b c = 0) (hd : detThree d b c = 0) :
    detThree a b d = 0 := by
  simp only [detThree_eq, hb, hc] at ha hd ⊢
  have he (i : Fin 3) (hi : i = 0 ∨ i = 1) (hn : b i ≠ c i) :
      detThree a b d = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [zero_mul, detThree_eq, hb]
    rcases hi with rfl | rfl
    · linear_combination (a 0 - a 2 * b 0) * hd - (d 0 - d 2 * b 0) * ha
    · linear_combination (a 1 - a 2 * b 1) * hd - (d 1 - d 2 * b 1) * ha
  have h : b 0 ≠ c 0 ∨ b 1 ≠ c 1 := by
    by_contra! h
    apply hne
    funext j
    fin_cases j <;> simp [h, hb, hc]
  rcases h with hn | hn
  · simpa only [detThree_eq, hb] using he 0 (Or.inl rfl) hn
  · simpa only [detThree_eq, hb] using he 1 (Or.inr rfl) hn

theorem mem_X_cases (hx : prismPlane x = none) : x = P ∨ OnPencil .X x := by
  by_cases h : x = P
  · exact Or.inl h
  exact Or.inr ⟨prismPlane_none_iff.mp hx, h⟩

theorem IsPrismAssignment.two_directions (ht : IsPrismAssignment l t)
    (hx : prismPlane x = none) (hy : prismPlane y = none) (hxy : x ≠ y)
    (hz : prismColumn t z 2 = 1) :
    detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) ≠ 0 := by
  rcases mem_X_cases hx with rfl | h₁ <;> rcases mem_X_cases hy with rfl | h₂
  · exact (hxy rfl).elim
  · rw [prismColumn_X t h₂, show prismColumn t (P : PrismPoint N l) = ![1, 0, 0] from rfl]
    simp [detThree_eq, hz]
  · rw [prismColumn_X t h₁, show prismColumn t (P : PrismPoint N l) = ![1, 0, 0] from rfl]
    simp [detThree_eq, hz]
  · rw [prismColumn_X t h₁, prismColumn_X t h₂]
    simpa [detThree_eq, hz] using sub_ne_zero.mpr (ht.distinct_X h₁ h₂ hxy)

theorem detThree_cycle_zero (a b c : Fin 3 → K) (h : detThree a b c = 0) :
    detThree b c a = 0 := by rwa [← detThree_cycle]

theorem detThree_swap_zero (a b c : Fin 3 → K) (h : detThree a b c = 0) :
    detThree b a c = 0 := by rw [detThree_swap, h, neg_zero]

theorem IsPrismAssignment.direction_unique (ht : IsPrismAssignment l t)
    {w : PrismPoint N l} (hx : prismPlane x = none) (hw : prismPlane w = none)
    (hy : prismColumn t y 2 = 1) (hz : prismColumn t z 2 = 1)
    (hne : prismColumn t y ≠ prismColumn t z)
    (hc : AreCollinear (prismLines N l) w y z)
    (h : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  have he := detThree_of_common_pair hy hz hne h (ht.collinear hc).1
  by_cases heq : w = x
  · exact heq ▸ hc
  exact (ht.two_directions hw hx heq hy (detThree_cycle_zero _ _ _
    (detThree_cycle_zero _ _ _ he))).elim

theorem collinear_of_direction {w : PrismPoint N l} (hwy : w ≠ y)
    (h : AreCollinear (prismLines N l) w y z) (h' : AreCollinear (prismLines N l) w x y) :
    AreCollinear (prismLines N l) x y z := by
  obtain ⟨D, hD, hw, hy, hz⟩ := h
  obtain ⟨D', hD', hw', hx, hy'⟩ := h'
  have he := isPartialLinearSpace_prismLines N l D hD D' hD' w y hwy hw hy hw' hy'
  subst D'
  exact ⟨D, hD, hx, hy, hz⟩

end B0178
