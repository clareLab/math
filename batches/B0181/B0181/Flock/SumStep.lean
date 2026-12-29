module

public import B0181.Flock.SumSpace

@[expose] public section

open B0178

namespace B0181

variable {α β K : Type} [Field K]
  {X X' : Submodule K (α → K)} {Y Y' : Submodule K (β → K)}

theorem sumSpace_eq_iff : sumSpace X Y = sumSpace X' Y' ↔ X = X' ∧ Y = Y' := by
  constructor
  · intro h
    constructor
    · ext w
      have he (A : Submodule K (α → K)) (B : Submodule K (β → K)) :
          w ∈ A ↔ Sum.elim w 0 ∈ sumSpace A B := ⟨fun hw => ⟨hw, B.zero_mem⟩, fun hw => hw.1⟩
      rw [he X Y, he X' Y', h]
    · ext w
      have he (A : Submodule K (α → K)) (B : Submodule K (β → K)) :
          w ∈ B ↔ Sum.elim (0 : α → K) w ∈ sumSpace A B :=
        ⟨fun hw => ⟨A.zero_mem, hw⟩, fun hw => hw.2⟩
      rw [he X Y, he X' Y', h]
  · rintro ⟨rfl, rfl⟩
    rfl

variable [DecidableEq α] [DecidableEq β]

theorem sumSpace_step_left_iff (i : α) :
    sumSpace X Y ⊓ LinearMap.ker (LinearMap.proj (.inl i)) =
      (sumSpace X' Y').map (zeroAt K (.inl i)) ↔
      X ⊓ LinearMap.ker (LinearMap.proj i) = X'.map (zeroAt K i) ∧ Y = Y' := by
  have H : sumSpace X Y ⊓ LinearMap.ker (LinearMap.proj (.inl i)) =
      sumSpace (X ⊓ LinearMap.ker (LinearMap.proj i)) Y := by
    ext w
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have H' : (sumSpace X' Y').map (zeroAt K (.inl i)) = sumSpace (X'.map (zeroAt K i)) Y' := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨_, hv.1, ?_⟩, ?_⟩
      · ext a
        simp [zeroAt_apply]
      · have he : zeroAt K (.inl i) v ∘ Sum.inr = v ∘ Sum.inr := by ext; simp [zeroAt_apply]
        rw [he]
        exact hv.2
    · rintro ⟨⟨v, hv, he⟩, hw⟩
      refine ⟨Sum.elim v (w ∘ Sum.inr), ⟨hv, hw⟩, ?_⟩
      ext (a | b)
      · simpa [zeroAt_apply] using congrFun he a
      · simp [zeroAt_apply]
  rw [H, H', sumSpace_eq_iff]

theorem sumSpace_step_right_iff (i : β) :
    sumSpace X Y ⊓ LinearMap.ker (LinearMap.proj (.inr i)) =
      (sumSpace X' Y').map (zeroAt K (.inr i)) ↔
      X = X' ∧ Y ⊓ LinearMap.ker (LinearMap.proj i) = Y'.map (zeroAt K i) := by
  have H : sumSpace X Y ⊓ LinearMap.ker (LinearMap.proj (.inr i)) =
      sumSpace X (Y ⊓ LinearMap.ker (LinearMap.proj i)) := by
    ext w
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have H' : (sumSpace X' Y').map (zeroAt K (.inr i)) = sumSpace X' (Y'.map (zeroAt K i)) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, ⟨_, hv.2, ?_⟩⟩
      · have he : zeroAt K (.inr i) v ∘ Sum.inl = v ∘ Sum.inl := by ext; simp [zeroAt_apply]
        rw [he]
        exact hv.1
      · ext b
        simp [zeroAt_apply]
    · rintro ⟨hw, ⟨v, hv, he⟩⟩
      refine ⟨Sum.elim (w ∘ Sum.inl) v, ⟨hw, hv⟩, ?_⟩
      ext (a | b)
      · simp [zeroAt_apply]
      · simpa [zeroAt_apply] using congrFun he b
  rw [H, H', sumSpace_eq_iff]

variable [Fintype α] [Fintype β]

theorem eq_of_inl_eq {γ : Type} {f : (α ⊕ β → ℤ) → γ}
    (h : ∀ a i, f a = f (a + Pi.single (Sum.inr i) 1)) {a b : α ⊕ β → ℤ}
    (he : ∀ i, a (.inl i) = b (.inl i)) : f a = f b := by
  have aux {x y : α ⊕ β → ℤ} (hxy : x ≤ y) (hx : ∀ i, x (.inl i) = y (.inl i)) :
      f x = f y := by
    apply induction_of_le (P := fun z => f x = f z) hxy rfl
    rintro z (i | j) h₁ h₂ hz
    · have h₃ : z (.inl i) + 1 ≤ y (.inl i) := by simpa using h₂ (.inl i)
      rw [← hx] at h₃
      exact (not_lt_of_ge (h₁ (.inl i)) (by omega : z (.inl i) < x (.inl i))).elim
    · exact hz.trans (h z j)
  exact (aux (x := a ⊓ b) inf_le_left (by simp [he])).symm.trans
    (aux inf_le_right (by simp [he]))

end B0181
