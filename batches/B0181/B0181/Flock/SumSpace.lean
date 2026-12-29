module

public import B0181.Flock.NormalizedMatrix
public import B0181.Representation.AlgebraicDirectSum

@[expose] public section

open B0178

namespace B0181

variable {α β K : Type} [Field K]

def sumSpace (X : Submodule K (α → K)) (Y : Submodule K (β → K)) :
    Submodule K (α ⊕ β → K) where
  carrier := {w | w ∘ Sum.inl ∈ X ∧ w ∘ Sum.inr ∈ Y}
  zero_mem' := ⟨X.zero_mem, Y.zero_mem⟩
  add_mem' := fun hx hy => ⟨X.add_mem hx.1 hy.1, Y.add_mem hx.2 hy.2⟩
  smul_mem' := fun c _ hx => ⟨X.smul_mem c hx.1, Y.smul_mem c hx.2⟩

def leftSpace (W : Submodule K (α ⊕ β → K)) : Submodule K (α → K) :=
  W.map (LinearMap.funLeft K K Sum.inl)

def rightSpace (W : Submodule K (α ⊕ β → K)) : Submodule K (β → K) :=
  W.map (LinearMap.funLeft K K Sum.inr)

theorem bijective_restrictTo_iff (W : Submodule K (α → K)) (B : Set α) :
    Function.Bijective (restrictTo W B) ↔
      (∀ w ∈ W, (∀ i ∈ B, w i = 0) → w = 0) ∧
      ∀ f : α → K, ∃ w ∈ W, ∀ i ∈ B, w i = f i := by
  classical
  rw [Function.Bijective, injective_iff_map_eq_zero]
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · intro w hw h
      exact congrArg Subtype.val (hi ⟨w, hw⟩ (funext fun i => h _ i.property))
    · intro f
      obtain ⟨w, hw⟩ := hs fun i => f i
      exact ⟨w, w.property, fun i h => congrFun hw ⟨i, h⟩⟩
  · rintro ⟨hi, hs⟩
    constructor
    · intro w h
      exact Subtype.ext (hi w w.property fun i hi => congrFun h ⟨i, hi⟩)
    · intro f
      obtain ⟨w, hw, h⟩ := hs fun i => if hi : i ∈ B then f ⟨i, hi⟩ else 0
      refine ⟨⟨w, hw⟩, funext fun i => ?_⟩
      exact (h i i.property).trans (dite_eq_left i.property)

theorem bijective_sumSpace_iff (X : Submodule K (α → K)) (Y : Submodule K (β → K))
    (B : Set (α ⊕ β)) :
    Function.Bijective (restrictTo (sumSpace X Y) B) ↔
      Function.Bijective (restrictTo X (Sum.inl ⁻¹' B)) ∧
        Function.Bijective (restrictTo Y (Sum.inr ⁻¹' B)) := by
  simp only [bijective_restrictTo_iff]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw h
      have H := hi (Sum.elim w 0) ⟨hw, Y.zero_mem⟩ (by
        rintro (a | b) hb
        · exact h a hb
        · rfl)
      exact funext fun i => congrFun H (.inl i)
    · intro f
      obtain ⟨w, hw, h⟩ := hs (Sum.elim f 0)
      exact ⟨_, hw.1, fun i hi => h (.inl i) hi⟩
    · intro w hw h
      have H := hi (Sum.elim 0 w) ⟨X.zero_mem, hw⟩ (by
        rintro (a | b) hb
        · rfl
        · exact h b hb)
      exact funext fun i => congrFun H (.inr i)
    · intro f
      obtain ⟨w, hw, h⟩ := hs (Sum.elim 0 f)
      exact ⟨_, hw.2, fun i hi => h (.inr i) hi⟩
  · rintro ⟨⟨hx, hx'⟩, hy, hy'⟩
    constructor
    · intro w hw h
      have h₁ := hx _ hw.1 (fun i hi => h (.inl i) hi)
      have h₂ := hy _ hw.2 (fun i hi => h (.inr i) hi)
      funext i
      cases i with
      | inl a => exact congrFun h₁ a
      | inr b => exact congrFun h₂ b
    · intro f
      obtain ⟨x, h₁, he⟩ := hx' (f ∘ Sum.inl)
      obtain ⟨y, h₂, hf⟩ := hy' (f ∘ Sum.inr)
      refine ⟨Sum.elim x y, ⟨h₁, h₂⟩, ?_⟩
      rintro (a | b) hi
      · exact he a hi
      · exact hf b hi

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Matroid α} {N : Matroid β} {W : Submodule K (α ⊕ β → K)}

theorem eq_sumSpace_of_isBase
    (h : ∀ B : Set (α ⊕ β), Function.Bijective (restrictTo W B) → (M.sum N).IsBase B) :
    W = sumSpace (leftSpace W) (rightSpace W) := by
  classical
  obtain ⟨S, hS⟩ := exists_bijective_restrictTo W
  let B := (Set.toFinite S).toFinset
  have hb : Function.Bijective (restrictTo W ↑B) := by
    rw [show (B : Set (α ⊕ β)) = S from Set.Finite.coe_toFinset _]
    exact hS
  have hN := (Matroid.sum_isBase_iff.mp (h _ hb)).2
  have hz (i : α) (hi : Sum.inl i ∈ B) (j : β) :
      normalizedRow hb (.inl i) (.inr j) = 0 := by
    by_cases hj : Sum.inr j ∈ B
    · rw [normalizedRow_apply hb _ hj, ite_eq_right (by simp)]
    by_contra hn
    have hc := (normalizedRow_ne_zero_iff hb hi hj).mp hn
    have hn' := (Matroid.sum_isBase_iff.mp (h _ hc)).2
    have he := hN.eq_of_subset_isBase hn' (by
      intro b h
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, h⟩))
    exact hj (show j ∈ Sum.inr ⁻¹' (B : Set (α ⊕ β)) by
      rw [he]
      exact Finset.mem_insert_self _ _)
  have hz' (i : β) (hi : Sum.inr i ∈ B) (j : α) :
      normalizedRow hb (.inr i) (.inl j) = 0 := by
    by_cases hj : Sum.inl j ∈ B
    · rw [normalizedRow_apply hb _ hj, ite_eq_right (by simp)]
    by_contra hn
    have hc := (normalizedRow_ne_zero_iff hb hi hj).mp hn
    have hm := (Matroid.sum_isBase_iff.mp (h _ hb)).1
    have hm' := (Matroid.sum_isBase_iff.mp (h _ hc)).1
    have he := hm.eq_of_subset_isBase hm' (by
      intro b h
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, h⟩))
    exact hj (show j ∈ Sum.inl ⁻¹' (B : Set (α ⊕ β)) by
      rw [he]
      exact Finset.mem_insert_self _ _)
  have cut {w : α ⊕ β → K} (hw : w ∈ W) : Sum.elim (w ∘ Sum.inl) 0 ∈ W := by
    let x := ∑ i ∈ B, Sum.elim (w ∘ Sum.inl) (0 : β → K) i • normalizedRow hb i
    have hx : x ∈ W := W.sum_mem fun i _ => W.smul_mem _ (normalizedRow_mem hb i)
    have h₀ (j : β) : x (.inr j) = 0 := by
      rw [show x = ∑ i ∈ B, Sum.elim (w ∘ Sum.inl) (0 : β → K) i • normalizedRow hb i from
        rfl, Finset.sum_apply]
      apply Finset.sum_eq_zero
      rintro (i | i) hi
      · simp [hz i hi]
      · simp
    have hw' : x ∘ Sum.inl = w ∘ Sum.inl := by
      funext j
      change x (.inl j) = w (.inl j)
      have he := congrFun (sum_smul_normalizedRow hb hw) (.inl j)
      unfold x
      rw [Finset.sum_apply] at he ⊢
      refine Eq.trans (Finset.sum_congr rfl ?_) he
      rintro (i | i) hi
      · rfl
      · simp [hz' i hi]
    suffices he : x = Sum.elim (w ∘ Sum.inl) 0 from he ▸ hx
    ext (i | j)
    · exact congrFun hw' i
    · exact h₀ j
  apply le_antisymm
  · exact fun w hw => ⟨⟨w, hw, rfl⟩, ⟨w, hw, rfl⟩⟩
  · rintro w ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
    have H : w = Sum.elim (x ∘ Sum.inl) 0 + (y - Sum.elim (y ∘ Sum.inl) 0) := by
      ext (a | b)
      · simpa using! (congrFun hx' a).symm
      · simpa using! (congrFun hy' b).symm
    rw [H]
    exact W.add_mem (cut hx) (W.sub_mem hy (cut hy))

end B0181
