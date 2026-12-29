module

public import B0178.Representation.Translation

@[expose] public section

namespace B0178

variable {α ι K : Type} [Field K] {f : α → Option ι} {v : α → Fin 3 → K}

def InPlane (f : α → Option ι) (i : ι) (x : α) : Prop := f x = none ∨ f x = some i

def AreCollinear (L : Set (Set α)) (x y z : α) : Prop :=
  ∃ D ∈ L, x ∈ D ∧ y ∈ D ∧ z ∈ D

theorem AreCollinear.swap {L : Set (Set α)} {x y z : α} (h : AreCollinear L x y z) :
    AreCollinear L y x z := by
  obtain ⟨D, hD, hx, hy, hz⟩ := h
  exact ⟨D, hD, hy, hx, hz⟩

theorem AreCollinear.cycle {L : Set (Set α)} {x y z : α} (h : AreCollinear L x y z) :
    AreCollinear L y z x := by
  obtain ⟨D, hD, hx, hy, hz⟩ := h
  exact ⟨D, hD, hy, hz, hx⟩

theorem exists_detThree_ne_zero_of_plane {L : Set (Set α)} (hL : IsPartialLinearSpace L)
    {i : ι} (hframe : ∃ a b c, InPlane f i a ∧ InPlane f i b ∧ InPlane f i c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ AreCollinear L a b c)
    (h : ∀ x y z, InPlane f i x → InPlane f i y → InPlane f i z → x ≠ y → x ≠ z → y ≠ z →
      detThree (v x) (v y) (v z) = 0 → AreCollinear L x y z)
    {x y : α} (hx : InPlane f i x) (hy : InPlane f i y) (hne : x ≠ y) :
    ∃ w, detThree w (v x) (v y) ≠ 0 := by
  by_contra! hall
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hn⟩ := hframe
  have hex : ∃ z, InPlane f i z ∧ z ≠ x ∧ z ≠ y := by
    by_cases h₁ : a ≠ x ∧ a ≠ y
    · exact ⟨a, ha, h₁⟩
    by_cases h₂ : b ≠ x ∧ b ≠ y
    · exact ⟨b, hb, h₂⟩
    exact ⟨c, hc, by grind⟩
  obtain ⟨z, hz, hzx, hzy⟩ := hex
  obtain ⟨D, hD, -, hDx, hDy⟩ := h z x y hz hx hy hzx hzy hne (hall _)
  have hsub (u : α) (hu : InPlane f i u) : u ∈ D := by
    by_cases hu₁ : u = x
    · exact hu₁.symm ▸ hDx
    by_cases hu₂ : u = y
    · exact hu₂.symm ▸ hDy
    obtain ⟨D', hD', hu', hx', hy'⟩ := h u x y hu hx hy hu₁ hu₂ hne (hall _)
    rwa [hL D hD D' hD' x y hne hDx hDy hx' hy']
  exact hn ⟨D, hD, hsub _ ha, hsub _ hb, hsub _ hc⟩

theorem translate_zero (f : α → Option ι) (v : α → Fin 3 → K) (x : α) :
    translate f v 0 x = v x := by
  cases h : f x <;> simp [translate, h]

theorem translate_update [DecidableEq ι] (d : ι → Fin 3 → K) {x : α} {i : ι}
    (hx : f x = some i) (w : Fin 3 → K) :
    translate f v (Function.update d i (w - v x)) x = w := by
  simp [translate, hx]

theorem translate_update_ne [DecidableEq ι] (d : ι → Fin 3 → K) {x : α} {i : ι}
    (hx : f x ≠ some i) (w : Fin 3 → K) :
    translate f v (Function.update d i w) x = translate f v d x := by
  cases h : f x with
  | none => simp [translate, h]
  | some j =>
    have hn : j ≠ i := fun he => hx (he ▸ h)
    simp [translate, h, hn]

theorem exists_detThree_ne_zero_translate [Nonempty ι]
    (hp : ∀ i x y, InPlane f i x → InPlane f i y → x ≠ y → ∃ w, detThree w (v x) (v y) ≠ 0)
    {x y : α} (hne : x ≠ y) :
    ∃ d w, detThree w (translate f v d x) (translate f v d y) ≠ 0 := by
  classical
  by_cases h : ∃ i, InPlane f i x ∧ InPlane f i y
  · obtain ⟨i, hx, hy⟩ := h
    obtain ⟨w, hw⟩ := hp i x y hx hy hne
    exact ⟨0, w, by simpa [translate_zero] using hw⟩
  obtain ⟨i, j, hx, hy, hij⟩ : ∃ i j, f x = some i ∧ f y = some j ∧ i ≠ j := by
    obtain ⟨k⟩ := ‹Nonempty ι›
    cases hx : f x with
    | none =>
      cases hy : f y with
      | none => exact (h ⟨k, Or.inl hx, Or.inl hy⟩).elim
      | some j => exact (h ⟨j, Or.inl hx, Or.inr hy⟩).elim
    | some i =>
      cases hy : f y with
      | none => exact (h ⟨i, Or.inr hx, Or.inl hy⟩).elim
      | some j => exact ⟨i, j, rfl, rfl, fun he => h ⟨j, Or.inr (he ▸ hx), Or.inr hy⟩⟩
  let d := Function.update (0 : ι → Fin 3 → K) i (![0, 1, 0] - v x)
  refine ⟨Function.update d j (![0, 0, 1] - v y), ![1, 0, 0], ?_⟩
  rw [translate_update d hy, translate_update_ne d (by simp [hx, hij] : f x ≠ some j)]
  unfold d
  rw [translate_update _ hx]
  simp [detThree_eq]

theorem same_plane_of_detThree_eq_zero [Nonempty ι]
    (hp : ∀ i x y, InPlane f i x → InPlane f i y → x ≠ y → ∃ w, detThree w (v x) (v y) ≠ 0)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ d, detThree (translate f v d x) (translate f v d y) (translate f v d z) = 0) :
    ∃ i, InPlane f i x ∧ InPlane f i y ∧ InPlane f i z := by
  classical
  have hh {a b c : α} (hbc : b ≠ c)
      (he : ∀ d, detThree (translate f v d a) (translate f v d b) (translate f v d c) = 0)
      (i : ι) (ha : f a = some i) : f b = some i ∨ f c = some i := by
    by_contra! hn
    obtain ⟨d, w, hw⟩ := exists_detThree_ne_zero_translate hp hbc
    have he' := he (Function.update d i (w - v a))
    rw [translate_update d ha, translate_update_ne d hn.1, translate_update_ne d hn.2] at he'
    exact hw he'
  have h₁ := hh hyz h
  have h₂ := hh (a := y) hxz fun d => by rw [detThree_swap, h, neg_zero]
  have h₃ := hh (a := z) hxy fun d => by rw [detThree_cycle, h]
  obtain ⟨k⟩ := ‹Nonempty ι›
  unfold InPlane
  cases hx : f x <;> cases hy : f y <;> cases hz : f z <;> grind

end B0178
