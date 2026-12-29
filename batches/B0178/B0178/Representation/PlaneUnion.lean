module

public import B0178.Representation.Planes

@[expose] public section

namespace B0178

variable {α ι K : Type} [Field K] [Finite α] [Nonempty ι] [Infinite K]

theorem ringChar_mem_linearCharacteristicSet_of_planes {L : Set (Set α)}
    (hL : IsPartialLinearSpace L) (f : α → Option ι) (v : α → Fin 3 → K)
    (hv : ∀ x, v x 2 = if (f x).isSome then 1 else 0)
    (hframe : ∀ i, ∃ a b c, InPlane f i a ∧ InPlane f i b ∧ InPlane f i c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ AreCollinear L a b c)
    (hl : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → AreCollinear L x y z →
      detThree (v x) (v y) (v z) = 0 ∧ ∃ i, InPlane f i x ∧ InPlane f i y ∧ InPlane f i z)
    (hr : ∀ i x y z, InPlane f i x → InPlane f i y → InPlane f i z → x ≠ y → x ≠ z → y ≠ z →
      detThree (v x) (v y) (v z) = 0 → AreCollinear L x y z) :
    ringChar K ∈ linearCharacteristicSet (matroidOfLines L hL) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a, b, c, -, -, -, hab, hac, hbc, hn⟩ := hframe i
  have ht : ∃ T : Set α, T.ncard = 3 ∧ ∀ D ∈ L, ¬ T ⊆ D := by
    refine ⟨{a, b, c}, Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩, ?_⟩
    exact fun D hD h => hn ⟨D, hD, h (by simp), h (by simp), h (by simp)⟩
  obtain ⟨d, hd⟩ := exists_translation f v
  apply ringChar_mem_linearCharacteristicSet_matroidOfLines ht (translate f v d)
  intro x y z hxy hxz hyz
  constructor
  · intro h
    have hh := hd x y z h
    obtain ⟨j, hx, hy, hz⟩ := same_plane_of_detThree_eq_zero (fun k _ _ hu hw hne =>
      exists_detThree_ne_zero_of_plane hL (hframe k) (hr k) hu hw hne) hxy hxz hyz hh
    exact hr j x y z hx hy hz hxy hxz hyz (by simpa only [translate_zero] using hh 0)
  · intro h
    obtain ⟨h₁, j, hx, hy, hz⟩ := hl x y z hxy hxz hyz h
    change detThree _ _ _ = 0
    rw [translate_of_mem d hv hx, translate_of_mem d hv hy, translate_of_mem d hv hz,
      detThree_translation, h₁, mul_zero]

end B0178
