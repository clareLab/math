module

public import B0178.Representation.PrismDirections

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l}

namespace IsPrismAssignment

theorem main_transversal (ht : IsPrismAssignment l t) (hx : prismPlane x = none)
    (hy : OnPencil .Y y) (hz : OnPencil .Z z)
    (he : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  rw [prismColumn_Y t hy, prismColumn_Z t hz] at he
  rcases mem_X_cases hx with rfl | hx
  · simp [prismColumn, detThree_eq] at he
  · rw [prismColumn_X t hx] at he
    simp [detThree_eq] at he
    have h : prismValue x t = prismValue z t - prismValue y t := by
      linear_combination -he
    obtain ⟨D, ha, hb, hc⟩ := ht.transversal hx hy hz h
    exact collinear_of_mem D ha hb hc

theorem main_direction (ht : IsPrismAssignment l t) (hx : prismPlane x = none)
    (hy : prismPlane y = some none) (hz : prismPlane z = some none) (hyz : y ≠ z)
    (he : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  have h₁ : prismColumn t y 2 = 1 := by simp [prismColumn_last, hy]
  have h₂ : prismColumn t z 2 = 1 := by simp [prismColumn_last, hz]
  rcases prismPlane_main_iff.mp hy with hy | hy <;>
    rcases prismPlane_main_iff.mp hz with hz | hz
  · apply ht.direction_unique (w := P) hx rfl h₁ h₂ _
      (collinear_of_mem .Y trivial hy.1 hz.1) he
    rw [prismColumn_Y t hy, prismColumn_Y t hz]
    exact fun h => ht.distinct_horizontal (Or.inl ⟨hy, hz⟩) hyz (congrFun h 0)
  · exact ht.main_transversal hx hy hz he
  · have hh := ht.main_transversal hx hz hy (by rw [detThree_swap_right, he, neg_zero])
    exact hh.swap.cycle
  · apply ht.direction_unique (w := P) hx rfl h₁ h₂ _
      (collinear_of_mem .Z trivial hy.1 hz.1) he
    rw [prismColumn_Z t hy, prismColumn_Z t hz]
    exact fun h => ht.distinct_horizontal (Or.inr ⟨hy, hz⟩) hyz (congrFun h 0)

theorem main_two_Y (ht : IsPrismAssignment l t) (hx : OnPencil .Y x)
    (hy : OnPencil .Y y) (hz : OnPencil .Z z) (hne : x ≠ y) :
    detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) ≠ 0 := by
  rw [prismColumn_Y t hx, prismColumn_Y t hy, prismColumn_Z t hz]
  simp [detThree_eq]
  intro he
  exact ht.distinct_horizontal (Or.inl ⟨hx, hy⟩) hne (by linear_combination -he)

theorem main_two_Z (ht : IsPrismAssignment l t) (hx : OnPencil .Z x)
    (hy : OnPencil .Z y) (hz : OnPencil .Y z) (hne : x ≠ y) :
    detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) ≠ 0 := by
  rw [prismColumn_Z t hx, prismColumn_Z t hy, prismColumn_Y t hz]
  simp [detThree_eq]
  intro he
  exact ht.distinct_horizontal (Or.inr ⟨hx, hy⟩) hne (by linear_combination he)

theorem main_affine (ht : IsPrismAssignment l t) (hx : prismPlane x = some none)
    (hy : prismPlane y = some none) (hz : prismPlane z = some none)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  have he' := detThree_cycle_zero _ _ _ he
  have he'' := detThree_cycle_zero _ _ _ he'
  rcases prismPlane_main_iff.mp hx with hx | hx <;>
    rcases prismPlane_main_iff.mp hy with hy | hy <;>
    rcases prismPlane_main_iff.mp hz with hz | hz
  · exact collinear_of_mem .Y hx.1 hy.1 hz.1
  · exact (ht.main_two_Y hx hy hz hxy he).elim
  · exact (ht.main_two_Y hz hx hy hxz.symm he'').elim
  · exact (ht.main_two_Z hy hz hx hyz he').elim
  · exact (ht.main_two_Y hy hz hx hyz he').elim
  · exact (ht.main_two_Z hz hx hy hxz.symm he'').elim
  · exact (ht.main_two_Z hx hy hz hxy he).elim
  · exact collinear_of_mem .Z hx.1 hy.1 hz.1

end IsPrismAssignment

end B0178
