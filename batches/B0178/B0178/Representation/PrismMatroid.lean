module

public import B0178.Representation.PrismMainPlane
public import B0178.Representation.MultiplicationPlane

@[expose] public section

namespace B0178

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l}

namespace IsPrismAssignment

theorem one_direction (ht : IsPrismAssignment l t) (i : PrismPlane N l)
    (hx : prismPlane x = none) (hy : prismPlane y = some i) (hz : prismPlane z = some i)
    (hyz : y ≠ z)
    (he : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  rcases i with _ | ⟨q, k⟩
  · exact ht.main_direction hx hy hz hyz he
  · exact ht.gate_direction q k hx hy hz hyz he

theorem collinear_of_detThree_eq_zero (ht : IsPrismAssignment l t) (i : PrismPlane N l)
    (hx : InPlane prismPlane i x) (hy : InPlane prismPlane i y) (hz : InPlane prismPlane i z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  have he' := detThree_cycle_zero _ _ _ he
  have he'' := detThree_cycle_zero _ _ _ he'
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact collinear_of_mem .X (prismPlane_none_iff.mp hx) (prismPlane_none_iff.mp hy)
      (prismPlane_none_iff.mp hz)
  · exact (ht.two_directions hx hy hxy (by simp [prismColumn_last, hz]) he).elim
  · exact (ht.two_directions hz hx hxz.symm (by simp [prismColumn_last, hy]) he'').elim
  · exact ht.one_direction i hx hy hz hyz he
  · exact (ht.two_directions hy hz hyz (by simp [prismColumn_last, hx]) he').elim
  · exact (ht.one_direction i hy hz hx hxz.symm he').cycle.cycle
  · exact (ht.one_direction i hz hx hy hxy he'').cycle
  · rcases i with _ | ⟨q, k⟩
    · exact ht.main_affine hx hy hz hxy hxz hyz he
    · exact ht.gate_affine q k hx hy hz hxy hyz he

theorem ringChar_mem_linearCharacteristicSet [Infinite K] (ht : IsPrismAssignment l t) :
    ringChar K ∈ linearCharacteristicSet (prismMatroid N l) :=
  ringChar_mem_linearCharacteristicSet_of_planes (isPartialLinearSpace_prismLines N l)
    prismPlane (prismColumn t) (prismColumn_last t) prismPlane_frame
    (fun _ _ _ _ _ _ h => ht.collinear h) (fun i _ _ _ => ht.collinear_of_detThree_eq_zero i)

end IsPrismAssignment

end B0178
