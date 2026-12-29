module

public import B0178.Representation.PrismDirections

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l}

theorem gate_direction_of_lt (q : PrismParam N) (k : Fin (chainKinds l).length)
    (i j : Fin 5) (h : i < j) : ∃ w, prismPlane w = none ∧
      AreCollinear (prismLines N l) w (gate q k i) (gate q k j) := by
  fin_cases i <;> fin_cases j <;> try exact (absurd h (by decide))
  · exact ⟨A, rfl, collinear_of_mem (.gateU q k) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨A, rfl, collinear_of_mem (.gateU q k) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨P, rfl, collinear_of_mem (.gateV q k) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨P, rfl, collinear_of_mem (.gateV q k) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨A, rfl, collinear_of_mem (.gateU q k) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨X1, rfl, collinear_of_mem (.gate1 q k) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨chainIn₂ q k, prismPlane_none_iff.mpr (isLinePoint_chainIn₂ q k).mem_X,
      collinear_of_mem (.gateY q k) (by simp [PrismLine.Mem])
        (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨chainIn₁ q k, prismPlane_none_iff.mpr (isLinePoint_chainIn₁ q k).mem_X,
      collinear_of_mem (.gateX q k) (by simp [PrismLine.Mem])
        (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨chainOut q k, prismPlane_none_iff.mpr (isLinePoint_chainOut q k).mem_X,
      collinear_of_mem (.gateZ q k) (by simp [PrismLine.Mem])
        (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩
  · exact ⟨P, rfl, collinear_of_mem (.gateV q k) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])⟩

namespace IsPrismAssignment

theorem gate_injective (ht : IsPrismAssignment l t) (q : PrismParam N)
    (k : Fin (chainKinds l).length) :
    Function.Injective (fun i => prismColumn t (gate q k i)) := by
  obtain ⟨ha, ha', hb, hb', -⟩ := ht.chain_values q k
  intro i j h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have ha₀ : (prismValue (chainIn₁ q k) t)⁻¹ ≠ 0 := inv_ne_zero ha
  have ha₁ : (prismValue (chainIn₁ q k) t)⁻¹ ≠ 1 := by simpa
  fin_cases i <;> fin_cases j <;>
    simp [prismColumn] at h₀ h₁ ⊢ <;> grind

theorem gate_pair (ht : IsPrismAssignment l t) (q : PrismParam N)
    (k : Fin (chainKinds l).length) (hy : prismPlane y = some (some (q, k)))
    (hz : prismPlane z = some (some (q, k))) (hne : y ≠ z) :
    prismColumn t y ≠ prismColumn t z ∧ ∃ w, prismPlane w = none ∧
      AreCollinear (prismLines N l) w y z := by
  obtain ⟨i, rfl⟩ := (prismPlane_gate_iff q k).mp hy
  obtain ⟨j, rfl⟩ := (prismPlane_gate_iff q k).mp hz
  have hij : i ≠ j := fun h => hne (h ▸ rfl)
  refine ⟨(ht.gate_injective q k).ne hij, ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact gate_direction_of_lt q k i j h
  · obtain ⟨w, hw, hc⟩ := gate_direction_of_lt q k j i h
    exact ⟨w, hw, hc.swap.cycle⟩

theorem gate_direction (ht : IsPrismAssignment l t) (q : PrismParam N)
    (k : Fin (chainKinds l).length) (hx : prismPlane x = none)
    (hy : prismPlane y = some (some (q, k))) (hz : prismPlane z = some (some (q, k)))
    (hyz : y ≠ z)
    (he : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  obtain ⟨hne, w, hw, hc⟩ := ht.gate_pair q k hy hz hyz
  exact ht.direction_unique hx hw (by simp [prismColumn_last, hy])
    (by simp [prismColumn_last, hz]) hne hc he

theorem gate_affine (ht : IsPrismAssignment l t) (q : PrismParam N)
    (k : Fin (chainKinds l).length) (hx : prismPlane x = some (some (q, k)))
    (hy : prismPlane y = some (some (q, k))) (hz : prismPlane z = some (some (q, k)))
    (hxy : x ≠ y) (hyz : y ≠ z)
    (he : detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0) :
    AreCollinear (prismLines N l) x y z := by
  obtain ⟨hne, w, hw, hc⟩ := ht.gate_pair q k hy hz hyz
  have hw' : w ≠ y := by rintro rfl; simp [hw] at hy
  have h := detThree_of_common_pair (by simp [prismColumn_last, hy])
    (by simp [prismColumn_last, hz]) hne he (ht.collinear hc).1
  exact collinear_of_direction hw' hc (ht.gate_direction q k hw hx hy hxy
    (detThree_cycle_zero _ _ _ (detThree_cycle_zero _ _ _ h)))

end IsPrismAssignment

end B0178
