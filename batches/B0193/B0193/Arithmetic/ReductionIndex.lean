module

public import B0193.Arithmetic.PlaneReduction

public section

namespace B0193

theorem reduction_index : Statements.ReductionIndex := by
  intro p hp J m U
  let D := Multiplicative (ZMod (p ^ m))
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨_, hs, hk⟩ := plane_reduction p m
  refine ⟨J.index_map_dvd hs, ?_⟩
  intro l hl
  have hv (r : ℕ) (hr : l ≤ r) (y : PadicInt p) :
      (1, Multiplicative.ofAdd ((p : PadicInt p) ^ r * y)) ∈ J := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add, mul_assoc]
    exact hl _
  constructor
  · intro hm
    apply J.index_map_eq hs
    rintro ⟨x, y⟩ hx
    obtain ⟨hx, z, hz⟩ := (hk (x, y)).mp hx
    change x = 1 at hx
    change y.toAdd = _ at hz
    rw [hx, ← ofAdd_toAdd y, hz]
    exact hv m hm z
  · intro hm
    have hu := hv (m - 1) (Nat.le_sub_one_of_lt hm) 1
    rw [mul_one] at hu
    refine ⟨_, hu, Prod.ext rfl ?_⟩
    change Multiplicative.ofAdd (PadicInt.toZModPow m ((p : PadicInt p) ^ (m - 1))) = _
    rw [map_pow, map_natCast]

end B0193
