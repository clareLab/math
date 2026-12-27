module

public import B0145.FourFactors.Lift
public import B0017.EightSubgroups

@[expose] public section

namespace B0145.FourFactors

open Statements B0017.Statements

def appendEquiv (E : Type) [AddCommGroup E] : (Cube × E) × Fin 4 ≃+ Cube4 × E where
  toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.2), x.1.2)
  invFun y := (((y.1.1, y.1.2.1, y.1.2.2.1), y.2), y.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem eight_not_mem_closedCone (E : Type) [AddCommGroup E] [Finite E] (exp : ∀ t : E, t + t = 0) :
    ∃ H : Fin 8 → AddSubgroup (Cube4 × E), logIndex 2 H ∉ closedCone IsRankFunction := by
  obtain ⟨H, hH⟩ := (B0017.Z4Cube.seven_mixed_eight_not exp).2
  refine ⟨fun i => (B0017.Z4Cube.padded (Fin 4) H i).map (appendEquiv E).toAddMonoidHom, ?_⟩
  rw [logIndex_map, B0017.Z4Cube.logIndex_padded]
  exact hH

end B0145.FourFactors
