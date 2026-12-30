module

public import B0193.Arithmetic.AxisPrimes
public import B0193.Arithmetic.AxisThreshold
public import B0193.Arithmetic.ReductionIndex

public section

open scoped Pointwise

namespace B0193

theorem rectangular_primes : Statements.RectangularPrimes := by
  intro p hp K Ω _ _ _ _ _ q cq sq P _ b G J hi m n hn f E v s
  let D := Multiplicative (ZMod (p ^ m))
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨ct, st, _⟩ := plane_reduction p m
  have hd (y : D) : y ^ (p ^ m) = 1 := by
    rw [← ofAdd_toAdd y, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have hu : (axisHom p D n).range ≤ (P.inertia G).map f := by
    refine axis_threshold p D m b hd _ ?_ n hn
    intro x
    obtain ⟨y, g, hg, he⟩ := hi x
    exact ⟨.ofAdd (PadicInt.toZModPow m y.toAdd), g, hg, congrArg (planeReduction p m) he⟩
  have hj : (axisHom p D n).range ≤ (MulAction.stabilizer G P).map f :=
    hu.trans (Subgroup.map_mono P.inertia_le_stabilizer)
  obtain ⟨hf, _, hs, _⟩ := axis_primes p K Ω D f (ct.comp cq) (st.comp sq) n P hj
  have he : J.map (planeReduction p m) = (MulAction.stabilizer G P).map f :=
    Subgroup.map_map _ _ _
  have hr := reduction_index p J m
  dsimp only at hr
  rw [he] at hr
  refine ⟨hu, ?_⟩
  rw [show s = _ from hs]
  exact ⟨Nat.pos_of_ne_zero hf.index_ne_zero, hr⟩

end B0193
