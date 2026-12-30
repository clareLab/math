module

public import B0193.Arithmetic.RectangularValuations
public import B0193.Arithmetic.AxisTraceOrders

public section

open scoped Pointwise

namespace B0193

theorem rectangular_trace_orders : Statements.RectangularTraceOrders := by
  intro p hp K Ω ι _ _ _ _ _ _ _ q cq sq P x G hP hx hQ b m n hn f τ r β
  let D := Multiplicative (ZMod (p ^ m))
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨ct, st, _⟩ := plane_reduction p m
  have hi (i : ι) : (axisHom p D n).range ≤ ((P i).inertia G).map f := by
    let : (P i).IsMaximal := hP i
    have hu : (x i).1.toAdd.valuation ≤ b :=
      Finset.le_sup (f := fun i => (x i).1.toAdd.valuation) (Finset.mem_univ i)
    exact (rectangular_valuations p K Ω q cq sq (P i) (x i) (hx i).1 (hx i).2 m n
      (le_trans (Nat.add_le_add_left hu m) hn)).1
  refine axis_trace_orders p K Ω D f (ct.comp cq) (st.comp sq) n ?_ ?_ τ r
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨g, hg, he⟩ := (hx i).1
    refine ⟨g, ⟨P i, hP i, Ideal.mem_inertia.mp hg⟩, ?_⟩
    intro hz
    apply (hx i).2
    rw [← he]
    exact congrArg (fun z : Multiplicative (PadicInt p) × D => z.1.toAdd) hz
  · intro Q hM hne
    have hu : (Q.inertia G).map q ≠ ⊥ := by
      intro he
      apply hne
      rw [show (Q.inertia G).map f = ((Q.inertia G).map q).map (planeReduction p m)
        from (Subgroup.map_map _ _ _).symm, he, Subgroup.map_bot]
    obtain ⟨i, he⟩ := hQ Q hM hu
    let : (P i).IsMaximal := hP i
    obtain ⟨g, _, hg⟩ := (contraction_conjugacy K Ω (P i) Q).mp he
    rw [hg]
    apply (hi i).trans
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    change f (g * u * g⁻¹) = f u
    rw [map_mul, map_mul, map_inv, mul_comm (f g), mul_assoc, mul_inv_cancel, mul_one]

end B0193
