module

public import B0193.Arithmetic.PrimaryNormKernel
public import B0193.Arithmetic.AxisNormGrowth

public section

namespace B0193

theorem axis_norm_kernel : Statements.AxisNormKernel := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq n hi j hj E L J V
  obtain ⟨h, fe, fl, _⟩ := axis_norm_growth p K Ω D q cq n hi j hj
  obtain ⟨P, hm, hI⟩ := hi
  have he : E.fixingSubgroup = axisSubgroup q n := (axis_fixed_field p K Ω D q cq n).1
  have hl : L.fixingSubgroup = axisSubgroup q j := (axis_fixed_field p K Ω D q cq j).1
  have u : q.ker ≤ L.fixingSubgroup := by
    rw [hl]
    intro x hx
    exact ⟨1, (map_one _).trans (MonoidHom.mem_ker.mp hx).symm⟩
  have ht (z : L.fixingSubgroup) : ∃ x : q.ker, ∃ t : L.fixingSubgroup,
      t.val ∈ ordinaryRelations K Ω ∧ z = Subgroup.inclusion u x * t := by
    have hz : z.val ∈ E.fixingSubgroup := IntermediateField.fixingSubgroup_le h z.property
    rw [he] at hz
    obtain ⟨t, hP, et⟩ := hI (show q z.val ∈ (axisHom p D n).range from hz)
    have htz : t ∈ L.fixingSubgroup := by
      rw [hl]
      change q t ∈ (axisHom p D j).range
      rw [et]
      exact show z.val ∈ axisSubgroup q j from hl ▸ z.property
    have hx : z.val * t⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, et, mul_inv_cancel]
    refine ⟨⟨_, hx⟩, ⟨t, htz⟩, .inl ⟨P, hm, Ideal.mem_inertia.mp hP⟩, ?_⟩
    exact Subtype.ext (inv_mul_cancel_right z.val t).symm
  have e := primary_norm_kernel p K Ω E L h q.ker u ht
  rw [he, hl] at e
  exact ⟨e.1, h, fe, fl, e.2⟩

end B0193
