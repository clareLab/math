module

public import B0193.Statements.Main

public section

namespace B0193

variable {p : ℕ} [Fact p.Prime] {Y ι : Type} [AddCommGroup Y] [Module (PadicInt p) Y]

theorem closed_relations [Finite ι] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [CompactSpace Y] [T2Space Y] [ContinuousSMul (PadicInt p) Y]
    (c : Module.End (PadicInt p) Y) (y : ι → Y) (hc : Continuous c) :
    IsClosed (relations c y : Set Y) := by
  let V := Submodule.span (PadicInt p) (Set.range y)
  have hv : V.FG := Submodule.fg_span (Set.finite_range y)
  let : CompactSpace V := isCompact_iff_compactSpace.mp (Submodule.isCompact_of_fg hv)
  let F : Y × V → Y := fun z => c z.1 - z.1 + z.2.val
  have heq : (relations c y : Set Y) = Set.range F := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨u, rfl⟩, v, hv', rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(u, ⟨v, hv'⟩), rfl⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, ⟨u, rfl⟩, v, v.property, rfl⟩
  rw [heq]
  exact (isCompact_range (show Continuous F by unfold F; fun_prop)).isClosed

theorem relations_mkQ_pow (c : Module.End (PadicInt p) Y) (y : ι → Y) (n : ℕ) (x : Y) :
    (relations c y).mkQ ((c ^ n) x) = (relations c y).mkQ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine Eq.trans ?_ ih
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left ⟨(c ^ n) x, rfl⟩)

end B0193
