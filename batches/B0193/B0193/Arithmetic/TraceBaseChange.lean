module

public import B0193.Arithmetic.OrdinaryBaseChange

public section

namespace B0193

theorem trace_base_change : Statements.TraceBaseChange := by
  intro p hp r K Ω _ _ _ _ _ E H hH f α β h
  obtain ⟨e, _, _, he⟩ := ordinary_base_change p K Ω E H hH
  let J := H.comap f
  let u : J ≃ H :=
    { toFun := fun x => ⟨f x.val, x.property⟩
      invFun := fun y => ⟨E.fixingSubgroupEquiv (Subgroup.inclusion hH y), y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hf : Function.Injective f :=
    Subtype.val_injective.comp E.fixingSubgroupEquiv.symm.injective
  have hi (i : ℕ) (g : Ω ≃ₐ[E] Ω) : f (α^[i] g) = β^[i] (f g) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]
  let j := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : unramifiedModule E Ω p J)
  let k := fun x : H => (Additive.ofMul (QuotientGroup.mk x) : unramifiedModule K Ω p H)
  have et (y : ℕ → J) :
      e (∑ i ∈ Finset.range r, j (y i)) = ∑ i ∈ Finset.range r, k (u (y i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => he (y i)
  refine ⟨QuotientAddGroup.congr _ _ e ?_⟩
  unfold traceImage
  rw [AddMonoidHom.map_closure]
  apply congrArg AddSubgroup.closure
  ext z
  constructor
  · rintro ⟨_, ⟨x, y, hy, rfl⟩, rfl⟩
    refine ⟨u x, fun i => u (y i), fun i => ?_, et y⟩
    exact (congrArg f (hy i)).trans (hi i x.val)
  · rintro ⟨x, y, hy, rfl⟩
    let w := fun i => u.symm (y i)
    refine ⟨∑ i ∈ Finset.range r, j (w i), ⟨u.symm x, w, fun i => hf ?_, rfl⟩, et w⟩
    exact (hy i).trans (hi i (u.symm x).val).symm

end B0193
