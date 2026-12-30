module

public import B0193.Algebra.AbelianProPMap

public section

namespace B0193

theorem ordinary_trace (p r : ℕ) [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] (α : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)) (cα : Continuous α)
    (hα : Set.MapsTo α (ordinaryRelations K Ω) (ordinaryRelations K Ω))
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (hH : ∀ x : H, α x.val ∈ H) :
    let Y := unramifiedModule K Ω p H
    let j := fun x : H => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∃ P : Y →+ Y, Continuous P ∧ ∀ x : H, ∃ y : ℕ → H,
      (∀ i, (y i).val = α^[i] x.val) ∧ P (j x) = ∑ i ∈ Finset.range r, j (y i) := by
  intro Y j
  let β : H →* H := (α.comp H.subtype).codRestrict H hH
  let S := H.subtype ⁻¹' ordinaryRelations K Ω
  have cb : Continuous β := (cα.comp continuous_subtype_val).subtype_mk _
  obtain ⟨f, ⟨cf, hf⟩, _⟩ :=
    (abelian_pro_p_map p H H S S β cb (fun _ hx => hα hx)).2
  let F : AddMonoid.End Y := f.toAdditive
  have cF : Continuous F := cf
  have hF (x : H) : F (j x) = j (β x) := congrArg Additive.ofMul (hf x)
  have cp (i : ℕ) : Continuous (F ^ i : AddMonoid.End Y) := by
    induction i with
    | zero => exact continuous_id
    | succ i ih =>
      rw [pow_succ']
      exact cF.comp ih
  let P : Y →+ Y :=
    { toFun := fun z => ∑ i ∈ Finset.range r, (F ^ i) z
      map_zero' := by simp
      map_add' := by intros; simp only [map_add, Finset.sum_add_distrib] }
  refine ⟨P, continuous_finsetSum (Finset.range r) fun i _ => cp i, fun x => ?_⟩
  · refine ⟨fun i => β^[i] x, ?_, ?_⟩
    · intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        change (β^[i.succ] x).val = α^[i.succ] x.val
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg α ih
    · change ∑ i ∈ Finset.range r, (F ^ i) (j x) = ∑ i ∈ Finset.range r, j (β^[i] x)
      refine Finset.sum_congr rfl fun i hi => ?_
      clear hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Function.iterate_succ_apply']
        change F ((F ^ i) (j x)) = _
        rw [ih, hF]

end B0193
