module

public import B0193.Arithmetic.ArtinConjugation
public import B0193.Arithmetic.AxisFixedField
import all B0193.Arithmetic.OrdinaryBaseChange
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

open NumberField

namespace B0193

private theorem end_sum {M : Type} [AddCommGroup M] (s : Finset ℕ)
    (f : ℕ → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

theorem class_trace_comparison : Statements.ClassTraceComparison := by
  intro p r hp K Ω _ _ _ _ _ E _ _ σ
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  let H := E.fixingSubgroup
  let M := unramifiedModule K Ω p H
  let j := fun x : H => (Additive.ofMul (QuotientGroup.mk x) : M)
  let a := E.fixingSubgroupEquiv.symm
  let f := H.subtype.comp a.toMonoidHom
  obtain ⟨cf, hi, hr⟩ := absolute_transport E K Ω (RingEquiv.refl Ω) f (fun _ _ => rfl)
  have ca : Continuous a := cf.subtype_mk _
  have ci : Continuous a.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv) ca
  obtain ⟨b, _, _, hb⟩ := abelian_pro_p_equiv p (ordinaryRelations E Ω)
    (H.subtype ⁻¹' ordinaryRelations K Ω) a ca ci (fun g => or_congr (hi g) (hr g))
  obtain ⟨e, he, _⟩ := unique_primary_artin p E Ω
  let w : M ≃+ Additive (PrimaryClasses p E) := b.symm.trans e.toAdditive
  have hw (x : H) : w (j x) = .ofMul (e (QuotientGroup.mk (a.symm x))) := by
    have h := hb (a.symm x)
    rw [a.apply_symm_apply] at h
    exact congrArg e.toAdditive (b.symm_apply_eq.mpr h.symm)
  let F := classAction p (σ.restrictNormal E)
  let β : MulAut H := MulAut.conjNormal σ
  let α := (MulAut.conj σ).toMonoidHom
  have hc (x : H) : F (w (j x)) = w (j (β x)) := by
    rw [hw, hw]
    apply Additive.toMul.injective
    apply Subtype.ext
    have h := artin_conjugation p K Ω E e he σ (a.symm x)
    change _ = (e (QuotientGroup.mk (a.symm (β (a (a.symm x)))))).val at h
    rw [a.apply_symm_apply] at h
    exact h
  have ht (x : H) (y : ℕ → H) (hy : ∀ i, (y i).val = α^[i] x.val) :
      classTrace p r (σ.restrictNormal E) (w (j x)) =
        w (∑ i ∈ Finset.range r, j (y i)) := by
    rw [classTrace, end_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    clear hi
    change (F ^ i) (w (j x)) = w (j (y i))
    induction i with
    | zero =>
      have hz : y 0 = x := Subtype.ext (hy 0)
      rw [hz]
      rfl
    | succ i ih =>
      have hs : y (i + 1) = β (y i) := by
        apply Subtype.ext
        change (y (i + 1)).val = α (y i).val
        rw [hy, hy, Function.iterate_succ_apply']
      rw [pow_succ', hs]
      change F ((F ^ i) (w (j x))) = _
      rw [ih, hc]
  refine ⟨QuotientAddGroup.congr _ _ w ?_⟩
  rw [traceImage, AddMonoidHom.map_closure]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro z ⟨_, ⟨x, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ht x y hy⟩
  · rintro z ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := w.surjective u
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective v.toMul
    have h : j x = v := congrArg Additive.ofMul hx
    let y := fun i : ℕ => β^[i] x
    have hy (i : ℕ) : (y i).val = α^[i] x.val := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ← ih]
        exact congrArg Subtype.val (Function.iterate_succ_apply' β i x)
    rw [← h]
    erw [ht x y hy]
    exact AddSubgroup.subset_closure ⟨_, ⟨x, y, hy, rfl⟩, rfl⟩

theorem axis_trace_card {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D] [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (cq : Continuous q)
    (h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i))
    (τ : Ω ≃ₐ[K] Ω) (r i : ℕ) :
    let A := traceCokernel p r (axisSubgroup q i) (MulAut.conj τ).toMonoidHom
    Finite A ∧ Nat.card A = Nat.card (axisClassCokernel q h τ r i) := by
  let E := axisField q i
  let : FiniteDimensional K E := (h i).1
  let : IsGalois K E := (h i).2
  let : NumberField E := NumberField.of_module_finite K E
  have he : E.fixingSubgroup = axisSubgroup q i := (axis_fixed_field p K Ω D q cq i).1
  dsimp only
  rw [← he]
  obtain ⟨e⟩ := class_trace_comparison p r K Ω E τ
  exact ⟨Finite.of_injective _ e.injective, Nat.card_congr e.toEquiv⟩

end B0193
