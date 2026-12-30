module

public import B0193.Arithmetic.FiniteLayerClasses
import all B0193.Arithmetic.AxisTraceOrders
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0193

private theorem empty_trace {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ)
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (α : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)) :
    Nonempty (traceCokernel p 0 H α ≃ unramifiedModule K Ω p H) := by
  have he : traceImage p 0 H α = ⊥ := by
    apply bot_unique
    rw [traceImage, AddSubgroup.closure_le]
    rintro z ⟨x, y, _, rfl⟩
    simp
  unfold traceCokernel
  rw [he]
  exact ⟨QuotientAddGroup.quotientBot.toEquiv⟩

theorem axis_class_numbers : Statements.AxisClassNumbers := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw
  let G := Ω ≃ₐ[K] Ω
  let Y := unramifiedModule K Ω p q.ker
  let M := fun n => unramifiedModule K Ω p (axisSubgroup q n)
  have h (n : ℕ) : FiniteDimensional K (axisField q n) :=
    (axis_fixed_field p K Ω D q cq n).2.1
  let A := axisClassOrder q h
  have cmp (n : ℕ) : Finite (M n) ∧ Nat.card (M n) = A n := by
    let E := axisField q n
    let : FiniteDimensional K E := h n
    let : NumberField E := NumberField.of_module_finite K E
    have he : E.fixingSubgroup = axisSubgroup q n := (axis_fixed_field p K Ω D q cq n).1
    have hm : M n = unramifiedModule K Ω p E.fixingSubgroup := by rw [he]
    rw [hm]
    obtain ⟨⟨e⟩, _⟩ := finite_layer_classes p K Ω E
    exact ⟨Finite.of_injective _ e.injective, Nat.card_congr e.toEquiv⟩
  refine ⟨h, ?_⟩
  intro _ _ b hb
  let α := (MulAut.conj (1 : G)).toMonoidHom
  have ht : traceOrders p Y (fun i => M (b + i)) :=
    trace_orders_congr (empty_trace p q.ker α).some
      (fun i => (empty_trace p (axisSubgroup q (b + i)) α).some)
      (axis_trace_orders p K Ω D q cq sq b hw hb 1 0)
  have eq (i : ℕ) : (Finite (M (b + i)) ∧ Finite (M (b + (i + 1))) ∧
      Nat.card (M (b + i)) = Nat.card (M (b + (i + 1)))) ↔
      A (b + i) = A (b + i + 1) := by
    rw [← Nat.add_assoc, (cmp _).2, (cmp _).2]
    exact ⟨fun h => h.2.2, fun e => ⟨(cmp _).1, (cmp _).1, e⟩⟩
  refine ⟨ht.1.trans ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      exact ⟨b + i, Nat.le_add_right _ _, (eq i).mp hi⟩
    · rintro ⟨n, hn, e⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact ⟨i, (eq i).mpr e⟩
  · intro n hn e j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_assoc]
    exact (cmp _).2.symm.trans (ht.2.1 i ((eq i).mpr e) (i + k) (Nat.le_add_right _ _)).2
  · intro hy n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hg := (ht.2.2 hy i (cmp _).1).2
    change p * Nat.card (M (b + i)) ≤ Nat.card (M (b + (i + 1))) at hg
    rw [← Nat.add_assoc, (cmp _).2, (cmp _).2] at hg
    exact hg

end B0193
