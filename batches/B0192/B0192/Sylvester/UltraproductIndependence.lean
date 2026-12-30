module

public import B0192.Sylvester.Ultraproduct

public section

namespace B0192

open Filter

universe u

variable {I : Type u} (l : Ultrafilter I) {D : I → Type u} [∀ i, DivisionRing (D i)]
    (F : ∀ i, Subfield (D i)) {E : Type u} [DivisionRing E]
    (e : E →+* ReducedProduct l D)

theorem exists_representative_of_closure {S : Set E}
    (h : ∀ a ∈ S, ∃ x : ∀ i, F i, reducedMap l D (fun i => (x i).val) = e a)
    {a : E} (ha : a ∈ Subfield.closure S) :
    ∃ x : ∀ i, F i, reducedMap l D (fun i => (x i).val) = e a := by
  let _ := ultraproductDivisionRing l D
  induction ha using Subfield.closure_induction with
  | mem a ha => exact h a ha
  | one => exact ⟨1, (map_one (reducedMap l D)).trans (map_one e).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    refine ⟨x + y, ?_⟩
    rw [map_add e, ← hx, ← hy, ← map_add]
    rfl
  | neg a _ ha =>
    obtain ⟨x, hx⟩ := ha
    refine ⟨-x, ?_⟩
    rw [map_neg e, ← hx, ← map_neg]
    rfl
  | mul a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    refine ⟨x * y, ?_⟩
    rw [map_mul e, ← hx, ← hy, ← map_mul]
    rfl
  | inv a _ ha =>
    obtain ⟨x, hx⟩ := ha
    by_cases hz : a = 0
    · subst a
      rw [inv_zero]
      exact ⟨x, hx⟩
    have hn : reducedMap l D (fun i => (x i).val) ≠ 0 := by
      rw [hx, map_ne_zero_iff e e.injective]
      exact hz
    rw [← map_zero (reducedMap l D), Ne, reducedMap_eq, ← Ultrafilter.eventually_not] at hn
    refine ⟨x⁻¹, ?_⟩
    apply mul_left_cancel₀ (show e a ≠ 0 from (map_ne_zero_iff e e.injective).mpr hz)
    rw [← map_mul e, mul_inv_cancel₀ hz, map_one, ← hx, ← map_mul,
      ← map_one (reducedMap l D), reducedMap_eq]
    exact hn.mono fun i hi => mul_inv_cancel₀ (show (x i).val ≠ 0 from hi)

theorem linearIndependent_of_ultraproduct {α : Type*} [Fintype α]
    {S : Set E} (h : ∀ a ∈ S, ∃ x : ∀ i, F i, reducedMap l D (fun i => (x i).val) = e a)
    (v : α → E) (w : α → ∀ i, D i) (hw : ∀ a, reducedMap l D (w a) = e (v a))
    (hi : ∀ᶠ i in l, LinearIndependent (F i) (fun a => w a i)) :
    LinearIndependent (Subfield.closure S) v := by
  let _ := ultraproductDivisionRing l D
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  choose x hx using fun b => exists_representative_of_closure l F e h (c b).2
  let t (b : α) (i : I) := (x b i).val * w b i
  have he : reducedMap l D (∑ b, t b) = 0 := by
    rw [map_sum, ← map_zero e, ← hc, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change reducedMap l D ((fun i => (x b i).val) * w b) = e ((c b).val * v b)
    rw [map_mul, hx, hw, map_mul]
  rw [← map_zero (reducedMap l D), reducedMap_eq] at he
  apply Subtype.ext
  apply e.injective
  change e (c a).val = e 0
  rw [← hx, map_zero, ← map_zero (reducedMap l D), reducedMap_eq]
  filter_upwards [he, hi] with i hsum hlin
  rw [Finset.sum_apply] at hsum
  rw [Fintype.linearIndependent_iff] at hlin
  exact congrArg Subtype.val (hlin (fun b => x b i) hsum a)

end B0192
