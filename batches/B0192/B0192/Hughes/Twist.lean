module

public import B0192.Hughes.LimitCharacter
public import B0192.Fraction.Universal

public section

namespace B0192

variable {U G D R E : Type*} [Group U] [Group G] [DivisionRing D] [Ring R]
  [DivisionRing E] {deg : U →* G} {φ : U →* Dˣ} {H M : Subgroup G}
  {f : R →+* D} {g : R →+* E}
  (hr : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R),
    IsUnit (A.map f) ↔ IsUnit (A.map g))

include hr

theorem corresponds_field_closure (e : D →+* E) {s : Set D}
    (hs : ∀ x ∈ s, Corresponds f g x (e x)) {x : D} (hx : x ∈ Subfield.closure s) :
    Corresponds f g x (e x) := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hs x hx
  | one => simpa using corresponds_map (f := f) (g := g) 1
  | neg x _ ih => rw [map_neg]; exact ih.neg hr
  | inv x _ ih => rw [map_inv₀]; exact ih.inv hr
  | add x y _ _ ih ik => rw [map_add]; exact ih.add hr ik
  | mul x y _ _ ih ik => rw [map_mul]; exact ih.mul hr ik

theorem sum_eq_zero_of_corresponds {ι : Type} (s : Finset ι) (x : ι → D) (y : ι → E)
    (h : ∀ i, Corresponds f g (x i) (y i)) (hx : ∑ i ∈ s, x i = 0) :
    ∑ i ∈ s, y i = 0 := by
  classical
  have hc : Corresponds f g (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
    clear hx
    induction s using Finset.induction_on with
    | empty => simpa using corresponds_map (f := f) (g := g) 0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a).add hr ih
  rw [hx] at hc
  exact hc.unique hr (by simpa using corresponds_map (f := f) (g := g) 0)

theorem isCosetIndependent_of_twist (e : D →+* E) (w : U → E)
    (hw : ∀ u, deg u ∈ H → Corresponds f g (φ u) (w u))
    (hm : M ≤ H) (he : ∀ u, deg u ∈ M → w u = e (φ u))
    (hind : ∀ {ι : Type} (s : Finset ι) (u : ι → U), (∀ i, deg (u i) ∈ H) →
      (∀ i ∈ s, ∀ j ∈ s, deg (u i * (u j)⁻¹) ∈ M → i = j) →
      ∀ c : ι → D, ∑ i ∈ s, e (c i) * w (u i) = 0 → ∀ i ∈ s, c i = 0) :
    IsCosetIndependent deg φ H M := by
  intro ι s u hu hsep c hc hz
  refine hind s u hu hsep c (sum_eq_zero_of_corresponds hr s _ _ ?_ hz)
  intro i
  refine Corresponds.mul hr (corresponds_field_closure hr e ?_ (hc i)) (hw _ (hu i))
  rintro _ ⟨v, hv, rfl⟩
  rw [← he v hv]
  exact hw v (hm hv)

end B0192
