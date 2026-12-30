module

public import B0192.CrossedProduct.CosetRows
public import B0192.CrossedProduct.GradedAction

public section

namespace B0192

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {Q I α ι V : Type*} [Group Q]
  [AddCommGroup V] [Module K V]

theorem linearIndependent_induced_action (H : Subgroup G) (X : CrossedProduct K H)
    {E : DivRep (X.sub ⊤)} (he : X.IsHughesFree ⊤ E)
    (π : G →* Q) (hq : IsLocallyIndicable Q) (S : Finset I) (hs : S.Nonempty)
    (g : I → G) (hg : Set.InjOn (π ∘ g) S)
    (r : α → G) (hr : ∀ a b, r a * (r b)⁻¹ ∈ H → a = b)
    (p : I → α → α) (d : I → α → H)
    (hd : ∀ a ∈ S, ∀ x, (d a x : G) * r (p a x) = r x * g a)
    (v : Module.Basis ι K V) (t : I → α → V →ₗ[K] V)
    (ht : ∀ a ∈ S, ∀ x, Function.Injective (t a x)) :
    let f := (X.totalMap E).comp X.coeff
    LinearIndependent E.D (fun i : α × ι => ∑ a ∈ S,
      X.totalMap E (X.unit (d a i.1)) •
        ((v.repr (t a i.1 (v i.2))).embDomain (fiberInclusion (p a i.1))).mapRange f
          (map_zero f)) := by
  intro f
  let A (a : I) (x : α) (i : ι) := v.repr (t a x (v i))
  have hp (a) (ha : a ∈ S) : Function.Injective (p a) := by
    intro x y he
    apply hr
    have hh := H.mul_mem (d a x).2 (H.inv_mem (d a y).2)
    have hx : r x = (d a x : G) * r (p a x) * (g a)⁻¹ := by rw [hd a ha, mul_inv_cancel_right]
    have hy : r y = (d a y : G) * r (p a y) * (g a)⁻¹ := by rw [hd a ha, mul_inv_cancel_right]
    rw [hx, hy, he, mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ (g a)⁻¹, inv_mul_cancel,
      mul_one, mul_inv_rev, mul_assoc, ← mul_assoc (r (p a y)), mul_inv_cancel, one_mul]
    exact hh
  let R (i : α × ι) := π (r i.1)
  refine X.linearIndependent_translates he (π.comp H.subtype) hq R R _ S hs hg
    (fun a i => (A a i.1 i.2).embDomain (fiberInclusion (p a i.1))) (fun a i => d a i.1)
    ?_ ?_
  · intro a ha i j h
    change π (d a i.1) * π (r j.1) = π (r i.1) * π (g a)
    rw [← fiber_mem_of_ne_zero h, ← map_mul, hd a ha, map_mul]
  · intro a ha
    apply linearIndependent_coset_rows _ (hp a ha)
    intro x
    let l := v.repr.toLinearMap.comp (t a x)
    exact v.linearIndependent.map' l
      (LinearMap.ker_eq_bot.mpr (v.repr.injective.comp (ht a ha x)))

end B0192
