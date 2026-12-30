module

public import B0192.CrossedProduct.SyllableDerivative
public import B0192.CrossedProduct.CosetComponent
public import B0192.Complex.EdgeDeletion

public section

namespace B0192

open MonoidAlgebra

universe u

variable {P G I k : Type u} [Group P] [Group G] [Field k]

theorem exists_equivariant_addHom (A : Subgroup P) (q : P →* G)
    (hi : Function.Injective (q.comp A.subtype)) (t : MonoidAlgebra k P) (ht : t ≠ 0) :
    ∃ f : MonoidAlgebra k P →+ MonoidAlgebra k G, f t ≠ 0 ∧
      ∀ a ∈ A, ∀ x, f (of k P a * x) = of k G (q a) * f x := by
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp ht)
  let c : MonoidAlgebra k P →+ MonoidAlgebra k A :=
    comapDomainAddMonoidHom (fun a : A => a.val * g)
      (fun _ _ h => Subtype.ext (mul_right_cancel h))
  have hc (x : MonoidAlgebra k P) (a : A) : (c x).coeff a = x.coeff (a.val * g) := rfl
  let i := q.comp A.subtype
  let r := mapDomainRingHom k i
  refine ⟨r.toAddMonoidHom.comp c, ?_, ?_⟩
  · intro h
    change r (c t) = 0 at h
    have he : (r (c t)).coeff (i 1) = (c t).coeff 1 :=
      Finsupp.mapDomain_apply_of_injective hi (c t).coeff 1
    rw [h, coeff_zero, Finsupp.zero_apply, hc, Subgroup.coe_one, one_mul] at he
    exact Finsupp.mem_support_iff.mp hg he.symm
  intro a ha x
  let b : A := ⟨a, ha⟩
  have he : c (of k P a * x) = of k A b * c x := by
    ext y
    simp only [hc, of_apply, coeff_single_mul_apply, Subgroup.coe_mul,
      Subgroup.coe_inv, mul_assoc, b]
  change r (c (of k P a * x)) = of k G (q a) * r (c x)
  rw [he, map_mul, show r (of k A b) = of k G (q a) from mapDomain_single]

theorem exists_derivative_of_injective (A : Subgroup P) (p : FreeGroup I →* P) (q : P →* G)
    (hi : Function.Injective (q.comp A.subtype))
    (d : FreeGroup I → MonoidAlgebra k P)
    (hd : ∀ a b, d (a * b) = d a + of k P (p a) * d b)
    (w : FreeGroup I) (hw : d w ≠ 0) (e : I) (he : ∀ a ≠ e, p (FreeGroup.of a) ∈ A)
    (hm : w ∈ complementarySubgroup e) :
    ∃ D : FreeGroup I → MonoidAlgebra k G,
      (∀ a b, D (a * b) = D a + of k G (q (p a)) * D b) ∧ D w ≠ 0 ∧
        ∀ x ∈ complementarySubgroup e, d x = 0 → D x = 0 := by
  obtain ⟨f, hf, h⟩ := exists_equivariant_addHom A q hi (d w) hw
  obtain ⟨D, h1, ho, hD⟩ := exists_fox_derivative (k := k) (q.comp p)
    (fun a => f (d (FreeGroup.of a)))
  have h0 : d 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd 1 1
  have hh (x : FreeGroup I) (hx : x ∈ complementarySubgroup e) :
      p x ∈ A ∧ D x = f (d x) := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨he a ha, ho a⟩
    | one => exact ⟨by rw [map_one]; exact A.one_mem, by rw [h1, h0, map_zero]⟩
    | mul a b _ _ ha hb =>
      refine ⟨by rw [map_mul]; exact A.mul_mem ha.1 hb.1, ?_⟩
      rw [hD, hd, map_add, h _ ha.1, ha.2, hb.2, MonoidHom.comp_apply, smul_eq_mul]
    | inv a _ ha =>
      have hi' : p a⁻¹ ∈ A := by rw [map_inv]; exact A.inv_mem ha.1
      refine ⟨hi', ?_⟩
      rw [fox_derivative_inv h1 hD, fox_derivative_inv (p := p) (k := k) h0 hd,
        map_neg, smul_eq_mul, smul_eq_mul, h _ hi', ha.2, MonoidHom.comp_apply]
  refine ⟨D, hD, fun h' => hf ((hh w hm).2.symm.trans h'), fun x hx hx' => ?_⟩
  rw [(hh x hx).2, hx', map_zero]

end B0192
