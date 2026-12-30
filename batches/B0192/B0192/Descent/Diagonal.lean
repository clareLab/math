module

public import B0192.Descent.Regular
public import B0192.Descent.Conjugation

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
  {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)

include hs

theorem regularRepresentation_sub (x : X.sub N) (a b : G ⧸ N) :
    X.regularRepresentation hs x a b = if a = b then X.conjugation N (s a) x else 0 := by
  have he : (X.unit (s a) : X.R) * x.val * ((X.unit (s b))⁻¹ : X.Rˣ) =
      (X.unit (s a) : X.R) * ((X.unit (s b))⁻¹ : X.Rˣ) *
        (X.conjugation N (s b) x : X.R) := by
    rw [X.conjugation_apply]
    simp [mul_assoc]
  change X.projection N _ = _
  rw [he, X.projection_mul, X.projection_unit_inv hs]
  by_cases h : a = b <;> simp [h]

theorem regularRepresentation_unit (a b : G ⧸ N) :
    (X.regularRepresentation hs (X.unit (s a)) 1 b : X.R) =
      if a = b then (X.unit (s 1) : X.R) else 0 := by
  by_cases h : a = b
  · have hm : s 1 ∈ N := by rw [← QuotientGroup.eq_one_iff, hs]
    subst b
    change (X.projection N _ : X.R) = _
    rw [Units.mul_inv_cancel_right, ite_eq_left rfl]
    exact congrArg Subtype.val (X.projection_sub N ⟨_, X.unit_mem_sub hm⟩)
  obtain ⟨c, hc⟩ := X.exists_unit_inv (s b)
  obtain ⟨d, hd⟩ := X.exists_term_mul_term 1 c (s a) (s b)⁻¹
  rw [map_one, one_mul] at hd
  change (X.projection N _ : X.R) = _
  rw [ite_eq_right h, mul_assoc, hc, hd, X.projection_mul_unit hs, one_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs, ite_eq_right (mt mul_inv_eq_one.mp h)]

end B0192.CrossedProduct
