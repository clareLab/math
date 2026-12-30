module

public import B0192.Descent.Criterion
public import B0192.GraphRing.Restriction

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [hN : N.Normal]

theorem inv_conjugate_mem_sub (g : G) (x : X.sub N) :
    (((X.unit g)⁻¹ : X.Rˣ) : X.R) * x.val * X.unit g ∈ X.sub N := by
  obtain ⟨p, hp⟩ := X.sub_subset_termSet N x.2
  dsimp only at hp
  rw [← hp, Finsupp.mul_sum, Finsupp.sum_mul]
  refine sum_mem fun a _ => ?_
  dsimp only
  obtain ⟨c, hc⟩ := X.exists_unit_inv g
  obtain ⟨d, hd⟩ := X.exists_term_mul_term c (p a) g⁻¹ a
  obtain ⟨e, he⟩ := X.mul (g⁻¹ * a) g
  rw [hc, hd, mul_assoc, he]
  exact mul_mem (X.coeff_mem_sub N d) (mul_mem (X.coeff_mem_sub N e)
    (X.unit_mem_sub (by simpa only [inv_inv] using hN.conj_mem a a.2 g⁻¹)))

def conjugation (N : Subgroup G) [h : N.Normal] (g : G) : X.sub N ≃+* X.sub N where
  toFun x := ⟨_, X.conjugate_mem_sub g (fun y hy => h.conj_mem y hy g) x.2⟩
  invFun x := ⟨_, X.inv_conjugate_mem_sub g x⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv x := Subtype.ext (by simp [mul_assoc])
  map_add' x y := Subtype.ext (by simp [mul_add, add_mul])
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

theorem conjugation_apply (g : G) (x : X.sub N) :
    (X.conjugation N g x : X.R) = (X.unit g : X.R) * x * ((X.unit g)⁻¹ : X.Rˣ) := rfl

theorem conjugation_unit (g : G) (x : N) :
    ∃ u : X.homogeneousUnits N, (X.degree N u : G) = MulAut.conj g x ∧
      ((u : (X.sub N)ˣ) : X.sub N) = X.conjugation N g (X.subUnit N x) := by
  obtain ⟨c, hc⟩ := X.mul g x
  obtain ⟨d, hd⟩ := X.exists_unit_inv g
  obtain ⟨a, ha⟩ := X.exists_term_mul_term c d (g * x) g⁻¹
  let v := Units.map (X.conjugation N g).toRingHom.toMonoidHom (X.restrictUnit N x)
  have he : ((v : X.sub N) : X.R) = X.coeff a * X.unit (MulAut.conj g x) := by
    change (X.unit g : X.R) * X.unit x * ((X.unit g)⁻¹ : X.Rˣ) = _
    rw [hc, hd, ha]
    rfl
  let u : X.homogeneousUnits N := ⟨v, a, MulAut.conj g x, hN.conj_mem x x.2 g, he⟩
  exact ⟨u, X.degreeFun_eq (u := u) he, rfl⟩

end B0192.CrossedProduct
