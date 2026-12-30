module

public import B0192.CrossedProduct.StableLetterPower

public section

namespace B0192

universe u

theorem repeatedBlockCoherence : RepeatedBlockCoherence.{u} := by
  intro ι t a b w ha hb hw n H k _
  let x : complementarySubgroup t := ⟨a, ha⟩
  let y : complementarySubgroup t := ⟨b, hb⟩
  apply isCoherent_groupAlgebra_of_left
  apply isLeftCoherent_groupAlgebra_subgroup H
  suffices IsCoherent (MonoidAlgebra k
      (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n})) from this.1
  rcases hw with ⟨m, hm, hc⟩ | ⟨hx, hy, hc⟩
  · have h := isCoherent_stableLetter_power k t 1 x y m n hm
    have he : (1 : complementarySubgroup t).val * FreeGroup.of t * x.val =
        FreeGroup.of t * a := congrArg (· * a) (one_mul _)
    rw [he] at h
    exact isCoherent_relator_of_equiv k (MulEquiv.refl _) _ _ (hc.pow n) h
  have hx' : x ≠ 1 := fun h => hx (congrArg Subtype.val h)
  have hy' : y ≠ 1 := fun h => hy (congrArg Subtype.val h)
  have h := isCoherent_conjugacy_power k t y x⁻¹ hy' (inv_ne_one.mpr hx') n
  have he : (x⁻¹).val⁻¹ = a := inv_inv a
  rw [he] at h
  have hh : IsConj w (b * FreeGroup.of t * a * (FreeGroup.of t)⁻¹) :=
    hc.trans (isConj_iff.mpr ⟨b, by simp [mul_assoc]⟩)
  exact isCoherent_relator_of_equiv k (MulEquiv.refl _) _ _ (hh.pow n) h

end B0192
