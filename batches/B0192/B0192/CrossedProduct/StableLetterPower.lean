module

public import B0192.CrossedProduct.PowerRelator
public import B0192.Tree.StableLetter

public section

namespace B0192

universe u

variable {ι : Type u} (k : Type u) [Field k]

theorem isCoherent_relator_of_equiv (e : FreeGroup ι ≃* FreeGroup ι)
    (w r : FreeGroup ι) (h : IsConj (e w) r)
    (hc : IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {r}))) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {w})) := by
  have he : (Subgroup.normalClosure {w}).map e.toMonoidHom = Subgroup.normalClosure {r} := by
    rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton]
    exact normalClosure_eq_of_isConj h
  let f := QuotientGroup.congr _ _ e he
  exact isCoherent_groupAlgebra_of_left k
    (isLeftCoherent_of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv k f.symm) hc.1)

theorem isCoherent_generator_power_product (t : ι) (b : complementarySubgroup t)
    (m n : ℕ) (hm : 0 < m) :
    IsCoherent (MonoidAlgebra k
      (FreeGroup ι ⧸ Subgroup.normalClosure {((FreeGroup.of t) ^ m * b.val) ^ n})) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero]
    exact oneRelatorCoherence_of_one _ _
  by_cases hb : b = 1
  · rw [hb, Subgroup.coe_one, mul_one, ← pow_mul]
    exact oneRelatorCoherence_of_primitive_power k t (m * n) (MulEquiv.refl _) _ rfl
  have ht : FreeGroup.of t ∈ letterSubgroup {t} := Subgroup.subset_closure ⟨t, rfl, rfl⟩
  let a : letterSubgroup {t} := ⟨FreeGroup.of t ^ m, (letterSubgroup {t}).pow_mem ht m⟩
  have ha : a ≠ 1 := by
    intro he
    have hh : FreeGroup.of t ^ m = 1 := congrArg Subtype.val he
    have hl := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv
      (isHereditarilyHughesFreeEmbeddable_freeGroup ι ⊤)).1
    exact FreeGroup.of_ne_one t (isTorsionFreeGroup_of_locallyIndicable hl _
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hh⟩))
  have hc := isCoherent_amalgam_power k {t} a b⁻¹ ha (inv_ne_one.mpr hb) n
    (Nat.pos_of_ne_zero hn)
  rw [Subgroup.coe_inv, inv_inv] at hc
  exact hc

theorem isCoherent_stableLetter_power (t : ι) (a b c : complementarySubgroup t)
    (m n : ℕ) (hm : 0 < m) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure
      {((a.val * FreeGroup.of t * b.val) ^ m * c.val) ^ n})) := by
  obtain ⟨e, he, ht⟩ := (isHNN_freeGroup t).exists_mulEquiv_of_stableLetter a b
  refine isCoherent_relator_of_equiv k e.symm _ _
    ?_ (isCoherent_generator_power_product k t c m n hm)
  have hc : e.symm c.val = c.val := e.symm_apply_eq.mpr (he c).symm
  have hs : e.symm (a.val * FreeGroup.of t * b.val) = FreeGroup.of t :=
    e.symm_apply_eq.mpr ht.symm
  rw [map_pow, map_mul, map_pow, hs, hc]

theorem isCoherent_two_positive_occurrences (t : ι) (a b : complementarySubgroup t)
    (n : ℕ) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure
      {(FreeGroup.of t * a.val * FreeGroup.of t * b.val) ^ n})) := by
  have hc := isCoherent_stableLetter_power k t 1 a (a⁻¹ * b) 2 n (by decide)
  have he : (((1 : complementarySubgroup t).val * FreeGroup.of t * a.val) ^ 2 *
      (a⁻¹ * b).val) = FreeGroup.of t * a.val * FreeGroup.of t * b.val := by
    change (1 * FreeGroup.of t * a.val) ^ 2 * (a.val⁻¹ * b.val) = _
    simp [sq, mul_assoc]
  rw [he] at hc
  exact hc

end B0192
