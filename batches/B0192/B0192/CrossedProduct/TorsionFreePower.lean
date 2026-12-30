module

public import B0192.CrossedProduct.PowerExtension
public import B0192.GraphRing.FiniteAlphabet
public import B0192.Tree.CyclicFreeProduct
public import B0192.Tree.TwoSyllables

public section

namespace B0192

universe u

variable {ι P G : Type u} [Group P] [Group G]

theorem isTorsionFreeGroup_of_locallyIndicable (h : IsLocallyIndicable G) :
    IsTorsionFreeGroup G := by
  intro g hg
  by_contra hn
  obtain ⟨n, hn', he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have hh : zpowersHom G g (Multiplicative.ofAdd n) = zpowersHom G g 1 := by
    rw [map_one]
    change g ^ (n : ℤ) = 1
    rwa [zpow_natCast]
  have hz := congrArg Multiplicative.toAdd (injective_zpowersHom_of_locallyIndicable h hn hh)
  change (n : ℤ) = 0 at hz
  omega

theorem hereditarily_embeddable_of_cyclic_factors {w : P} {n : ℕ} (hn : 0 < n)
    (p : P →* G) (hp : p.ker = Subgroup.normalClosure {w ^ n})
    (e : FreeGroup ι ≃* Subgroup.normalClosure {w})
    (h₁ : ∀ i, IsConj w (e (FreeGroup.of i)).val)
    (h₂ : ∀ g : P, ∃ (i : ι) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val) :
    let f := p.comp (Subgroup.normalClosure {w}).subtype
    ∀ H : Subgroup f.range, IsTorsionFreeGroup H → IsHereditarilyHughesFreeEmbeddable H := by
  intro f H hH
  let a (i : ι) := f.rangeRestrict (e (FreeGroup.of i))
  have ho : orderOf (p w) ∣ n := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← MonoidHom.mem_ker, hp]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  have ha (i : ι) : orderOf (a i) ∣ n := by
    rw [← orderOf_injective f.range.subtype Subtype.coe_injective]
    exact (orderOf_map_of_isConj p (h₁ i)).symm ▸ ho
  have he (i) : IsOfFinOrder (a i) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, orderOf_dvd_iff_pow_eq_one.mp (ha i)⟩
  have hs : Function.Surjective (FreeGroup.lift a) := by
    have hl : FreeGroup.lift a = f.rangeRestrict.comp e.toMonoidHom :=
      FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
    rw [hl]
    exact f.rangeRestrict_surjective.comp e.surjective
  have hl (D : Type u) [Group D] (v : ι → D) (hv : ∀ i, v i ^ orderOf (a i) = 1) :
      ∃ t : f.range →* D, ∀ i, t (a i) = v i := by
    apply lift_of_power_relation p hp e h₂ v
    intro i
    exact orderOf_dvd_iff_pow_eq_one.mp
      (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr (hv i)) (ha i))
  obtain ⟨j, hj⟩ := exists_freeGroup_embedding_of_finite_cyclic_factors H hH a he hs hl
  exact isHereditarilyHughesFreeEmbeddable_of_injective j hj
    (isHereditarilyHughesFreeEmbeddable_freeGroup _)

end B0192
