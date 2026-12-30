module

public import B0194.Groups.Indicable
public import B0194.Groups.TorsionFree

@[expose] public noncomputable section

namespace B0194

variable {G F : Type*} [Group G] [Group F]

local instance : CommGroup (Subgroup.center G) where
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val)

theorem exists_transfer_to_center [Fintype F] (q : G →* F) (hs : Function.Surjective q)
    (hc : q.ker ≤ Subgroup.center G) :
    ∃ t : G →* Subgroup.center G, ∀ g ∈ q.ker, (t g).val = g ^ Fintype.card F := by
  classical
  choose s he using hs
  let c (a : F) (g : G) : Subgroup.center G :=
    ⟨s a * g * (s (a * q g))⁻¹, hc (by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, he, he, mul_inv_cancel])⟩
  have hm (a : F) (g h : G) : c a (g * h) = c a g * c (a * q g) h := by
    apply Subtype.ext
    change s a * (g * h) * (s (a * q (g * h)))⁻¹ =
      s a * g * (s (a * q g))⁻¹ * (s (a * q g) * h * (s (a * q g * q h))⁻¹)
    simp only [map_mul, mul_assoc, inv_mul_cancel_left]
  let t : G →* Subgroup.center G :=
    { toFun := fun g => ∏ a, c a g
      map_one' := by
        apply Finset.prod_eq_one
        intro a _
        apply Subtype.ext
        change s a * 1 * (s (a * q 1))⁻¹ = 1
        simp
      map_mul' := fun g h => by
        simp only [hm, Finset.prod_mul_distrib]
        congr 1
        exact Fintype.prod_equiv (Equiv.mulRight (q g)) _ _ fun a => rfl }
  refine ⟨t, fun g hg => ?_⟩
  have ha (a : F) : c a g = ⟨g, hc hg⟩ := by
    apply Subtype.ext
    change s a * g * (s (a * q g))⁻¹ = g
    rw [show q g = 1 from hg, mul_one, (Subgroup.mem_center_iff.mp (hc hg)) (s a),
      mul_inv_cancel_right]
  change (∏ a, c a g).val = _
  simp only [ha, Finset.prod_const, Finset.card_univ]
  rfl

theorem IsTorsionFree.exists_injective_transfer (ht : IsTorsionFree G)
    (q : G →* F) [Finite q.range] (hc : q.ker ≤ Subgroup.center G) :
    ∃ t : G →* Subgroup.center G, Function.Injective t := by
  classical
  let := Fintype.ofFinite q.range
  let r := q.rangeRestrict
  have hr : r.ker ≤ Subgroup.center G := by
    intro g hg
    exact hc (show q g = 1 from congrArg Subtype.val (show r g = 1 from hg))
  obtain ⟨t, he⟩ := exists_transfer_to_center r q.rangeRestrict_surjective hr
  have hz (g : G) (hg : t g = 1) : g = 1 := by
    let n := Fintype.card q.range
    have hn : 0 < n := Fintype.card_pos
    have hk : g ^ n ∈ r.ker := by
      rw [MonoidHom.mem_ker, map_pow]
      exact pow_card_eq_one
    have hu := he _ hk
    rw [map_pow, hg, one_pow] at hu
    apply ht g
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * n, Nat.mul_pos hn hn, ?_⟩
    rw [pow_mul]
    exact hu.symm
  refine ⟨t, fun x y h => ?_⟩
  exact mul_inv_eq_one.mp (hz (x * y⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel]))

theorem IsTorsionFree.locallyIndicable_of_finite_image (ht : IsTorsionFree G)
    (q : G →* F) [Finite q.range] (hc : q.ker ≤ Subgroup.center G) :
    LocallyIndicable G := by
  obtain ⟨t, hi⟩ := ht.exists_injective_transfer q hc
  apply locallyIndicable_of_injective t hi
  intro H hn hg
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
  have : Infinite H := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    apply hn
    refine eq_bot_iff.mpr fun x hx => ?_
    let a : H := ⟨x, hx⟩
    have ha : IsOfFinOrder a :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card H, Nat.card_pos, pow_card_eq_one'⟩
    have hz := isTorsionFree_subgroup H (isTorsionFree_subgroup (Subgroup.center G) ht)
    exact congrArg Subtype.val (hz a ha)
  exact exists_surjective_int_of_infinite H

end B0194
