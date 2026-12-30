module

public import B0192.CrossedProduct.HNNPower
public import B0192.CrossedProduct.PowerSubgroup
public import B0192.CrossedProduct.SubgroupCoherence
public import B0192.GraphRing.FreeStabilizers

public section

namespace B0192

universe u

variable {ι : Type u}

theorem powerRelatorSubgroups_of_basis {w : FreeGroup ι}
    (hs : ∃ (s : (FreeGroup ι ⧸ Subgroup.normalClosure {w}) → FreeGroup ι)
      (e : FreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {w}) ≃* Subgroup.normalClosure {w}),
      (∀ g, QuotientGroup.mk' (Subgroup.normalClosure {w}) (s g) = g) ∧
        ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹)
    (hl : ∀ L : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {w}), IsLewin L)
    {n : ℕ} (hn : 0 < n)
    (hc : ∀ (k : Type u) [Field k],
      IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n})))
    (H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n})) :
    (∀ (k : Type u) [Field k], IsCoherent (MonoidAlgebra k H)) ∧
      (IsHereditarilyHughesFreeEmbeddable H ↔ IsTorsionFreeGroup H) ∧
      (n = 1 → IsLewin H) := by
  obtain ⟨s, e, hq, he⟩ := hs
  refine ⟨fun k _ => isCoherent_groupAlgebra_of_left _
    (isLeftCoherent_groupAlgebra_subgroup H (hc k).1), ?_, ?_⟩
  · exact hereditarily_embeddable_power_subgroup_iff hn e
      (fun g => isConj_iff.mpr ⟨s g, (he g).symm⟩) (conjugate_basis_orbit s e hq he)
      (fun L => (hl L).isHughesFreeEmbeddable) H
  rintro rfl
  revert H
  rw [pow_one]
  exact hl

theorem powerRelatorSubgroups : PowerRelatorSubgroups.{u} := by
  intro ι a b w ha hb hw n hn H
  rcases hw with ⟨s, hx, hy, rfl⟩ | ⟨t, hx, hy, rfl⟩
  · let x : letterSubgroup s := ⟨a, hx⟩
    let y : letterSubgroup sᶜ := ⟨b, hy⟩
    have hx' : x ≠ 1 := fun h => ha (congrArg Subtype.val h)
    have hy' : y ≠ 1 := fun h => hb (congrArg Subtype.val h)
    have h := isAmalgam_letterSubgroup s
    have hA := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (letterSubgroup s)).1
    have hB := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (letterSubgroup sᶜ)).1
    have hh := h.quotient x y
    obtain ⟨hl, hr⟩ := hh.injective hA hB hx' hy'
    have hs := h.exists_basis_of_locallyIndicable hA hB hx' hy'
    have hu := hh.lewin_subgroups hl hr
    let r := (letterSubgroup s).subtype x * ((letterSubgroup sᶜ).subtype y)⁻¹
    have hq := powerRelatorSubgroups_of_basis (w := r) hs hu hn
    exact hq (fun k _ => isCoherent_amalgam_power k s x y hx' hy' n hn) H
  let x : complementarySubgroup t := ⟨a, hx⟩
  let y : complementarySubgroup t := ⟨b, hy⟩
  have hx' : x ≠ 1 := fun h => ha (congrArg Subtype.val h)
  have hy' : y ≠ 1 := fun h => hb (congrArg Subtype.val h)
  have h := isHNN_freeGroup t
  have hA := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (complementarySubgroup t)).1
  have hh := h.quotient x y
  have hl := hh.injective hA hx' hy'
  let r := conjugacyRelator (complementarySubgroup t).subtype (FreeGroup.of t) x y
  let q := QuotientGroup.mk' (Subgroup.normalClosure {r})
  have hs := h.exists_conjugate_basis hA hx' hy'
  have hu := hh.lewin_subgroups hl (Subgroup.zpowers (q a)) (by
    rintro _ _ ⟨rfl, rfl⟩
    exact Subgroup.mem_zpowers _)
  have hq := powerRelatorSubgroups_of_basis (w := r) hs hu hn
  exact hq (fun k _ => isCoherent_conjugacy_power k t x y hx' hy' n) H

end B0192
