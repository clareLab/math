module

public import B0192.GraphRing.FixedPoint
public import B0192.LocallyIndicable.Kernel

public section

namespace B0192

universe u

theorem isLewin_of_subsingleton (G : Type u) [Group G] [Subsingleton G] : IsLewin G := by
  refine ⟨isLocallyIndicable_of_subsingleton G, fun K _ X => ?_⟩
  have hb : Function.Bijective (X.restrictCoeff ⊤) := by
    refine ⟨fun _ _ h => X.coeff_injective (congrArg Subtype.val h), fun s => ?_⟩
    obtain ⟨c, -, hc⟩ := X.exists_unit_one
    obtain ⟨b, hb⟩ := X.sub_subset_termSet _ s.2
    refine ⟨b.sum (fun _ a => a * c), Subtype.ext ?_⟩
    change X.coeff _ = s.val
    rw [← hb, map_finsuppSum]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only
    rw [Subsingleton.elim (g : G) 1, hc, map_mul]
  let e := RingEquiv.ofBijective (X.restrictCoeff ⊤) hb
  let D : DivRep (X.sub ⊤) := ⟨K, e.symm.toRingHom⟩
  have hu := D.isUniversal_of_bijective e.symm.bijective
  refine ⟨D, ⟨isLocallyIndicable_of_subsingleton _, hu.1, hu.2.1, ?_⟩, hu⟩
  intro L _ hn
  exact (hn ((Subgroup.eq_bot_iff_forall L).mpr fun _ _ => Subsingleton.elim _ _)).elim

end B0192
