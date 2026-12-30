module

public import B0194.Rank.AmenableExtensions
public import B0194.Rank.RelativeApproximation

@[expose] public noncomputable section

namespace B0194

universe u v

theorem ClassB.of_injective {G : Type (max u v)} {H : Type v} [Group G] [Group H]
    {f : G →* H} (hf : Function.Injective f) (h : ClassB H) : ClassB G := by
  apply ClassB.extensions.{u,v} h G f
  intro P _ h1 _ _ _ _
  apply h1
  exact ⟨fun x y => Subtype.ext (hf ((show f x = 1 from x.property).trans
    (show f y = 1 from y.property).symm))⟩

theorem ClassB.transfer_kernel {G : Type (max u v)} {H : Type v} [Group G] [Group H]
    (h : ClassB H) (f : G →* H) : RankTransfer f.ker :=
  ClassB.rankTransfer (ClassB.of_injective.{u,v} (QuotientGroup.kerLift_injective f) h)

theorem twists_of_classB_range {G : Type u} [Group G] {d : ℕ}
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (h : ClassB π.range) : Twists π := by
  have ht := ClassB.transfer_kernel.{u,0} h π.rangeRestrict
  exact ht.twists π (twists_of_trivial _ fun x =>
    congrArg Subtype.val (show π.rangeRestrict x = 1 from x.property))

end B0194
