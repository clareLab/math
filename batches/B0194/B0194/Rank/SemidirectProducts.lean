module

public import B0194.Rank.IndicableProducts
public import B0194.Groups.SemidirectExtension

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct
open scoped Classical

variable {N G : Type*} [Group N] [Group G]

theorem uniqueProds_semidirect [UniqueProds N] [UniqueProds G] (φ : G →* MulAut N) :
    UniqueProds (N ⋊[φ] G) := by
  constructor
  intro A B ha hb
  obtain ⟨x, hx, y, hy, hu⟩ := UniqueProds.uniqueMul_of_nonempty
    (ha.image SemidirectProduct.right) (hb.image SemidirectProduct.right)
  obtain ⟨a, ha', hax⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb', hby⟩ := Finset.mem_image.mp hy
  let C := A.filter fun z => z.right = x
  let D := B.filter fun z => z.right = y
  have hc : C.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha', hax⟩⟩
  have hd : D.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb', hby⟩⟩
  obtain ⟨p, hp, q, hq, hv⟩ := UniqueProds.uniqueMul_of_nonempty
    (hc.image SemidirectProduct.left) (hd.image fun z => φ x z.left)
  obtain ⟨u, hcu, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v, hdv, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hau, hux⟩ := Finset.mem_filter.mp hcu
  obtain ⟨hbv, hvy⟩ := Finset.mem_filter.mp hdv
  refine ⟨u, hau, v, hbv, ?_⟩
  intro i j hi hj he
  have hr : i.right * j.right = x * y := by
    rw [← hux, ← hvy]
    exact congrArg SemidirectProduct.right he
  obtain ⟨hi', hj'⟩ := hu (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj) hr
  have hl := congrArg SemidirectProduct.left he
  rw [mul_left, mul_left, hi', hux] at hl
  obtain ⟨h1, h2⟩ := hv (Finset.mem_image_of_mem _ (show i ∈ C from
    Finset.mem_filter.mpr ⟨hi, hi'⟩)) (Finset.mem_image_of_mem _ (show j ∈ D from
    Finset.mem_filter.mpr ⟨hj, hj'⟩)) hl
  exact ⟨SemidirectProduct.ext h1 (hi'.trans hux.symm),
    SemidirectProduct.ext ((φ x).injective h2) (hj'.trans hvy.symm)⟩

theorem uniqueProds_extension [UniqueProds G] : UniqueProds (SemidirectExtension.Extension G) :=
  uniqueProds_semidirect _

end B0194
