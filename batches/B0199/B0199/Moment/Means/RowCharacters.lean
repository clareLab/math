module

public import B0199.Moment.Means.Reversal
public import B0199.Moment.Means.RowValues
public import B0199.Moment.Means.ModulusNorm

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

theorem rowCharactersConditional : RowCharactersConditional := by
  intro hrec htame hgen hun hsec hbig hζ hlat hcol D d act dact RM RD Allowed
  have hp : 2 ≤ D.p := (Fact.out : D.p.Prime).two_le
  obtain ⟨C, hC⟩ := modulus_norm_le D.F D.p hp (enlargedSet D)
  refine ⟨?_, ?_, C, fun T _ _ _ q Z _ hZ => hC T q Z hZ⟩
  · intro q q' q₁ q₁' l l₁ m m₁ hq hq' hq₁ hq₁' h1 h2 h3 h4 hl hl₁ hm hm₁ hD hM φ hφ φ' hφ'
      φ₁ hφ₁ φ₁' hφ₁'
    exact reversal hrec htame hgen hun hsec hbig hζ hlat hcol d q q' q₁ q₁' l l₁ m m₁ hq hq' hq₁
      hq₁' h1 h2 h3 h4 hl hl₁ hm hm₁ hD hM φ hφ φ' hφ' φ₁ hφ₁ φ₁' hφ₁'
  · intro qi qj li lj mi mj γi γj hqi hqj _ hli hlj hmi hmj
    exact row_values hgen hsec hbig hζ hlat hcol d qi qj li lj mi mj γi γj hqi hqj hli hlj hmi hmj

end B0199.Moment.Means
