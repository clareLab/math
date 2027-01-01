module

public import B0199.Moment.Means.EndpointInertia
public import B0199.Moment.Means.XiModule

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Finset

variable {D : Datum} {S : Set (SpaceP D.p D.n)} {t : ℕ}

theorem xiAct_last (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (F : Gal(D.L/D.F) → PrefixRingP D S t) (g : Gal(D.L/D.F)) (X : Xi D S t) :
    (xiAct η F g X).2.2 = X.2.2 := rfl

theorem kummerTransfer_last (T : IntermediateField D.F D.L)
    [Fintype (Gal(D.L/D.F) ⧸ T.fixingSubgroup)]
    (r : Gal(D.L/D.F) ⧸ T.fixingSubgroup → Gal(D.L/D.F))
    (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (F : Gal(D.L/D.F) → PrefixRingP D S t) (x : D.L)
    (z : Xi D S t) (g : Gal(D.L/D.F)) :
    (kummerTransfer T r (xiAct η F) x z g).2.2 =
      (∑ c, kummerValue x (cosetFactor T.fixingSubgroup r g c)) * z.2.2 := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  unfold kummerTransfer corestriction
  rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [xiAct_last, Prod.smul_snd, Prod.smul_snd, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem cocycle_last_additive {η : Fin t → Gal(D.L/D.F) → ZMod D.p}
    {F : Gal(D.L/D.F) → PrefixRingP D S t} {Z : Gal(D.L/D.F) → Xi D S t}
    (hZ : IsCocycle (xiAct η F) Z) (g h : Gal(D.L/D.F)) :
    (Z (g * h)).2.2 = (Z g).2.2 + (Z h).2.2 := by
  rw [hZ g h, Prod.snd_add, Prod.snd_add, xiAct_last]

end B0199.Moment.Means
