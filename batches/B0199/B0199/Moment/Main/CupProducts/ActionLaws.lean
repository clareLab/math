module

public import B0199.Moment.Defs
public import B0199.Moment.Main.CupProducts.RowCharacter

@[expose] public section

noncomputable section

namespace B0199.Moment.CupProducts

open B0199.Moment B0199.Cyclic

variable (D : Datum) (T : Set (SpaceP D.p D.n))

theorem residueAct_mk (k : ℕ) (g : Gal(D.L/D.F)) (y : Lat D T) :
    residueAct D T k g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨D.ρ g y, lat_rho D T g y y.2⟩ := rfl

theorem residueAct_distrib (k : ℕ) :
    IsDistribAction (fun g (x : Residue D T k) => residueAct D T k g x) := by
  refine ⟨fun x => ?_, fun g h x => ?_, fun g x y => map_add _ x y⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [residueAct_mk]
    congr 1
    apply Subtype.ext
    simp
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [residueAct_mk]
    congr 1
    apply Subtype.ext
    simp

theorem cyclotomicModP_character : IsCharacter (cyclotomicModP D) := by
  refine ⟨?_, fun g h => ?_⟩
  · unfold cyclotomicModP cyclotomicP
    have e : (1 : Gal(D.L/D.F)).toRingEquiv = 1 := rfl
    rw [e, map_one, Units.val_one, map_one]
  · unfold cyclotomicModP cyclotomicP
    have e : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
    rw [e, map_mul, Units.val_mul, map_mul]

theorem dualAction_apply (g : Gal(D.L/D.F)) (l : Residue D T 1 →+ ZMod D.p)
    (x : Residue D T 1) :
    dualAction D T g l x = cyclotomicModP D g * l (residueAct D T 1 g⁻¹ x) := rfl

theorem isDualCocycle_of_dualAction (w : Gal(D.L/D.F) → (Residue D T 1 →+ ZMod D.p))
    (hw : ∀ g h, w (g * h) = w g + dualAction D T g (w h)) :
    IsDualCocycle (fun g (x : Residue D T 1) => residueAct D T 1 g x) (cyclotomicModP D) w := by
  intro g h x
  rw [hw g h, AddMonoidHom.add_apply, dualAction_apply]

theorem isCocycle_of_residueAct (k : ℕ) (u : Gal(D.L/D.F) → Residue D T k)
    (hu : ∀ g h, u (g * h) = u g + residueAct D T k g (u h)) :
    IsCocycle (fun g (x : Residue D T k) => residueAct D T k g x) u := hu

end B0199.Moment.CupProducts
