module

public import B0198.Moment.Local.PairingLawsProof

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment Topology Filter
open B0198.RamifiedCharacters (pow_val_add pow_val_mul)

variable {D : Datum}

theorem localTwist_eq (a : SquareClass D.F) (v : Place D.F) (g : decomposition D.L v)
    (z : Space D.n) :
    localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype) g z =
      ((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) • D.ρ g.1 z := by
  change ((((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) : ℚ_[2]) • D.ρ g.1) z = _
  rw [LinearMap.smul_apply, Int.cast_smul_eq_zsmul]

theorem localAllowed_crossed (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F)
    {x : decomposition D.L v → Residue D d.lattice k} (hx : x ∈ localAllowed d k a v) :
    IsLocallyConstant x ∧
      ∀ g h, x (g * h) = x g + twistedAction D d.lattice k a g.1 (x h) := by
  have hT := lowDatum_stable d
  obtain ⟨u, -, -, hu, hxu⟩ := hx
  have hx' : x = fun g => toResidue D d.lattice k ⟨u.1 g, hu g⟩ := funext hxu
  subst hx'
  refine ⟨residue_locallyConstant hT k _ u.2.1 hu, fun g h => ?_⟩
  dsimp only
  rw [twistedAction_mk hT]
  change toResidue D d.lattice k ⟨u.1 (g * h), hu (g * h)⟩ =
    toResidue D d.lattice k (⟨u.1 g, hu g⟩ + ((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) •
      ⟨D.ρ g.1 (u.1 h), lat_stable hT.2 g.1 (hu h)⟩)
  congr 1
  apply Subtype.ext
  change u.1 (g * h) = u.1 g + ((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) • D.ρ g.1 (u.1 h)
  rw [u.2.2 g h, localTwist_eq]

theorem allowedGroup_crossed (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F)
    (hl : ActionLaws d.lattice k a)
    {x : decomposition D.L v → Residue D d.lattice k} (hx : x ∈ allowedGroup d k a v) :
    IsLocallyConstant x ∧
      ∀ g h, x (g * h) = x g + twistedAction D d.lattice k a g.1 (x h) := by
  have neg (g : Gal(D.L/D.F)) (y : Residue D d.lattice k) :
      twistedAction D d.lattice k a g (-y) = -twistedAction D d.lattice k a g y := by
    rw [eq_neg_iff_add_eq_zero, ← hl.2.2.2, neg_add_cancel, hl.2.2.1]
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact localAllowed_crossed d k a v hy
  | zero => exact ⟨IsLocallyConstant.const 0, fun g h => by simp [hl.2.2.1]⟩
  | add y z _ _ hy hz =>
    refine ⟨hy.1.add hz.1, fun g h => ?_⟩
    simp only [Pi.add_apply, hy.2, hz.2, hl.2.2.2]
    abel
  | neg y _ hy =>
    refine ⟨hy.1.neg, fun g h => ?_⟩
    simp only [Pi.neg_apply, hy.2, neg]
    abel

end B0198.Moment.Local
