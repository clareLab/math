module

public import B0198.Moment.Local.ResidueTopology
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment Topology Filter
open B0198.RamifiedCharacters (pow_val_add pow_val_mul)

variable {D : Datum}

theorem cyclotomic_root (K : ℕ) (g : Gal(D.L/D.F)) :
    g • rootSystem D.L K = rootSystem D.L K ^
      (PadicInt.toZModPow K (B0198.Twists.cyclotomic D.L g)).val := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero ((2 : ℕ) : D.L) := ⟨by norm_num⟩
  have : ∀ i, HasEnoughRootsOfUnity D.L (2 ^ i) := fun i => inferInstance
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  have one : ((rootSystem D.L K : D.Lˣ) : D.L) ^ 2 ^ K = 1 := by
    rw [← Units.val_pow_eq_pow_val, (rootSystem_spec D.L K).1.pow_eq_one, Units.val_one]
  exact cyclotomicCharacter.spec 2 g.toRingEquiv _ one

theorem levelForm_equivariant (d : LowDatum D) (a : SquareClass D.F) (j : ℕ)
    (g : Gal(D.L/D.F)) (x y : Residue D d.lattice (j + 3)) :
    levelForm d j (twistedAction D d.lattice (j + 3) a g x)
      (twistedAction D d.lattice (j + 3) a g y) =
      Additive.ofMul (g • (levelForm d j x y).toMul) := by
  have hT := lowDatum_stable d
  have : NeZero (2 ^ (j + 3) : ℕ) := ⟨by positivity⟩
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  change levelForm d j (twistedAction D d.lattice (j + 3) a g (toResidue D d.lattice (j + 3) x₁))
    (twistedAction D d.lattice (j + 3) a g (toResidue D d.lattice (j + 3) y₁)) =
    Additive.ofMul (g • (levelForm d j (toResidue D d.lattice (j + 3) x₁)
      (toResidue D d.lattice (j + 3) y₁)).toMul)
  unfold levelForm
  rw [twistedAction_mk hT, twistedAction_mk hT, levelBeta_mk hT, levelBeta_mk hT,
    latticeValue_twist, map_mul, pow_val_mul (rootSystem_pow j), toMul_ofMul, smul_pow',
    cyclotomic_root]

theorem twistedAction_orbit (d : LowDatum D) (a : SquareClass D.F) (k : ℕ)
    (x : Residue D d.lattice k) :
    IsLocallyConstant fun g : Gal(D.L/D.F) => twistedAction D d.lattice k a g x := by
  have hT := lowDatum_stable d
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hc : Continuous fun g : Gal(D.L/D.F) => D.ρ g x₁ :=
    D.cont.comp (continuous_id.prodMk continuous_const)
  have hr := residue_locallyConstant hT k (fun g => D.ρ g x₁) hc
    (fun g => lat_stable hT.2 g x₁.2)
  have hq := quadraticCharacter_locallyConstant (D := D) a
  have e : (fun g : Gal(D.L/D.F) => twistedAction D d.lattice k a g
      (QuotientAddGroup.mk x₁)) = fun g => ((quadraticCharacter D.L a g : ℤˣ) : ℤ) •
      toResidue D d.lattice k ⟨D.ρ g x₁, lat_stable hT.2 g x₁.2⟩ := by
    funext g
    change twistedAction D d.lattice k a g (toResidue D d.lattice k x₁) = _
    rw [twistedAction_mk hT]
    exact QuotientAddGroup.mk_zsmul _ _ _
  rw [e]
  exact hq.comp₂ hr fun (u : ℤˣ) r => ((u : ℤ)) • r

theorem pairingLaws (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) : PairingLaws d a j :=
  ⟨actionLaws (lowDatum_stable d).2 (j + 3) a, twistedAction_orbit d a (j + 3),
    levelForm_add_right d j, levelForm_add_left d j, levelForm_equivariant d a j⟩

end B0198.Moment.Local
