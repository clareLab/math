module

public import B0199.Moment.Cube.MissingCornerLifts
public import B0199.Moment.Cube.SeparatingSet

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

namespace Shape

variable {d : LowDatum D} {m : ℕ} (fr : Shape D d m)

theorem cube_mobius_eq_zero (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hsep : SeparatingSetSpec)
    (hbox : Algebra.BoxDivisibilityCore) (hdef : Algebra.DefectDivisibility)
    {spec : fr.Specification} {t₀ t₁ : ActiveTuple m D.F} (hm : 3 ≤ m)
    (hne : ∀ s, t₀ s ≠ t₁ s) (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (ℓ : fr.StrictLabel (m - 1))
    (c : Cube (Position m) → Gal(D.L/D.F) → Residue D d.lattice (m - 1))
    (hc : ∀ ε, c ε ∈ representatives D d.lattice (m - 1) (fr.twistAt (cubeCorner t₀ t₁ ε)) ∧
      fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) (c ε) = ℓ)
    (hcol : ∀ ε g, residueMap D d.lattice (show 1 ≤ m - 1 by omega) (c ε g) = d.column g) :
    (∀ g, mobius (fun ε => c ε g) univ = 0) ∧
      ∀ s g, mobius (fun ε => c ε g) (univ.erase s) = 0 := by
  have h2 : 2 ≤ m - 1 := by omega
  have hsat' : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε) :=
    fun ε _ => hsat ε
  let τ : Cube (Position m) → Gal(D.L/D.F) → Residue D d.lattice 2 :=
    fun ε g => residueMap D d.lattice h2 (c ε g)
  have hτ : ∀ ε, ε ≠ (fun _ => true) → ∀ g,
      residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ ε g) = d.column g := by
    intro ε _ g
    simp only [τ]
    rw [residueMap_residueMap]
    exact hcol ε g
  have hlift := fr.lift_top hT hsecs hS hL hsep hbox hdef hm hne hsat' τ hτ ℓ c
    (fun ε => (hc ε).1.1) (fun ε _ => hc ε) h2 (fun _ _ _ => rfl)
  obtain ⟨hrep, hlab, -, hface⟩ := hlift
  have hc1 : c (fun _ => true) ∈ representatives D d.lattice (m - 1) (fr.twistAt t₁) := by
    have h := (hc fun _ => true).1
    rwa [cubeCorner_true] at h
  have hl1 : fr.strictLabel (m - 1) t₁ (c fun _ => true) = ℓ := by
    have h := (hc fun _ => true).2
    rwa [cubeCorner_true] at h
  have hinj := strictLabelInjective_of_tame hT hsecs hS hL hsep
  have e := hinj D d m fr t₁ (m - 1) (by omega) (fr.admissible_top hm hsat') _ hrep
    (c fun _ => true) hc1 (hlab.trans hl1.symm)
  refine ⟨fun g => ?_, hface⟩
  have h := congrFun e g
  simp only at h
  exact sub_eq_self.mp h
end Shape

end B0199.Moment.Cube
