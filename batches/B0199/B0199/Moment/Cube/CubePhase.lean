module

public import B0199.Moment.Cube.GlobalLiftExists
public import B0199.Moment.Cube.CubeTopDifference
public import B0199.Moment.Cube.CubeDataOfCube

public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

theorem Shape.cube_globalLift (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hsep : SeparatingSetSpec) (hbox : Algebra.BoxDivisibilityCore)
    (hdef : Algebra.DefectDivisibility) (hpu : Algebra.PrefixUniquenessAbstract)
    (hOC : Algebra.OperatorCoefficients) {D : Datum} {d : LowDatum D} {m : ℕ}
    (fr : Shape D d m) {spec : fr.Specification} {t₀ t₁ : ActiveTuple m D.F}
    {K : ControlData D d m} {Q : CubeData D d m} (hm : 3 ≤ m) (hne : ∀ s, t₀ s ≠ t₁ s)
    (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) (h1 : Q.inactive = fr.inactive)
    (h2 : ∀ s ν, Q.cand s ν = if ν then t₁ s else t₀ s)
    (h6 : ∀ ε, Q.χ ε = fr.twistAt (cubeCorner t₀ t₁ ε))
    (hℓ : ∃ ℓ ∈ spec.lifts, ∀ ε, fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) (Q.c ε) = ℓ ∧
      ∀ g, residueMap D d.lattice (show 2 ≤ m - 1 by omega) (Q.c ε g) =
        fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column g)
    (hKQ : IsControlP Q ↑fr.separators K) :
    ∃ (M : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2)) (C : Gal(D.L/D.F) → BoolVal D m),
      IsGlobalLift Q { K with mixed := M } C ∧ ValueHyp Q C { K with mixed := M } := by
  obtain ⟨ℓ, -, hℓ⟩ := hℓ
  have hsec := (hsecs D d).2.2.2.2.1
  refine exists_globalLift hT hS hL hζ hbox hpu hOC Q ?_ hKQ ?_ ?_ ?_
  · rw [h1]
    exact ((hsep D d).choose_spec fr.inactive).1
  · intro g hg ε
    have a := congrArg (fun l : fr.StrictLabel (m - 1) => l.1 ⟨g, hg⟩) (hℓ ε).1
    have b := congrArg (fun l : fr.StrictLabel (m - 1) => l.1 ⟨g, hg⟩) (hℓ fun _ => false).1
    exact a.trans b.symm
  · intro g
    refine (fr.cube_mobius_eq_zero hT hsecs hS hL hsep hbox hdef hm hne hsat ℓ Q.c
      (fun ε => ⟨?_, (hℓ ε).1⟩) Q.c_column).1 g
    rw [← h6 ε]
    exact Q.c_mem ε
  · intro q hq hqZ ε hqc k hk
    rw [h6 ε]
    exact fr.twistAt_inertia _ hsec (hsat ε).1 hq (by rwa [h1] at hqZ)
      (fun s e => hqc s (e.trans (h2 s (ε s)).symm)) hk

theorem cubePhaseP_of (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hsep : SeparatingSetSpec) (hPC : PrefixControlP)
    (hbox : Algebra.BoxDivisibilityCore) (hdef : Algebra.DefectDivisibility)
    (hpu : Algebra.PrefixUniquenessAbstract) (hOC : Algebra.OperatorCoefficients)
    (hBC : Algebra.BooleanCoefficients) (hBR : Algebra.BooleanExpansion)
    (hCI : Algebra.CochainIdentity) (hAP : Local.AdmissiblePhaseP)
    (hLE : Local.LocalEntriesControlP) : CubePhaseP := by
  intro D d m fr spec t₀ t₁ K c F₀ hm hpar hne hsat hK hF₀
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, ⟨ℓ, hℓmem, hℓ⟩, hKQ⟩ :=
    fr.exists_control hT hsecs hS hL hζ hcols hsep hm hpar hne hsat hK
  obtain ⟨M, C, hGL, hRH⟩ := fr.cube_globalLift hT hsecs hS hL hζ hsep hbox hdef hpu hOC hm hne
    hsat h1 h2 h6 ⟨ℓ, hℓmem, hℓ⟩ hKQ
  have hK' : IsControlP Q ↑fr.separators { K with mixed := M } := hKQ
  obtain ⟨hkind, hcolB⟩ :=
    cube_places hT hsecs hS hPC hm hne hsat hK' h1 h2 h4 h6 ⟨ℓ, fun ε => (hℓ ε).1⟩
  have hrep : ∀ ε, fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column ∈
      representatives D d.lattice 2 (Q.χ ε) := by
    intro ε
    obtain ⟨τ, hτ, hlab, -⟩ := (hsat ε).2.2.2.2.2.2.2.2.2.2.2
    rw [h6]
    exact (fr.labelledRep_spec _ 2 spec.column ⟨τ, hτ, hlab⟩).1
  have key := cube_phase_of_entries hOC hBC hBR hCI hAP hLE hK' hGL hRH hkind hcolB
    (fun ε => fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column) (fun ε g => (hℓ ε).2 g)
    hrep c F₀ hF₀
  have hzB : Q.zB = fr.cubeZB spec := by
    simp only [CubeData.zB, Shape.cubeZB, h3, h5]
  simp only [h6] at key
  rw [key, hzB]
  simp only [CubeData.secondEnd, h2, ite_true, Bool.false_eq_true, ite_false]
  rfl

end B0199.Moment.Cube
