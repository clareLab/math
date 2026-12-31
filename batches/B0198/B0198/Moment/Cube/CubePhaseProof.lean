module

public import B0198.Moment.Cube.EndpointEntry
public import B0198.Moment.Cube.Conditions
public import B0198.Moment.Cube.SeparatingSet

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum}

namespace CubeFrame

variable {fr : CubeFrame D}

theorem exists_corner_representative (hinj : StrictLabelInjective) {spec : Specification fr}
    {t : ActiveTuple fr.k D.F} (h : fr.SatisfiesFixed spec t) (hk : 2 ≤ fr.k)
    {ℓ : fr.StrictLabel (fr.k + 1)} (hℓ : ℓ ∈ spec.lifts) :
    ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt t), fr.strictLabel (fr.k + 1) t c = ℓ ∧
      (∀ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c g) = fr.d.column g) ∧
      (∀ i, residueMap D fr.d.lattice (fr.k + 1) 2 (c (selTau D.L (t.1 i))) =
        spec.column.2.2.1 i) ∧
      residueMap D fr.d.lattice (fr.k + 1) 2 (c (selTau D.L t.2.1)) = spec.column.2.2.2.1 ∧
      residueMap D fr.d.lattice (fr.k + 1) 2 (c (selTau D.L t.2.2)) = spec.column.2.2.2.2 ∧
      ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (c g) =
        fr.labelledRepresentative t 3 spec.label g := by
  obtain ⟨hadm, -, c₂, -, hl₂, hcol, -, c₃, hc₃, hl₃, h32, hlift⟩ := h
  obtain ⟨c, hc, hl, h3⟩ := hlift ℓ hℓ
  have e2 : ∀ g, residueMap D fr.d.lattice (fr.k + 1) 2 (c g) = c₂ g := by
    intro g
    rw [← residueMap_comp (j := fr.k + 1) (l := 3) (m := 2) (by omega) (by norm_num), h3, h32]
  have hspec := Classical.epsilon_spec (p := fun θ => θ ∈ representatives fr.d 3 (fr.twistAt t) ∧
    fr.strictLabel 3 t θ = spec.label) ⟨c₃, hc₃, hl₃⟩
  have hlr : fr.labelledRepresentative t 3 spec.label = c₃ :=
    hinj D fr t 3 (by norm_num) hadm _ hspec.1 _ hc₃ (hspec.2.trans hl₃.symm)
  refine ⟨c, hc, hl, fun g => ?_, fun i => ?_, ?_, ?_, fun g => ?_⟩
  · rw [← residueMap_comp (j := fr.k + 1) (l := 2) (m := 1) (by omega) (by norm_num), e2,
      hcol]
  · rw [e2, ← hl₂]
    rfl
  · rw [e2, ← hl₂]
    rfl
  · rw [e2, ← hl₂]
    rfl
  · rw [hlr, h3]

end CubeFrame

theorem cubePhase_of (hTame : Local.TameGeneratorVanishing)
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hinj : StrictLabelInjective) (hAP : Local.AdmissiblePhase)
    (hα : Local.ConstantLocalEntryAtLevel) (hδ : Local.UnramifiedLocalEntryAtLevel)
    (hγ : Local.PrefixPlaceEntryFrobenius) (hβ : Local.EndpointEntryFrobenius) :
    CubePhase := by
  intro D fr spec t₀ t₁ f Z₁ Z₂ F₀ hk hfirst hlifts hne hneA hneB hsat hf hZ₁ hZ₂ hF₀ hRP
  have hS := hbig D
  have hsd := hsec D fr.d
  have hsep := isSeparating_separatingSet hTame hS fr.d fr.inactive
  obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hlifts
  choose c hc hℓ hcol hlab2 hA2 hB2 hc₃ using fun ε =>
    CubeFrame.exists_corner_representative hinj (hsat ε) (by omega) hmem
  have hF : fr.IsCornerFamily t₀ t₁ c ℓ := ⟨fun ε => (hsat ε).1, hc, hℓ, hcol⟩
  have hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2 := by
    intro i
    apply mem_powerMultiples_of_residueMap (by omega)
    have h1 : residueMap D fr.d.lattice (fr.k + 1) 2
        (c (fun _ => false, false, false) (selTau D.L (t₀.1 i))) = spec.column.2.2.1 i :=
      hlab2 _ i
    have h2 : c (fun _ => false, false, false) (selTau D.L (t₀.1 i)) = ℓ.2.2.1 i :=
      congrFun (congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.2.1) (hℓ _)) i
    rw [← h2, h1]
    exact (hfirst.1 i).1.2.1
  have hxA : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.1 = spec.column.2.2.2.1 := by
    have h2 : c (fun _ => false, false, false) (selTau D.L t₀.2.1) = ℓ.2.2.2.1 :=
      congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.2.2.1) (hℓ _)
    rw [← h2]
    exact hA2 _
  have hxB : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.2 = spec.column.2.2.2.2 := by
    have h2 : c (fun _ => false, false, false) (selTau D.L t₀.2.2) = ℓ.2.2.2.2 :=
      congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.2.2.2) (hℓ _)
    rw [← h2]
    exact hB2 _
  exact CubeFrame.cube_phase_of_entries hAP hRP hα hδ hS hsd hsep hk hF hne hneA hneB hlab _ _
    hxA hxB f hf Z₁ Z₂ hZ₁ hZ₂ hsat hc₃ F₀ hF₀
    (fun i lam => CubeFrame.entry_prefix hγ hS hsd hsep hk hF hne hneA hneB hlab _ _ hxA hxB f hf
      Z₁ Z₂ hZ₁ hZ₂ hsat hfirst i lam)
    (fun lam => CubeFrame.entry_endpoint_first hβ hS hsd hsep hk hF hne hneA hneB hlab _ _ hxA hxB
      f hf Z₁ Z₂ hZ₁ hZ₂ hsat hfirst lam)
    (fun lam => CubeFrame.entry_endpoint_second hβ hS hsd hsep hk hF hne hneA hneB hlab _ _ hxA
      hxB f hf Z₁ Z₂ hZ₁ hZ₂ hsat hfirst lam)

end B0198.Moment.Cube
