module

public import B0198.Moment.Cube.CocycleCoefficients

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum}

namespace CubeFrame

variable {fr : CubeFrame D}

theorem twistDifference_mul (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {p q : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hq : q ∉ enlargedSet D) (g h : Gal(D.L/D.F)) :
    twistDifference fr.d p q (g * h) = twistDifference fr.d p q g + twistDifference fr.d p q h := by
  unfold twistDifference
  rw [(sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp) hp).2.1,
    (sectionScalar_spec fr.d hsec q (odd_of_not_mem_enlargedSet hS hq) hq).2.1]
  ring

theorem isLocallyConstant_twistDifference (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {p q : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hq : q ∉ enlargedSet D) :
    IsLocallyConstant (twistDifference fr.d p q) :=
  IsLocallyConstant.comp₂ (sectionScalar_spec fr.d hsec q (odd_of_not_mem_enlargedSet hS hq) hq).1
    (sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp) hp).1 fun a b => a - b

variable {t₀ t₁ : ActiveTuple fr.k D.F}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem isLocalData (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 1 ≤ fr.k) (hF : fr.IsCornerFamily t₀ t₁ c ℓ) (hne : ∀ i, t₀.1 i ≠ t₁.1 i)
    (hneA : t₀.2.1 ≠ t₁.2.1) (hneB : t₀.2.2 ≠ t₁.2.2)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2)
    (xA xB : Residue D fr.d.lattice 2)
    (hxA : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.1 = xA)
    (hxB : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.2 = xB)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ₁ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.1 t₁.2.1 (fr.halfResidue xA) Z₁)
    (hZ₂ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.2 t₁.2.2 (fr.halfResidue xB) Z₂)
    (v : Place D.F) :
    Local.IsLocalData fr.d fr.k v (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
      (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f Z₁ Z₂
      (fun ε => fr.twistAt (cubeCorner t₀ t₁ ε)) (fun ε g => c ε g.1)
      (fun g => fr.cornerInterpolant c Z₁ Z₂ g.1) := by
  have hF' := hF
  obtain ⟨hadm, hc, hℓ, hcol⟩ := hF
  have hdiv := fun y => fr.corner_divisibility hS hsec hsep t₀ t₁ hadm c hc ℓ hℓ hcol y
  have h0 := hadm (fun _ => false, false, false)
  have h1 := hadm (fun _ => true, false, false)
  have hp0 : ∀ i, t₀.1 i ∉ enlargedSet D := fun i => not_mem_enlargedSet_of_mem_candidates (h0.1 i)
  have hp1 : ∀ i, t₁.1 i ∉ enlargedSet D := fun i => not_mem_enlargedSet_of_mem_candidates (h1.1 i)
  have hu : (fun g => (Z₁ g).2.2) = twistDifference fr.d t₀.2.1 t₁.2.1 := funext hZ₁.2.2.1
  have ha : (fun g => (Z₂ g).2.2) = twistDifference fr.d t₀.2.2 t₁.2.2 := funext hZ₂.2.2.1
  have hcont := continuous_subtype_val (p := fun g => g ∈ decomposition D.L v)
  refine ⟨fun i => ?_, hf.1.comp_continuous hcont, hZ₁.1.comp_continuous hcont,
    hZ₂.1.comp_continuous hcont, fun g h i => ?_, fun g h => hf.2.1 g.1 h.1,
    fun g h => hZ₁.2.1 g.1 h.1, fun g h => hZ₂.2.1 g.1 h.1, fun ε => (hc ε).2.2 v,
    fun ε g => ?_, ?_, fun ε g => ?_, fun g e => ?_, fun g e => ?_, fun g e => ?_⟩
  · exact (isLocallyConstant_twistDifference hS hsec (hp0 i) (hp1 i)).comp_continuous hcont
  · exact twistDifference_mul hS hsec (hp0 i) (hp1 i) g.1 h.1
  · rw [hu, ha]
    exact cubeCorner_character hS hsec hadm ε g.1
  · exact (isLocallyConstant_interpolantOf _ _ c Z₁ Z₂ (fun ε => (hc ε).1) hZ₁.1
      hZ₂.1).comp_continuous hcont
  · exact specialization_interpolantOf (by omega) _ _ _ (hdiv g.1) ε
  · change residueMap D fr.d.lattice 2 1 (residueMap D fr.d.lattice (fr.k + 4) 2
      (sliceSum (fr.cornerInterpolant c Z₁ Z₂ g.1) e)) = f g.1 e
    rw [residueMap_comp (by omega) (by omega)]
    exact prefix_coefficient hS hsec hsep hk t₀ t₁ hadm hne c hc ℓ hℓ hcol hlab f hf Z₁ Z₂ g.1 e
  · change residueMap D fr.d.lattice 2 1 (residueMap D fr.d.lattice (fr.k + 4) 2
      (sliceA (fr.cornerInterpolant c Z₁ Z₂ g.1) e)) = _
    rw [residueMap_comp (by omega) (by omega)]
    exact coefficient_first hS hsec hsep hk hF' hne hneA hlab xA hxA f hf Z₁ Z₂ hZ₁ hZ₂.1 g.1 e
  · change residueMap D fr.d.lattice 2 1 (residueMap D fr.d.lattice (fr.k + 4) 2
      (sliceB (fr.cornerInterpolant c Z₁ Z₂ g.1) e)) = _
    rw [residueMap_comp (by omega) (by omega)]
    exact coefficient_second hS hsec hsep hk hF' hne hneB hlab xB hxB f hf Z₁ Z₂ hZ₂ hZ₁.1 g.1 e

end CubeFrame

end B0198.Moment.Cube
