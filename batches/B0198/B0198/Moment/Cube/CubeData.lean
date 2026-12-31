module

public import B0198.Moment.Cube.LocalData
public import B0198.Moment.Cube.GlobalCochain

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum}

namespace CubeFrame

variable {fr : CubeFrame D} {t₀ t₁ : ActiveTuple fr.k D.F}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem isCubeData (hS : IsEnlargedSet D (enlargedSet D))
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
    (hZ₂ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.2 t₁.2.2 (fr.halfResidue xB) Z₂) :
    IsCubeData fr.d fr.k (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
      (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f Z₁ Z₂
      (fun ε => fr.twistAt (cubeCorner t₀ t₁ ε)) c (fr.cornerInterpolant c Z₁ Z₂) := by
  have hF' := hF
  obtain ⟨hadm, hc, hℓ, hcol⟩ := hF
  have hdiv := fun y => fr.corner_divisibility hS hsec hsep t₀ t₁ hadm c hc ℓ hℓ hcol y
  have h0 := hadm (fun _ => false, false, false)
  have h1 := hadm (fun _ => true, false, false)
  have hp0 : ∀ i, t₀.1 i ∉ enlargedSet D := fun i => not_mem_enlargedSet_of_mem_candidates (h0.1 i)
  have hp1 : ∀ i, t₁.1 i ∉ enlargedSet D := fun i => not_mem_enlargedSet_of_mem_candidates (h1.1 i)
  have hu : (fun g => (Z₁ g).2.2) = twistDifference fr.d t₀.2.1 t₁.2.1 := funext hZ₁.2.2.1
  have ha : (fun g => (Z₂ g).2.2) = twistDifference fr.d t₀.2.2 t₁.2.2 := funext hZ₂.2.2.1
  refine ⟨fun i => isLocallyConstant_twistDifference hS hsec (hp0 i) (hp1 i), hf.1, hZ₁.1,
    hZ₂.1, fun g h i => twistDifference_mul hS hsec (hp0 i) (hp1 i) g h, hf.2.1, hZ₁.2.1,
    hZ₂.2.1, hc, fun ε g => ?_,
    isLocallyConstant_interpolantOf _ _ c Z₁ Z₂ (fun ε => (hc ε).1) hZ₁.1 hZ₂.1,
    fun ε g => specialization_interpolantOf (by omega) _ _ _ (hdiv g) ε, fun g e => ?_,
    fun g e => ?_, fun g e => ?_⟩
  · unfold Local.localVector
    rw [hu, ha]
    exact cubeCorner_character hS hsec hadm ε g
  · change residueMap D fr.d.lattice 2 1 (residueMap D fr.d.lattice (fr.k + 4) 2
      (sliceSum (fr.cornerInterpolant c Z₁ Z₂ g) e)) = f g e
    rw [residueMap_comp (by omega) (by omega)]
    exact prefix_coefficient hS hsec hsep hk t₀ t₁ hadm hne c hc ℓ hℓ hcol hlab f hf Z₁ Z₂ g e
  · change residueMap D fr.d.lattice 2 1 (residueMap D fr.d.lattice (fr.k + 4) 2
      (sliceA (fr.cornerInterpolant c Z₁ Z₂ g) e)) = _
    rw [residueMap_comp (by omega) (by omega)]
    exact coefficient_first hS hsec hsep hk hF' hne hneA hlab xA hxA f hf Z₁ Z₂ hZ₁ hZ₂.1 g e
  · change residueMap D fr.d.lattice 2 1 (residueMap D fr.d.lattice (fr.k + 4) 2
      (sliceB (fr.cornerInterpolant c Z₁ Z₂ g) e)) = _
    rw [residueMap_comp (by omega) (by omega)]
    exact coefficient_second hS hsec hsep hk hF' hne hneB hlab xB hxB f hf Z₁ Z₂ hZ₂ hZ₁.1 g e

end CubeFrame

end B0198.Moment.Cube
