module

public import B0198.Moment.Cube.LocalData
public import B0198.Moment.Cube.FixedPlaceTable

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

def HasLocalEntry (t₀ t₁ : ActiveTuple fr.k D.F)
    (c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1))
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k)) (v : Place D.F)
    (P : ((B0198.Cohomology.unitsModule D.F D.L).restrict (decomposition D.L v)).Two → Prop) :
    Prop :=
  ∃ Cl, Local.IsLocalInterpolant fr.d fr.k v
      (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
      (Local.differenceVector (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i))
        (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2))
      (fun ε => fr.twistAt (cubeCorner t₀ t₁ ε)) (fun ε g => c ε g.1) Cl ∧
    ∀ q Tm, Local.IsLevelStructure fr.d.lattice v
      (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
      (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) q Tm →
      P (Local.unitCochain D v (Local.levelCochain q Tm (fun g => (Z₁ g.1).2.2)
        (fun g => (Z₂ g.1).2.2) (fun g => (Z₁ g.1).1)
        (fun g => fr.cornerInterpolant c Z₁ Z₂ g.1) Cl))

variable {fr} {t₀ t₁ : ActiveTuple fr.k D.F}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem prefixDifference_fixed {spec : Specification fr}
    (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) (v : Place D.F)
    (hv : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) (i : Fin fr.k)
    (g : decomposition D.L v) : twistDifference fr.d (t₀.1 i) (t₁.1 i) g.1 = 0 := by
  have htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt (cubeCorner t₀ t₁ (fun _ => false, false,
      false)) P) (fr.primeAt (cubeCorner t₀ t₁ (fun _ => false, false, false)) Q) =
      fr.fixedPlaceTable (fr.primeAt (cubeCorner t₀ t₁ (fun _ => true, false, false)) P)
        (fr.primeAt (cubeCorner t₀ t₁ (fun _ => true, false, false)) Q) :=
    fun P Q => ((hsat _).2.1 P Q).trans ((hsat _).2.1 P Q).symm
  have h : sectionScalar fr.d (t₀.1 i) 1 g.1 = sectionScalar fr.d (t₁.1 i) 1 g.1 := by
    rcases hv with ho | ⟨p, hp, rfl⟩
    · exact fr.sectionScalar_eq_of_fixedTable htab (.inr (.inl i)) (.inr (.inr false)) _
        (Or.inl ho) (Or.inl ho) g
    · exact fr.sectionScalar_eq_of_fixedTable htab (.inr (.inl i)) (.inl ⟨p, hp⟩) _
        (Or.inr ⟨rfl, hp⟩) (Or.inr ⟨rfl, hp⟩) g
  unfold twistDifference
  rw [h, sub_self]

theorem entry_constant (hLoc : Local.ConstantLocalEntryAtLevel)
    (hS : IsEnlargedSet D (enlargedSet D)) (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 7 ≤ fr.k) (hF : fr.IsCornerFamily t₀ t₁ c ℓ) (hne : ∀ i, t₀.1 i ≠ t₁.1 i)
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
    {spec : Specification fr} (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (v : Place D.F) (hv : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) :
    fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ v fun z =>
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary z := by
  classical
  have hLD := isLocalData hS hsec hsep (by omega) hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
    hZ₁ hZ₂ v
  have hv' : IsOld (enlargedSet D) v ∨ (∃ p ∈ fr.inactive, v = .inl p) ∨
      ∃ i, v = .inl (t₀.1 i) ∨ v = .inl (t₁.1 i) := by
    rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hcond : ∀ g : decomposition D.L v, (∀ i, twistDifference fr.d (t₀.1 i) (t₁.1 i) g.1 = 0) ∧
      Z₁ g.1 = 0 ∧ Z₂ g.1 = 0 := fun g =>
    ⟨fun i => prefixDifference_fixed hsat v hv i g, hZ₁.2.2.2.2.1 v hv' g.1 g.2,
      hZ₂.2.2.2.2.1 v hv' g.1 g.2⟩
  have hagree : ∀ ε ε' (g : decomposition D.L v), c ε g.1 = c ε' g.1 := by
    intro ε ε' g
    have h1 := congrFun (congrFun (congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.1)
      (hF.2.2.1 ε)) v) g
    have h2 := congrFun (congrFun (congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.1)
      (hF.2.2.1 ε')) v) g
    simp only [CubeFrame.strictLabel, hv, ↓reduceIte] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨Cl, hCl, hz⟩ := hLoc D fr.d fr.k hk v _ _ f Z₁ Z₂ _ _ _ hLD hcond hagree
  exact ⟨Cl, hCl, hz⟩

end CubeFrame

end B0198.Moment.Cube
