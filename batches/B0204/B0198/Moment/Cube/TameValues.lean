module

public import B0198.Moment.Cube.SliceCoefficients

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum}

namespace CubeFrame

variable {fr : CubeFrame D}

theorem cubeCorner_bit (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t₀ t₁ : ActiveTuple fr.k D.F}
    (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε)) (ε : Local.Corner fr.k)
    (g : Gal(D.L/D.F)) :
    quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) g =
      quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false))) g +
        cornerBit ε (Local.differenceVector (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i))
          (twistDifference fr.d t₀.2.1 t₁.2.1) (twistDifference fr.d t₀.2.2 t₁.2.2) g) := by
  have hterm : ∀ (b : Bool) (p q : PrimeIdeal D.F), sectionScalar fr.d (if b then q else p) 1 g =
      sectionScalar fr.d p 1 g + if b then twistDifference fr.d p q g else 0 := by
    intro b p q
    unfold twistDifference
    cases b <;> simp
  rw [fr.twistAt_spec hS hsec _ (hadm ε), fr.twistAt_spec hS hsec _ (hadm _)]
  simp only [cubeCorner, hterm, Finset.sum_add_distrib, Bool.false_eq_true, ↓reduceIte,
    cornerBit, Local.differenceVector]
  ring

theorem cubeCorner_character (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t₀ t₁ : ActiveTuple fr.k D.F}
    (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε)) (ε : Local.Corner fr.k)
    (g : Gal(D.L/D.F)) :
    ((quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) g : ℤˣ) : ℤ) =
      ((quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false))) g :
        ℤˣ) : ℤ) *
      Local.cornerSign ε (Local.differenceVector (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i))
        (twistDifference fr.d t₀.2.1 t₁.2.1) (twistDifference fr.d t₀.2.2 t₁.2.2) g) := by
  rw [quadraticCharacter_coe, quadraticCharacter_coe, cornerSign_eq]
  change parity _ = parity _ * parity _
  rw [cubeCorner_bit hS hsec hadm ε g, parity_add]

theorem cornerPrime_injective {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) :
    Function.Injective (positionPrime t) := by
  intro y y' h
  have h' : fr.primeAt t (.inr y) = fr.primeAt t (.inr y') := by
    rw [fr.primeAt_inr, fr.primeAt_inr, h]
  exact Sum.inr_injective (ht.2.2.2.1 h')

variable {t₀ t₁ : ActiveTuple fr.k D.F} {m : ℕ}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice m} {ℓ : fr.StrictLabel m}

theorem tame_zero (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε))
    (hc : ∀ ε, c ε ∈ representatives fr.d m (fr.twistAt (cubeCorner t₀ t₁ ε)))
    {q : PrimeIdeal D.F} (hqS : q ∉ enlargedSet D) (hqI : q ∉ fr.inactive) (ε : Local.Corner fr.k)
    (hne : ∀ y, positionPrime (cubeCorner t₀ t₁ ε) y ≠ q) : c ε (selTau D.L q) = 0 := by
  have hq2 := odd_of_not_mem_enlargedSet hS hqS
  have hχ := fr.quadraticCharacter_twistAt_selTau hS hsec _ (hadm ε) q hq2 hqS hqI
    (fun i e => hne (.inl i) e.symm) (fun e => hne (.inr false) e.symm)
    (fun e => hne (.inr true) e.symm)
  exact representative_inertia_eq_zero fr.d m _ (hc ε) q (fun h => hqS (hS.1 h))
    (selTau_spec (L := D.L) q hq2).1 hχ

theorem tame_label (hℓ : ∀ ε, fr.strictLabel m (cubeCorner t₀ t₁ ε) (c ε) = ℓ)
    {q : PrimeIdeal D.F} (ε : Local.Corner fr.k) {y : Fin fr.k ⊕ Bool}
    (hy : positionPrime (cubeCorner t₀ t₁ ε) y = q) : c ε (selTau D.L q) = labelAt fr ℓ y := by
  rw [← hy]
  exact fr.strictLabel_position (hℓ ε) y

theorem tame_eq_of_agree (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε))
    (hc : ∀ ε, c ε ∈ representatives fr.d m (fr.twistAt (cubeCorner t₀ t₁ ε)))
    (hℓ : ∀ ε, fr.strictLabel m (cubeCorner t₀ t₁ ε) (c ε) = ℓ)
    {q : PrimeIdeal D.F} (hqS : q ∉ enlargedSet D) (hqI : q ∉ fr.inactive)
    (ε ε' : Local.Corner fr.k) (y₀ : Fin fr.k ⊕ Bool)
    (hagree : ∀ y, y ≠ y₀ → positionPrime (cubeCorner t₀ t₁ ε) y =
      positionPrime (cubeCorner t₀ t₁ ε') y)
    (h₀ : positionPrime (cubeCorner t₀ t₁ ε) y₀ ≠ q)
    (h₀' : positionPrime (cubeCorner t₀ t₁ ε') y₀ ≠ q) :
    c ε (selTau D.L q) = c ε' (selTau D.L q) := by
  by_cases hex : ∃ y, positionPrime (cubeCorner t₀ t₁ ε) y = q
  · obtain ⟨y, hy⟩ := hex
    have hyne : y ≠ y₀ := fun e => h₀ (e ▸ hy)
    rw [tame_label hℓ ε hy, tame_label hℓ ε' ((hagree y hyne).symm.trans hy)]
  · have hne : ∀ y, positionPrime (cubeCorner t₀ t₁ ε) y ≠ q := fun y h => hex ⟨y, h⟩
    have hne' : ∀ y, positionPrime (cubeCorner t₀ t₁ ε') y ≠ q := by
      intro y h
      by_cases hy : y = y₀
      · exact h₀' (hy ▸ h)
      · exact hne y ((hagree y hy).trans h)
    rw [tame_zero hS hsec hadm hc hqS hqI ε hne, tame_zero hS hsec hadm hc hqS hqI ε' hne']

theorem tame_selected (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε))
    (hc : ∀ ε, c ε ∈ representatives fr.d m (fr.twistAt (cubeCorner t₀ t₁ ε)))
    (hℓ : ∀ ε, fr.strictLabel m (cubeCorner t₀ t₁ ε) (c ε) = ℓ)
    {q : PrimeIdeal D.F} (hqS : q ∉ enlargedSet D) (hqI : q ∉ fr.inactive)
    (ε ε' : Local.Corner fr.k) (y₀ : Fin fr.k ⊕ Bool)
    (hagree : ∀ y, y ≠ y₀ → positionPrime (cubeCorner t₀ t₁ ε) y =
      positionPrime (cubeCorner t₀ t₁ ε') y)
    (h₀ : positionPrime (cubeCorner t₀ t₁ ε) y₀ = q)
    (h₀' : positionPrime (cubeCorner t₀ t₁ ε') y₀ ≠ q) :
    c ε (selTau D.L q) = labelAt fr ℓ y₀ ∧ c ε' (selTau D.L q) = 0 := by
  refine ⟨tame_label hℓ ε h₀, tame_zero hS hsec hadm hc hqS hqI ε' fun y h => ?_⟩
  by_cases hy : y = y₀
  · exact h₀' (hy ▸ h)
  · have h1 : positionPrime (cubeCorner t₀ t₁ ε) y = positionPrime (cubeCorner t₀ t₁ ε) y₀ := by
      rw [hagree y hy, h, h₀]
    exact hy (cornerPrime_injective (hadm ε) h1)

end CubeFrame

end B0198.Moment.Cube
