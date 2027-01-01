module

public import B0198.Moment.Cube.EntryFacts

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open B0198.Cohomology hiding Place

variable {D : Datum}

namespace CubeFrame

variable {fr : CubeFrame D} {t₀ t₁ : ActiveTuple fr.k D.F}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem scalar_eq_of_table {t t' : ActiveTuple fr.k D.F} {P Q : Position fr}
    (h : fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) :
    sectionScalar fr.d (fr.primeAt t P) 1 (selPhi D.L (fr.primeAt t Q)) =
      sectionScalar fr.d (fr.primeAt t' P) 1 (selPhi D.L (fr.primeAt t' Q)) :=
  congrArg (fun e : TableEntry fr => e.scalar.1) h

theorem entry_prefix (hLoc : Local.PrefixPlaceEntryFrobenius)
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
    (hfirst : fr.IsFirstEligible spec.column) (i₀ : Fin fr.k) (lam : Bool) :
    fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ (.inl (if lam then t₁.1 i₀ else t₀.1 i₀)) fun z =>
      IsTwoCocycle z ∧ IsBoundary z := by
  have hLD := isLocalData hS hsec hsep (by omega) hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
    hZ₁ hZ₂
  have hadm := hF.1
  obtain ⟨p, hp⟩ : ∃ p, p = if lam then t₁.1 i₀ else t₀.1 i₀ := ⟨_, rfl⟩
  rw [← hp]
  let a₀ := fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false))
  let η : Fin fr.k → Gal(D.L/D.F) → ZMod 2 := fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)
  let ε₀ : Local.Corner fr.k := (fun _ => lam, false, false)
  have hp0 : ∀ i, t₀.1 i ∉ enlargedSet D := fun i =>
    not_mem_enlargedSet_of_mem_candidates ((hadm (fun _ => false, false, false)).1 i)
  have hp1 : ∀ i, t₁.1 i ∉ enlargedSet D := fun i =>
    not_mem_enlargedSet_of_mem_candidates ((hadm (fun _ => true, false, false)).1 i)
  have hpε : ∀ ε : Local.Corner fr.k, ε.1 i₀ = lam →
      positionPrime (cubeCorner t₀ t₁ ε) (.inl i₀) = p := by
    intro ε h
    rw [hp]
    show (if ε.1 i₀ then t₁.1 i₀ else t₀.1 i₀) = _
    rw [h]
  have hpS : p ∉ enlargedSet D := by
    rw [← hpε ε₀ rfl]
    exact positionPrime_not_mem (hadm ε₀) _
  have hp2 := odd_of_not_mem_enlargedSet hS hpS
  have hpDS : p ∉ D.S := fun h => hpS (hS.1 h)
  have hτD : selTau D.L p ∈ decomposition D.L (.inl p) :=
    Ideal.inertia_le_stabilizer _ (selTau_spec (L := D.L) p hp2).1
  have hφD : selPhi D.L p ∈ decomposition D.L (.inl p) := (selPhi_spec (L := D.L) p).2
  have hpi : ∀ i, i ≠ i₀ → ∀ b : Bool, (if b then t₁.1 i else t₀.1 i) ≠ p := by
    intro i hi b
    let ε : Local.Corner fr.k := (fun j => if j = i then b else lam, false, false)
    have h := positionPrime_ne (hadm ε) (y := .inl i) (y' := .inl i₀)
      (fun e => hi (Sum.inl_injective e))
    rw [← hpε ε (by simp [ε, Ne.symm hi])]
    convert h using 1
    simp [ε, positionPrime, cubeCorner]
  have hsplit : IsSplitIn (levelField fr.d (fr.k + 1)) p := by
    have h := ((fr.positionLargeSplit_iff (hadm ε₀) (.inr (.inl i₀))).mp (hfirst.1 i₀).1.1).2
    rw [hp]
    exact h
  have hρ6 : ∀ g ∈ decomposition D.L (.inl p), ∀ y ∈ Lat D fr.d.lattice,
      D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 5) := fun g hg =>
    levelKernel_of_split hsplit hg
  have hZ0 : ∀ g : decomposition D.L (.inl p), Z₁ g.1 = 0 ∧ Z₂ g.1 = 0 := by
    intro g
    have hv : IsOld (enlargedSet D) (.inl p) ∨ (∃ q ∈ fr.inactive, (.inl p : Place D.F) = .inl q) ∨
        ∃ i, (.inl p : Place D.F) = .inl (t₀.1 i, t₁.1 i).1 ∨
          (.inl p : Place D.F) = .inl (t₀.1 i, t₁.1 i).2 := by
      refine Or.inr (Or.inr ⟨i₀, ?_⟩)
      rw [hp]
      cases lam
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact ⟨hZ₁.2.2.2.2.1 _ hv g.1 g.2, hZ₂.2.2.2.2.1 _ hv g.1 g.2⟩
  have hητ : η i₀ (selTau D.L p) = 1 := by
    subst hp
    cases lam
    · exact twistDifference_selTau_left hS hsec (hp0 i₀) (hp1 i₀) (hne i₀)
    · exact twistDifference_selTau_right hS hsec (hp0 i₀) (hp1 i₀) (hne i₀)
  have hηi : ∀ i, i ≠ i₀ → η i (selTau D.L p) = 0 := fun i hi =>
    twistDifference_selTau_other hS hsec (hp0 i) (hp1 i) hpS (Ne.symm (hpi i hi false))
      (Ne.symm (hpi i hi true))
  have hηφ₀ : ∀ i, i ≠ i₀ → η i (selPhi D.L p) = 0 := by
    intro i hi
    let εb : Bool → Local.Corner fr.k := fun b => (fun j => if j = i then b else lam, false, false)
    have htab := ((hsat (εb false)).2.1 (.inr (.inl i)) (.inr (.inl i₀))).trans
      ((hsat (εb true)).2.1 (.inr (.inl i)) (.inr (.inl i₀))).symm
    have h := scalar_eq_of_table htab
    have e1 : ∀ b, fr.primeAt (cubeCorner t₀ t₁ (εb b)) (.inr (.inl i)) =
        if b then t₁.1 i else t₀.1 i := fun b => by
      simp [εb, CubeFrame.primeAt, cubeCorner]
    have e2 : ∀ b, fr.primeAt (cubeCorner t₀ t₁ (εb b)) (.inr (.inl i₀)) = p := fun b => by
      rw [hp]
      simp [εb, CubeFrame.primeAt, cubeCorner, Ne.symm hi]
    rw [e1, e1, e2, e2] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    show sectionScalar fr.d (t₁.1 i) 1 _ - sectionScalar fr.d (t₀.1 i) 1 _ = 0
    rw [← h]
    exact sub_self _
  have hηoff : ∀ g : decomposition D.L (.inl p), ∀ i, i ≠ i₀ → η i g.1 = 0 := fun g i hi =>
    character_eq_zero_on_decomposition p hp2 (η i)
      (isLocallyConstant_twistDifference hS hsec (hp0 i) (hp1 i))
      (twistDifference_mul hS hsec (hp0 i) (hp1 i)) (hηi i hi) (hηφ₀ i hi) g
  have hbit : ∀ (ε : Local.Corner fr.k) (g : decomposition D.L (.inl p)),
      quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) g.1 =
        quadraticBit D.L a₀ g.1 + if ε.1 i₀ then η i₀ g.1 else 0 := by
    intro ε g
    rw [cubeCorner_bit hS hsec hadm ε g.1]
    congr 1
    refine cornerBit_prefix ε _ i₀ (fun i hi => hηoff g i hi) ?_ ?_
    · show twistDifference fr.d t₀.2.1 t₁.2.1 g.1 = 0
      rw [← hZ₁.2.2.1 g.1, (hZ0 g).1]
      rfl
    · show twistDifference fr.d t₀.2.2 t₁.2.2 g.1 = 0
      rw [← hZ₂.2.2.1 g.1, (hZ0 g).2]
      rfl
  have hb0τ : quadraticBit D.L a₀ (selTau D.L p) = if lam then 0 else 1 := by
    have h := hbit ε₀ ⟨_, hτD⟩
    have h1 := quadraticBit_twistAt_selTau_position hS hsec _ (hadm ε₀) (.inl i₀)
    rw [hpε ε₀ rfl] at h1
    change quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε₀)) (selTau D.L p) =
      quadraticBit D.L a₀ (selTau D.L p) + (if lam then η i₀ (selTau D.L p) else 0) at h
    rw [h1, hητ] at h
    revert h
    generalize quadraticBit D.L a₀ (selTau D.L p) = x
    cases lam <;> revert x <;> decide
  let δ : Gal(D.L/D.F) → ZMod 2 := fun g => quadraticBit D.L a₀ g + if lam then η i₀ g else 0
  have hδτ : ∀ g, δ (g * selTau D.L p) = δ g + 1 := by
    intro g
    have hm := twistDifference_mul hS hsec (hp0 i₀) (hp1 i₀) g (selTau D.L p)
    show quadraticBit D.L a₀ (g * selTau D.L p) + (if lam then η i₀ (g * selTau D.L p) else 0) =
      quadraticBit D.L a₀ g + (if lam then η i₀ g else 0) + 1
    rw [quadraticBit_mul, hb0τ]
    change _ + (if lam then twistDifference fr.d (t₀.1 i₀) (t₁.1 i₀) (g * selTau D.L p) else 0) = _
    rw [hm]
    change _ + (if lam then η i₀ g + η i₀ (selTau D.L p) else 0) = _
    rw [hητ]
    generalize quadraticBit D.L a₀ g = x
    generalize η i₀ g = y
    cases lam <;> revert x y <;> decide
  obtain ⟨φ, hφD', hφeq, hδφ⟩ : ∃ φ ∈ decomposition D.L (.inl p),
      (φ = selPhi D.L p ∨ φ = selPhi D.L p * selTau D.L p) ∧ δ φ = 0 := by
    by_cases h : δ (selPhi D.L p) = 0
    · exact ⟨_, hφD, Or.inl rfl, h⟩
    · refine ⟨_, mul_mem hφD hτD, Or.inr rfl, ?_⟩
      rw [hδτ]
      revert h
      generalize δ (selPhi D.L p) = x
      revert x
      decide
  let t : Bool := decide (η i₀ φ = 1)
  have hρ : ∀ g : decomposition D.L (.inl p), ∀ y ∈ Lat D fr.d.lattice,
      D.ρ g.1 y - y ∈ scaled D fr.d.lattice (fr.k + 4) := fun g y hy =>
    scaled_antitone (by omega) (hρ6 g.1 g.2 y hy)
  have hχτ : quadraticCharacter D.L a₀ (selTau D.L p) = if lam then 1 else -1 := by
    rw [quadraticCharacter_of_bit, hb0τ]
    cases lam <;> simp
  have hb0φ : quadraticBit D.L a₀ φ = if lam then η i₀ φ else 0 := by
    have h : quadraticBit D.L a₀ φ + (if lam then η i₀ φ else 0) = 0 := hδφ
    revert h
    generalize quadraticBit D.L a₀ φ = x
    generalize (if lam then η i₀ φ else 0) = y
    revert x y
    decide
  have hχφ : quadraticCharacter D.L a₀ φ = if lam && t then -1 else 1 := by
    rw [quadraticCharacter_of_bit, hb0φ]
    have ht : η i₀ φ = if t then 1 else 0 := zmod_two_eq_ite _
    rw [ht]
    cases lam <;> cases t <;> simp
  have heven : ∀ ε : Local.Corner fr.k, ε.1 i₀ ≠ lam →
      Even (ord p (Quotient.out (fr.twistAt (cubeCorner t₀ t₁ ε)))) := by
    intro ε hε
    refine even_of_bit (L := D.L) _ p hp2 ?_
    have h := hbit ε ⟨_, hτD⟩
    change _ = quadraticBit D.L a₀ (selTau D.L p) + (if ε.1 i₀ then η i₀ (selTau D.L p) else 0)
      at h
    rw [h, hb0τ, hητ]
    revert hε
    cases ε.1 i₀ <;> cases lam <;> decide
  have hsel : ∃ w : Lat D fr.d.lattice, ∀ ε : Local.Corner fr.k, ε.1 i₀ = lam →
      c ε (selTau D.L p) = toResidue D fr.d.lattice (fr.k + 1) (2 • w) := by
    obtain ⟨u, hu⟩ := (mem_powerMultiples_iff_mk _).mp (hlab i₀)
    refine ⟨2 • u, fun ε hε => ?_⟩
    rw [← hpε ε hε, tame_label hF.2.2.1 ε rfl]
    change ℓ.2.2.1 i₀ = _
    rw [hu, smul_smul]
    norm_num
  have hφ0 : ∀ ε : Local.Corner fr.k, ε.1 i₀ = lam → c ε φ = 0 := by
    intro ε hε
    have hτχ : quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) (selTau D.L p) = -1 := by
      rw [quadraticCharacter_of_bit]
      have h := hbit ε ⟨_, hτD⟩
      change _ = quadraticBit D.L a₀ (selTau D.L p) + (if ε.1 i₀ then η i₀ (selTau D.L p) else 0)
        at h
      rw [h, hb0τ, hητ, hε]
      cases lam <;> decide
    have hφχ : quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) φ = 1 := by
      rw [quadraticCharacter_of_bit]
      have h := hbit ε ⟨_, hφD'⟩
      change _ = quadraticBit D.L a₀ φ + (if ε.1 i₀ then η i₀ φ else 0) at h
      rw [h, hε]
      change (if δ φ = 0 then (1 : ℤˣ) else -1) = 1
      rw [ite_eq_left hδφ]
    rw [representative_decomposition fr.d (fr.k + 1) _ (hF.2.1 ε) p hpDS
      (selTau_spec (L := D.L) p hp2).1 hτχ hφD'
      (fun y hy => scaled_antitone (by omega) (hρ6 φ hφD' y hy)), ite_eq_left hφχ]
  obtain ⟨Cl, hCl, hz⟩ := hLoc D fr.d fr.k hk p hp2 hpDS hρ ⟨_, hτD⟩ ⟨φ, hφD'⟩ rfl hφeq i₀ lam
    t a₀ η f Z₁ Z₂ _ _ _ (hLD (.inl p)) hηoff hητ (zmod_two_eq_ite _) hχτ hχφ hZ0 heven hsel hφ0
  exact ⟨Cl, hCl, hz⟩

end CubeFrame

end B0198.Moment.Cube
