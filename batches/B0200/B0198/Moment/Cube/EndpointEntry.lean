module

public import B0198.Moment.Cube.PrefixEntry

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

theorem prefix_vanishes_endpoint (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 1 ≤ fr.k) (hF : fr.IsCornerFamily t₀ t₁ c ℓ) (hne : ∀ i, t₀.1 i ≠ t₁.1 i)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    (lamA lamB b : Bool) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L
      (.inl (if b then (if lamB then t₁.2.2 else t₀.2.2) else (if lamA then t₁.2.1 else t₀.2.1))))
    (hgk : ∀ y ∈ Lat D fr.d.lattice, D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 1))
    (hη : ∀ i, twistDifference fr.d (t₀.1 i) (t₁.1 i) g = 0) : f g = 0 := by
  have hadm' : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀.1 t₁.1 (if lamA then t₁.2.1 else t₀.2.1)
      (if lamB then t₁.2.2 else t₀.2.2) δ) := fun δ => hF.1 (δ, lamA, lamB)
  have hc' : ∀ δ, c (δ, lamA, lamB) ∈ representatives fr.d (fr.k + 1)
      (fr.twistAt (fr.prefixCorner t₀.1 t₁.1 (if lamA then t₁.2.1 else t₀.2.1)
        (if lamB then t₁.2.2 else t₀.2.2) δ)) := fun δ => hF.2.1 (δ, lamA, lamB)
  have hℓ' : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀.1 t₁.1
      (if lamA then t₁.2.1 else t₀.2.1) (if lamB then t₁.2.2 else t₀.2.2) δ)
        (c (δ, lamA, lamB)) = ℓ := fun δ => hF.2.2.1 (δ, lamA, lamB)
  have hcol' : ∀ δ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c (δ, lamA, lamB) g) =
      fr.d.column g := fun δ => hF.2.2.2 (δ, lamA, lamB)
  have hsol := prefix_solution hS hsec hsep hk hadm' hne hc' hℓ' hcol' hlab
  rw [prefix_cocycle_uniqueness D fr.d _ _ hsep _ _ f _ hf hsol]
  exact prefix_solution_endpoint hS hsec hadm' hc' hℓ' hcol' b rfl hg hgk hη

theorem entry_endpoint_first (hLoc : Local.EndpointEntryFrobenius)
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
    (hfirst : fr.IsFirstEligible spec.column) (lam : Bool) :
    fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ (.inl (if lam then t₁.2.1 else t₀.2.1)) fun z =>
      IsTwoCocycle z ∧ IsBoundary z := by
  have hLD := isLocalData hS hsec hsep (by omega) hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
    hZ₁ hZ₂
  have hadm := hF.1
  obtain ⟨p, hp⟩ : ∃ p, p = if lam then t₁.2.1 else t₀.2.1 := ⟨_, rfl⟩
  rw [← hp]
  let a₀ := fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false))
  let η : Fin fr.k → Gal(D.L/D.F) → ZMod 2 := fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)
  let ε₀ : Local.Corner fr.k := (fun _ => false, lam, false)
  have hp0 : ∀ i, t₀.1 i ∉ enlargedSet D := fun i =>
    not_mem_enlargedSet_of_mem_candidates ((hadm (fun _ => false, false, false)).1 i)
  have hp1 : ∀ i, t₁.1 i ∉ enlargedSet D := fun i =>
    not_mem_enlargedSet_of_mem_candidates ((hadm (fun _ => true, false, false)).1 i)
  have hA0 : t₀.2.1 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, false)).2.1
  have hA1 : t₁.2.1 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, true, false)).2.1
  have hB0 : t₀.2.2 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, false)).2.2.1
  have hB1 : t₁.2.2 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, true)).2.2.1
  have hpε : ∀ ε : Local.Corner fr.k, ε.2.1 = lam →
      positionPrime (cubeCorner t₀ t₁ ε) (.inr false) = p := by
    intro ε h
    rw [hp]
    show (if ε.2.1 then t₁.2.1 else t₀.2.1) = _
    rw [h]
  have hpS : p ∉ enlargedSet D := by
    rw [← hpε ε₀ rfl]
    exact positionPrime_not_mem (hadm ε₀) _
  have hpI : p ∉ fr.inactive := by
    rw [← hpε ε₀ rfl]
    exact positionPrime_not_inactive (hadm ε₀) _
  have hp2 := odd_of_not_mem_enlargedSet hS hpS
  have hpDS : p ∉ D.S := fun h => hpS (hS.1 h)
  have hτD : selTau D.L p ∈ decomposition D.L (.inl p) :=
    Ideal.inertia_le_stabilizer _ (selTau_spec (L := D.L) p hp2).1
  have hφD : selPhi D.L p ∈ decomposition D.L (.inl p) := (selPhi_spec (L := D.L) p).2
  have hpi : ∀ i (b : Bool), (if b then t₁.1 i else t₀.1 i) ≠ p := by
    intro i b
    have h := positionPrime_ne (hadm (fun _ => b, lam, false)) (y := .inl i) (y' := .inr false)
      Sum.inl_ne_inr
    rw [← hpε (fun _ => b, lam, false) rfl]
    exact h
  have hpB : ∀ b : Bool, (if b then t₁.2.2 else t₀.2.2) ≠ p := by
    intro b
    have h := positionPrime_ne (hadm (fun _ => false, lam, b)) (y := .inr true) (y' := .inr false)
      (by simp)
    rw [← hpε (fun _ => false, lam, b) rfl]
    exact h
  have hsplit : IsSplitIn (levelField fr.d (fr.k + 1)) p := by
    have h := ((fr.positionLargeSplit_iff (hadm ε₀) (.inr (.inr false))).mp hfirst.2.1.1).2
    rw [hp]
    exact h
  have hρ6 : ∀ g ∈ decomposition D.L (.inl p), ∀ y ∈ Lat D fr.d.lattice,
      D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 5) := fun g hg =>
    levelKernel_of_split hsplit hg
  have hητ : ∀ i, η i (selTau D.L p) = 0 := fun i =>
    twistDifference_selTau_other hS hsec (hp0 i) (hp1 i) hpS (Ne.symm (hpi i false))
      (Ne.symm (hpi i true))
  have hηφ : ∀ i, η i (selPhi D.L p) = 0 := by
    intro i
    have htab := ((hsat (fun _ => false, lam, false)).2.1 (.inr (.inl i)) (.inr (.inr false))).trans
      ((hsat (fun _ => true, lam, false)).2.1 (.inr (.inl i)) (.inr (.inr false))).symm
    have h : sectionScalar fr.d (t₀.1 i) 1 (selPhi D.L p) =
        sectionScalar fr.d (t₁.1 i) 1 (selPhi D.L p) := by
      rw [hp]
      exact scalar_eq_of_table htab
    show sectionScalar fr.d (t₁.1 i) 1 _ - sectionScalar fr.d (t₀.1 i) 1 _ = 0
    rw [h, sub_self]
  have hηoff : ∀ g : decomposition D.L (.inl p), ∀ i, η i g.1 = 0 := fun g i =>
    character_eq_zero_on_decomposition p hp2 (η i)
      (isLocallyConstant_twistDifference hS hsec (hp0 i) (hp1 i))
      (twistDifference_mul hS hsec (hp0 i) (hp1 i)) (hητ i) (hηφ i) g
  have hBτ : twistDifference fr.d t₀.2.2 t₁.2.2 (selTau D.L p) = 0 :=
    twistDifference_selTau_other hS hsec hB0 hB1 hpS (Ne.symm (hpB false)) (Ne.symm (hpB true))
  have hBφ : twistDifference fr.d t₀.2.2 t₁.2.2 (selPhi D.L p) = 0 := by
    have htab := ((hsat (fun _ => false, lam, false)).2.1 (.inr (.inr true))
      (.inr (.inr false))).trans ((hsat (fun _ => false, lam, true)).2.1 (.inr (.inr true))
        (.inr (.inr false))).symm
    have h : sectionScalar fr.d t₀.2.2 1 (selPhi D.L p) =
        sectionScalar fr.d t₁.2.2 1 (selPhi D.L p) := by
      rw [hp]
      exact scalar_eq_of_table htab
    show sectionScalar fr.d t₁.2.2 1 _ - sectionScalar fr.d t₀.2.2 1 _ = 0
    rw [h, sub_self]
  have hBoff : ∀ g : decomposition D.L (.inl p), twistDifference fr.d t₀.2.2 t₁.2.2 g.1 = 0 :=
    fun g => character_eq_zero_on_decomposition p hp2 _
      (isLocallyConstant_twistDifference hS hsec hB0 hB1) (twistDifference_mul hS hsec hB0 hB1)
      hBτ hBφ g
  have hAτ : twistDifference fr.d t₀.2.1 t₁.2.1 (selTau D.L p) = 1 := by
    subst hp
    cases lam
    · exact twistDifference_selTau_left hS hsec hA0 hA1 hneA
    · exact twistDifference_selTau_right hS hsec hA0 hA1 hneA
  have hbit : ∀ (ε : Local.Corner fr.k) (g : decomposition D.L (.inl p)),
      quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) g.1 =
        quadraticBit D.L a₀ g.1 + if ε.2.1 then twistDifference fr.d t₀.2.1 t₁.2.1 g.1 else 0 := by
    intro ε g
    rw [cubeCorner_bit hS hsec hadm ε g.1]
    congr 1
    exact cornerBit_first ε _ (funext fun i => hηoff g i) (hBoff g)
  have hb0τ : quadraticBit D.L a₀ (selTau D.L p) = if lam then 0 else 1 := by
    have h := hbit ε₀ ⟨_, hτD⟩
    have h1 := quadraticBit_twistAt_selTau_position hS hsec _ (hadm ε₀) (.inr false)
    rw [hpε ε₀ rfl] at h1
    change quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε₀)) (selTau D.L p) =
      quadraticBit D.L a₀ (selTau D.L p) +
        (if lam then twistDifference fr.d t₀.2.1 t₁.2.1 (selTau D.L p) else 0) at h
    rw [h1, hAτ] at h
    revert h
    generalize quadraticBit D.L a₀ (selTau D.L p) = x
    cases lam <;> revert x <;> decide
  let δ : Gal(D.L/D.F) → ZMod 2 := fun g =>
    quadraticBit D.L a₀ g + if lam then twistDifference fr.d t₀.2.1 t₁.2.1 g else 0
  have hδτ : ∀ g, δ (g * selTau D.L p) = δ g + 1 := by
    intro g
    show quadraticBit D.L a₀ (g * selTau D.L p) +
        (if lam then twistDifference fr.d t₀.2.1 t₁.2.1 (g * selTau D.L p) else 0) =
      quadraticBit D.L a₀ g + (if lam then twistDifference fr.d t₀.2.1 t₁.2.1 g else 0) + 1
    rw [quadraticBit_mul, hb0τ, twistDifference_mul hS hsec hA0 hA1, hAτ]
    generalize quadraticBit D.L a₀ g = x
    generalize twistDifference fr.d t₀.2.1 t₁.2.1 g = y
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
  let t : Bool := decide ((Z₁ φ).2.2 = 1)
  have hρ : ∀ g : decomposition D.L (.inl p), ∀ y ∈ Lat D fr.d.lattice,
      D.ρ g.1 y - y ∈ scaled D fr.d.lattice (fr.k + 4) := fun g y hy =>
    scaled_antitone (by omega) (hρ6 g.1 g.2 y hy)
  have hχτ : quadraticCharacter D.L a₀ (selTau D.L p) = if lam then 1 else -1 := by
    rw [quadraticCharacter_of_bit, hb0τ]
    cases lam <;> simp
  have hb0φ : quadraticBit D.L a₀ φ =
      if lam then twistDifference fr.d t₀.2.1 t₁.2.1 φ else 0 := by
    have h : quadraticBit D.L a₀ φ +
        (if lam then twistDifference fr.d t₀.2.1 t₁.2.1 φ else 0) = 0 := hδφ
    revert h
    generalize quadraticBit D.L a₀ φ = x
    generalize (if lam then twistDifference fr.d t₀.2.1 t₁.2.1 φ else 0) = y
    revert x y
    decide
  have hχφ : quadraticCharacter D.L a₀ φ = if lam && t then -1 else 1 := by
    rw [quadraticCharacter_of_bit, hb0φ, ← hZ₁.2.2.1 φ]
    have ht : (Z₁ φ).2.2 = if t then 1 else 0 := zmod_two_eq_ite _
    rw [ht]
    cases lam <;> cases t <;> simp
  have hτbit : ∀ ε : Local.Corner fr.k,
      quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) (selTau D.L p) =
        (if lam then 0 else 1) + if ε.2.1 then 1 else 0 := by
    intro ε
    have h := hbit ε ⟨_, hτD⟩
    change _ = quadraticBit D.L a₀ (selTau D.L p) +
      (if ε.2.1 then twistDifference fr.d t₀.2.1 t₁.2.1 (selTau D.L p) else 0) at h
    rw [h, hb0τ, hAτ]
  have heven : ∀ ε : Local.Corner fr.k,
      decide ((if false then ε.2.2 else ε.2.1) = lam) = false →
        Even (ord p (Quotient.out (fr.twistAt (cubeCorner t₀ t₁ ε)))) := by
    intro ε hε
    refine even_of_bit (L := D.L) _ p hp2 ?_
    rw [hτbit]
    have hε' : ε.2.1 ≠ lam := of_decide_eq_false hε
    revert hε'
    cases ε.2.1 <;> cases lam <;> decide
  have hsel : ∃ w : Lat D fr.d.lattice, toResidue D fr.d.lattice 1 w = fr.halfResidue xA ∧
      ∀ ε : Local.Corner fr.k, decide ((if false then ε.2.2 else ε.2.1) = lam) = true →
        c ε (selTau D.L p) = toResidue D fr.d.lattice (fr.k + 1) (2 • w) := by
    obtain ⟨u, hu⟩ := (mem_powerMultiples_iff_mk _).mp
      (mem_powerMultiples_one (by omega) (label_first_column hS hF))
    rw [pow_one] at hu
    refine ⟨u, ?_, fun ε hε => ?_⟩
    · rw [← hxA, hu, residueMap_mk (by omega), halfResidue_mk]
    · rw [← hpε ε (of_decide_eq_true hε), tame_label hF.2.2.1 ε rfl]
      exact hu
  have hφ0 : ∀ ε : Local.Corner fr.k, decide ((if false then ε.2.2 else ε.2.1) = lam) = true →
      c ε φ = 0 := by
    intro ε hε
    have hε' : ε.2.1 = lam := of_decide_eq_true hε
    have hτχ : quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) (selTau D.L p) = -1 := by
      rw [quadraticCharacter_of_bit, hτbit, hε']
      cases lam <;> decide
    have hφχ : quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) φ = 1 := by
      rw [quadraticCharacter_of_bit]
      have h := hbit ε ⟨_, hφD'⟩
      change _ = quadraticBit D.L a₀ φ +
        (if ε.2.1 then twistDifference fr.d t₀.2.1 t₁.2.1 φ else 0) at h
      rw [h, hε']
      change (if δ φ = 0 then (1 : ℤˣ) else -1) = 1
      rw [ite_eq_left hδφ]
    rw [representative_decomposition fr.d (fr.k + 1) _ (hF.2.1 ε) p hpDS
      (selTau_spec (L := D.L) p hp2).1 hτχ hφD'
      (fun y hy => scaled_antitone (by omega) (hρ6 φ hφD' y hy)), ite_eq_left hφχ]
  have hplace : ∀ g ∈ decomposition D.L (.inl p), g ∈ decomposition D.L
      (.inl (if false then (if false then t₁.2.2 else t₀.2.2) else
        (if lam then t₁.2.1 else t₀.2.1))) := fun g hg => by
    rw [← hp]
    exact hg
  have hfτ : f (selTau D.L p) = 0 :=
    prefix_vanishes_endpoint hS hsec hsep (by omega) hF hne hlab f hf lam false false
      (hplace _ hτD) (fun y hy => scaled_antitone (by omega) (hρ6 _ hτD y hy)) hητ
  have hfφ : f φ = 0 :=
    prefix_vanishes_endpoint hS hsec hsep (by omega) hF hne hlab f hf lam false false
      (hplace _ hφD') (fun y hy => scaled_antitone (by omega) (hρ6 _ hφD' y hy))
      (fun i => hηoff ⟨φ, hφD'⟩ i)
  have h1 : ∀ g : decomposition D.L (.inl p), (∀ i, η i g.1 = 0) ∧ (Z₂ g.1).2.2 = 0 :=
    fun g => ⟨hηoff g, by rw [hZ₂.2.2.1]; exact hBoff g⟩
  have hZτ : (Z₁ (selTau D.L p)).2.2 = 1 := by
    rw [hZ₁.2.2.1]
    exact hAτ
  have hZ'τ : Z₂ (selTau D.L p) = 0 :=
    hZ₂.2.2.2.2.2.1 p hpS hpI (fun i => ⟨fun e => hpi i false e.symm, fun e => hpi i true e.symm⟩)
      (fun e => hpB false e.symm) (fun e => hpB true e.symm) _ (selTau_spec (L := D.L) p hp2).1
  have hZτs : (Z₁ (selTau D.L p)).2.1 = Pi.single 0 (fr.halfResidue xA) := by
    subst hp
    cases lam
    · exact congrArg Prod.fst hZ₁.2.2.2.2.2.2.1
    · exact congrArg Prod.fst hZ₁.2.2.2.2.2.2.2
  obtain ⟨Cl, hCl, hz⟩ := hLoc D fr.d fr.k hk p hp2 hpDS hρ ⟨_, hτD⟩ ⟨φ, hφD'⟩ rfl hφeq false
    lam t (fr.halfResidue xA) a₀ η f Z₁ Z₂ _ _ _ (hLD (.inl p)) h1 hZτ (zmod_two_eq_ite _) hZ'τ
    hZτs hfτ hfφ hχτ hχφ heven hsel hφ0
  exact ⟨Cl, hCl, fun q Tm hq => ⟨(hz q Tm hq).1, (hz q Tm hq).2.2.mpr (Or.inl rfl)⟩⟩

theorem entry_endpoint_second (hLoc : Local.EndpointEntryFrobenius)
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
    (hfirst : fr.IsFirstEligible spec.column) (lam : Bool) :
    fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ (.inl (if lam then t₁.2.2 else t₀.2.2)) fun z =>
      IsTwoCocycle z ∧ IsBoundary (2 • z) ∧ (IsBoundary z ↔
        fr.endpointPairing (Z₁ (selPhi D.L (if lam then t₁.2.2 else t₀.2.2)))
          (fr.halfResidue xB) = 0) := by
  have hLD := isLocalData hS hsec hsep (by omega) hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
    hZ₁ hZ₂
  have hadm := hF.1
  obtain ⟨p, hp⟩ : ∃ p, p = if lam then t₁.2.2 else t₀.2.2 := ⟨_, rfl⟩
  rw [← hp]
  let a₀ := fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false))
  let η : Fin fr.k → Gal(D.L/D.F) → ZMod 2 := fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)
  let ε₀ : Local.Corner fr.k := (fun _ => false, false, lam)
  have hp0 : ∀ i, t₀.1 i ∉ enlargedSet D := fun i =>
    not_mem_enlargedSet_of_mem_candidates ((hadm (fun _ => false, false, false)).1 i)
  have hp1 : ∀ i, t₁.1 i ∉ enlargedSet D := fun i =>
    not_mem_enlargedSet_of_mem_candidates ((hadm (fun _ => true, false, false)).1 i)
  have hA0 : t₀.2.1 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, false)).2.1
  have hA1 : t₁.2.1 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, true, false)).2.1
  have hB0 : t₀.2.2 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, false)).2.2.1
  have hB1 : t₁.2.2 ∉ enlargedSet D :=
    not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, true)).2.2.1
  have hpε : ∀ ε : Local.Corner fr.k, ε.2.2 = lam →
      positionPrime (cubeCorner t₀ t₁ ε) (.inr true) = p := by
    intro ε h
    rw [hp]
    show (if ε.2.2 then t₁.2.2 else t₀.2.2) = _
    rw [h]
  have hpS : p ∉ enlargedSet D := by
    rw [← hpε ε₀ rfl]
    exact positionPrime_not_mem (hadm ε₀) _
  have hpI : p ∉ fr.inactive := by
    rw [← hpε ε₀ rfl]
    exact positionPrime_not_inactive (hadm ε₀) _
  have hp2 := odd_of_not_mem_enlargedSet hS hpS
  have hpDS : p ∉ D.S := fun h => hpS (hS.1 h)
  have hτD : selTau D.L p ∈ decomposition D.L (.inl p) :=
    Ideal.inertia_le_stabilizer _ (selTau_spec (L := D.L) p hp2).1
  have hφD : selPhi D.L p ∈ decomposition D.L (.inl p) := (selPhi_spec (L := D.L) p).2
  have hpi : ∀ i (b : Bool), (if b then t₁.1 i else t₀.1 i) ≠ p := by
    intro i b
    have h := positionPrime_ne (hadm (fun _ => b, false, lam)) (y := .inl i) (y' := .inr true)
      Sum.inl_ne_inr
    rw [← hpε (fun _ => b, false, lam) rfl]
    exact h
  have hpA : ∀ b : Bool, (if b then t₁.2.1 else t₀.2.1) ≠ p := by
    intro b
    have h := positionPrime_ne (hadm (fun _ => false, b, lam)) (y := .inr false) (y' := .inr true)
      (by simp)
    rw [← hpε (fun _ => false, b, lam) rfl]
    exact h
  have hsplit : IsSplitIn (levelField fr.d (fr.k + 1)) p := by
    have h := ((fr.positionLargeSplit_iff (hadm ε₀) (.inr (.inr true))).mp hfirst.2.1.2.1).2
    rw [hp]
    exact h
  have hρ6 : ∀ g ∈ decomposition D.L (.inl p), ∀ y ∈ Lat D fr.d.lattice,
      D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 5) := fun g hg =>
    levelKernel_of_split hsplit hg
  have hητ : ∀ i, η i (selTau D.L p) = 0 := fun i =>
    twistDifference_selTau_other hS hsec (hp0 i) (hp1 i) hpS (Ne.symm (hpi i false))
      (Ne.symm (hpi i true))
  have hηφ : ∀ i, η i (selPhi D.L p) = 0 := by
    intro i
    have htab := ((hsat (fun _ => false, false, lam)).2.1 (.inr (.inl i)) (.inr (.inr true))).trans
      ((hsat (fun _ => true, false, lam)).2.1 (.inr (.inl i)) (.inr (.inr true))).symm
    have h : sectionScalar fr.d (t₀.1 i) 1 (selPhi D.L p) =
        sectionScalar fr.d (t₁.1 i) 1 (selPhi D.L p) := by
      rw [hp]
      exact scalar_eq_of_table htab
    show sectionScalar fr.d (t₁.1 i) 1 _ - sectionScalar fr.d (t₀.1 i) 1 _ = 0
    rw [h, sub_self]
  have hηoff : ∀ g : decomposition D.L (.inl p), ∀ i, η i g.1 = 0 := fun g i =>
    character_eq_zero_on_decomposition p hp2 (η i)
      (isLocallyConstant_twistDifference hS hsec (hp0 i) (hp1 i))
      (twistDifference_mul hS hsec (hp0 i) (hp1 i)) (hητ i) (hηφ i) g
  have hAτ : twistDifference fr.d t₀.2.1 t₁.2.1 (selTau D.L p) = 0 :=
    twistDifference_selTau_other hS hsec hA0 hA1 hpS (Ne.symm (hpA false)) (Ne.symm (hpA true))
  have hAφ : twistDifference fr.d t₀.2.1 t₁.2.1 (selPhi D.L p) = 0 := by
    have htab := ((hsat (fun _ => false, false, lam)).2.1 (.inr (.inr false))
      (.inr (.inr true))).trans ((hsat (fun _ => false, true, lam)).2.1 (.inr (.inr false))
        (.inr (.inr true))).symm
    have h : sectionScalar fr.d t₀.2.1 1 (selPhi D.L p) =
        sectionScalar fr.d t₁.2.1 1 (selPhi D.L p) := by
      rw [hp]
      exact scalar_eq_of_table htab
    show sectionScalar fr.d t₁.2.1 1 _ - sectionScalar fr.d t₀.2.1 1 _ = 0
    rw [h, sub_self]
  have hAoff : ∀ g : decomposition D.L (.inl p), twistDifference fr.d t₀.2.1 t₁.2.1 g.1 = 0 :=
    fun g => character_eq_zero_on_decomposition p hp2 _
      (isLocallyConstant_twistDifference hS hsec hA0 hA1) (twistDifference_mul hS hsec hA0 hA1)
      hAτ hAφ g
  have hBτ : twistDifference fr.d t₀.2.2 t₁.2.2 (selTau D.L p) = 1 := by
    subst hp
    cases lam
    · exact twistDifference_selTau_left hS hsec hB0 hB1 hneB
    · exact twistDifference_selTau_right hS hsec hB0 hB1 hneB
  have hbit : ∀ (ε : Local.Corner fr.k) (g : decomposition D.L (.inl p)),
      quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) g.1 =
        quadraticBit D.L a₀ g.1 + if ε.2.2 then twistDifference fr.d t₀.2.2 t₁.2.2 g.1 else 0 := by
    intro ε g
    rw [cubeCorner_bit hS hsec hadm ε g.1]
    congr 1
    exact cornerBit_second ε _ (funext fun i => hηoff g i) (hAoff g)
  have hb0τ : quadraticBit D.L a₀ (selTau D.L p) = if lam then 0 else 1 := by
    have h := hbit ε₀ ⟨_, hτD⟩
    have h1 := quadraticBit_twistAt_selTau_position hS hsec _ (hadm ε₀) (.inr true)
    rw [hpε ε₀ rfl] at h1
    change quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε₀)) (selTau D.L p) =
      quadraticBit D.L a₀ (selTau D.L p) +
        (if lam then twistDifference fr.d t₀.2.2 t₁.2.2 (selTau D.L p) else 0) at h
    rw [h1, hBτ] at h
    revert h
    generalize quadraticBit D.L a₀ (selTau D.L p) = x
    cases lam <;> revert x <;> decide
  let δ : Gal(D.L/D.F) → ZMod 2 := fun g =>
    quadraticBit D.L a₀ g + if lam then twistDifference fr.d t₀.2.2 t₁.2.2 g else 0
  have hδτ : ∀ g, δ (g * selTau D.L p) = δ g + 1 := by
    intro g
    show quadraticBit D.L a₀ (g * selTau D.L p) +
        (if lam then twistDifference fr.d t₀.2.2 t₁.2.2 (g * selTau D.L p) else 0) =
      quadraticBit D.L a₀ g + (if lam then twistDifference fr.d t₀.2.2 t₁.2.2 g else 0) + 1
    rw [quadraticBit_mul, hb0τ, twistDifference_mul hS hsec hB0 hB1, hBτ]
    generalize quadraticBit D.L a₀ g = x
    generalize twistDifference fr.d t₀.2.2 t₁.2.2 g = y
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
  let t : Bool := decide ((Z₂ φ).2.2 = 1)
  have hρ : ∀ g : decomposition D.L (.inl p), ∀ y ∈ Lat D fr.d.lattice,
      D.ρ g.1 y - y ∈ scaled D fr.d.lattice (fr.k + 4) := fun g y hy =>
    scaled_antitone (by omega) (hρ6 g.1 g.2 y hy)
  have hχτ : quadraticCharacter D.L a₀ (selTau D.L p) = if lam then 1 else -1 := by
    rw [quadraticCharacter_of_bit, hb0τ]
    cases lam <;> simp
  have hb0φ : quadraticBit D.L a₀ φ =
      if lam then twistDifference fr.d t₀.2.2 t₁.2.2 φ else 0 := by
    have h : quadraticBit D.L a₀ φ +
        (if lam then twistDifference fr.d t₀.2.2 t₁.2.2 φ else 0) = 0 := hδφ
    revert h
    generalize quadraticBit D.L a₀ φ = x
    generalize (if lam then twistDifference fr.d t₀.2.2 t₁.2.2 φ else 0) = y
    revert x y
    decide
  have hχφ : quadraticCharacter D.L a₀ φ = if lam && t then -1 else 1 := by
    rw [quadraticCharacter_of_bit, hb0φ, ← hZ₂.2.2.1 φ]
    have ht : (Z₂ φ).2.2 = if t then 1 else 0 := zmod_two_eq_ite _
    rw [ht]
    cases lam <;> cases t <;> simp
  have hτbit : ∀ ε : Local.Corner fr.k,
      quadraticBit D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) (selTau D.L p) =
        (if lam then 0 else 1) + if ε.2.2 then 1 else 0 := by
    intro ε
    have h := hbit ε ⟨_, hτD⟩
    change _ = quadraticBit D.L a₀ (selTau D.L p) +
      (if ε.2.2 then twistDifference fr.d t₀.2.2 t₁.2.2 (selTau D.L p) else 0) at h
    rw [h, hb0τ, hBτ]
  have heven : ∀ ε : Local.Corner fr.k,
      decide ((if true then ε.2.2 else ε.2.1) = lam) = false →
        Even (ord p (Quotient.out (fr.twistAt (cubeCorner t₀ t₁ ε)))) := by
    intro ε hε
    refine even_of_bit (L := D.L) _ p hp2 ?_
    rw [hτbit]
    have hε' : ε.2.2 ≠ lam := of_decide_eq_false hε
    revert hε'
    cases ε.2.2 <;> cases lam <;> decide
  have hsel : ∃ w : Lat D fr.d.lattice, toResidue D fr.d.lattice 1 w = fr.halfResidue xB ∧
      ∀ ε : Local.Corner fr.k, decide ((if true then ε.2.2 else ε.2.1) = lam) = true →
        c ε (selTau D.L p) = toResidue D fr.d.lattice (fr.k + 1) (2 • w) := by
    obtain ⟨u, hu⟩ := (mem_powerMultiples_iff_mk _).mp
      (mem_powerMultiples_one (by omega) (label_second_column hS hF))
    rw [pow_one] at hu
    refine ⟨u, ?_, fun ε hε => ?_⟩
    · rw [← hxB, hu, residueMap_mk (by omega), halfResidue_mk]
    · rw [← hpε ε (of_decide_eq_true hε), tame_label hF.2.2.1 ε rfl]
      exact hu
  have hφ0 : ∀ ε : Local.Corner fr.k, decide ((if true then ε.2.2 else ε.2.1) = lam) = true →
      c ε φ = 0 := by
    intro ε hε
    have hε' : ε.2.2 = lam := of_decide_eq_true hε
    have hτχ : quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) (selTau D.L p) = -1 := by
      rw [quadraticCharacter_of_bit, hτbit, hε']
      cases lam <;> decide
    have hφχ : quadraticCharacter D.L (fr.twistAt (cubeCorner t₀ t₁ ε)) φ = 1 := by
      rw [quadraticCharacter_of_bit]
      have h := hbit ε ⟨_, hφD'⟩
      change _ = quadraticBit D.L a₀ φ +
        (if ε.2.2 then twistDifference fr.d t₀.2.2 t₁.2.2 φ else 0) at h
      rw [h, hε']
      change (if δ φ = 0 then (1 : ℤˣ) else -1) = 1
      rw [ite_eq_left hδφ]
    rw [representative_decomposition fr.d (fr.k + 1) _ (hF.2.1 ε) p hpDS
      (selTau_spec (L := D.L) p hp2).1 hτχ hφD'
      (fun y hy => scaled_antitone (by omega) (hρ6 φ hφD' y hy)), ite_eq_left hφχ]
  have hplace : ∀ g ∈ decomposition D.L (.inl p), g ∈ decomposition D.L
      (.inl (if true then (if lam then t₁.2.2 else t₀.2.2) else
        (if false then t₁.2.1 else t₀.2.1))) := fun g hg => by
    rw [← hp]
    exact hg
  have hfτ : f (selTau D.L p) = 0 :=
    prefix_vanishes_endpoint hS hsec hsep (by omega) hF hne hlab f hf false lam true
      (hplace _ hτD) (fun y hy => scaled_antitone (by omega) (hρ6 _ hτD y hy)) hητ
  have hfφ : f φ = 0 :=
    prefix_vanishes_endpoint hS hsec hsep (by omega) hF hne hlab f hf false lam true
      (hplace _ hφD') (fun y hy => scaled_antitone (by omega) (hρ6 _ hφD' y hy))
      (fun i => hηoff ⟨φ, hφD'⟩ i)
  have h1 : ∀ g : decomposition D.L (.inl p), (∀ i, η i g.1 = 0) ∧ (Z₁ g.1).2.2 = 0 :=
    fun g => ⟨hηoff g, by rw [hZ₁.2.2.1]; exact hAoff g⟩
  have hZτ : (Z₂ (selTau D.L p)).2.2 = 1 := by
    rw [hZ₂.2.2.1]
    exact hBτ
  have hZ'τ : Z₁ (selTau D.L p) = 0 :=
    hZ₁.2.2.2.2.2.1 p hpS hpI (fun i => ⟨fun e => hpi i false e.symm, fun e => hpi i true e.symm⟩)
      (fun e => hpA false e.symm) (fun e => hpA true e.symm) _ (selTau_spec (L := D.L) p hp2).1
  have hZτs : (Z₂ (selTau D.L p)).2.1 = Pi.single 0 (fr.halfResidue xB) := by
    subst hp
    cases lam
    · exact congrArg Prod.fst hZ₂.2.2.2.2.2.2.1
    · exact congrArg Prod.fst hZ₂.2.2.2.2.2.2.2
  have hZ₁φ : Z₁ φ = Z₁ (selPhi D.L p) := by
    rcases hφeq with h | h
    · rw [h]
    · rw [h, hZ₁.2.1, hZ'τ, extensionAction_zero, add_zero]
  obtain ⟨Cl, hCl, hz⟩ := hLoc D fr.d fr.k hk p hp2 hpDS hρ ⟨_, hτD⟩ ⟨φ, hφD'⟩ rfl hφeq true
    lam t (fr.halfResidue xB) a₀ η f Z₁ Z₂ _ _ _ (hLD (.inl p)) h1 hZτ (zmod_two_eq_ite _) hZ'τ
    hZτs hfτ hfφ hχτ hχφ heven hsel hφ0
  have key : (true = false ∨ (Z₁ φ).1 + prefixPairing D fr.d.lattice (Z₁ φ).2.1
      (Pi.single 0 (fr.halfResidue xB)) = 0) ↔
      fr.endpointPairing (Z₁ (selPhi D.L p)) (fr.halfResidue xB) = 0 := by
    rw [hZ₁φ]
    simp [CubeFrame.endpointPairing]
  exact ⟨Cl, hCl, fun q Tm hq => ⟨(hz q Tm hq).1, (hz q Tm hq).2.1, (hz q Tm hq).2.2.trans key⟩⟩

end CubeFrame

end B0198.Moment.Cube
