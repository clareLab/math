module

public import B0198.Moment.Cube.PlaceEntries
public import B0198.Moment.Cube.CornerPairing

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem latticeValue_double_right (hT : IsStableLattice D.ρ T) (x w : Lat D T) :
    latticeValue hT x (w + w) = 2 * latticeValue hT x w := by
  rw [latticeValue_add_right, two_mul]

theorem latticeValue_double_left (hT : IsStableLattice D.ρ T) (x w : Lat D T) :
    latticeValue hT (w + w) x = 2 * latticeValue hT w x := by
  rw [latticeValue_add_left, two_mul]

theorem betaResidue_zero_right (hT : IsStableLattice D.ρ T) (x : Residue D T 1) :
    betaResidue D T x 0 = 0 := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  have ex : ∃ b : ZMod 2, ∃ x₁ y₁ : Lat D T, (QuotientAddGroup.mk x₀ : Residue D T 1) =
      toResidue D T 1 x₁ ∧ (0 : Residue D T 1) = toResidue D T 1 y₁ ∧
      ∃ t : ℤ_[2], (t : ℚ_[2]) = normalScale D T * D.β x₁ y₁ ∧ b = PadicInt.toZMod t :=
    ⟨_, x₀, 0, rfl, rfl, latticeValue hT x₀ 0, rfl, rfl⟩
  obtain ⟨x₁, y₁, -, hy, t, ht, hb⟩ := Classical.epsilon_spec ex
  unfold betaResidue
  rw [hb]
  obtain ⟨w, hw, hw'⟩ := (mem_scaled_iff 1 y₁).mp hy.symm
  have hy₁ : y₁ = ⟨w, hw⟩ + ⟨w, hw⟩ := by
    apply Subtype.ext
    rw [← hw', pow_one, two_nsmul]
    rfl
  have htv : t = latticeValue hT x₁ y₁ := PadicInt.ext (ht.trans (latticeValue_coe hT x₁ y₁).symm)
  rw [htv, hy₁, latticeValue_double_right, map_mul, map_ofNat]
  exact zero_mul _

theorem betaResidue_zero_left (hT : IsStableLattice D.ρ T) (y : Residue D T 1) :
    betaResidue D T 0 y = 0 := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  have ex : ∃ b : ZMod 2, ∃ x₁ y₁ : Lat D T, (0 : Residue D T 1) = toResidue D T 1 x₁ ∧
      (QuotientAddGroup.mk y₀ : Residue D T 1) = toResidue D T 1 y₁ ∧
      ∃ t : ℤ_[2], (t : ℚ_[2]) = normalScale D T * D.β x₁ y₁ ∧ b = PadicInt.toZMod t :=
    ⟨_, 0, y₀, rfl, rfl, latticeValue hT 0 y₀, rfl, rfl⟩
  obtain ⟨x₁, y₁, hx, -, t, ht, hb⟩ := Classical.epsilon_spec ex
  unfold betaResidue
  rw [hb]
  obtain ⟨w, hw, hw'⟩ := (mem_scaled_iff 1 x₁).mp hx.symm
  have hx₁ : x₁ = ⟨w, hw⟩ + ⟨w, hw⟩ := by
    apply Subtype.ext
    rw [← hw', pow_one, two_nsmul]
    rfl
  have htv : t = latticeValue hT x₁ y₁ := PadicInt.ext (ht.trans (latticeValue_coe hT x₁ y₁).symm)
  rw [htv, hx₁, latticeValue_double_left, map_mul, map_ofNat]
  exact zero_mul _

theorem prefixPairing_zero_right' (hT : IsStableLattice D.ρ T) (s : PrefixRing D T k) :
    prefixPairing D T s 0 = 0 := by
  unfold prefixPairing
  exact Finset.sum_eq_zero fun e _ => betaResidue_zero_right hT _

theorem prefixPairing_zero_left' (hT : IsStableLattice D.ρ T) (s : PrefixRing D T k) :
    prefixPairing D T 0 s = 0 := by
  unfold prefixPairing
  exact Finset.sum_eq_zero fun e _ => betaResidue_zero_left hT _

theorem prefixQuadratic_zero' (hT : IsStableLattice D.ρ T) :
    prefixQuadratic D T (0 : PrefixRing D T k) = 0 := by
  unfold prefixQuadratic
  split_ifs
  · exact Finset.sum_eq_zero fun e _ => betaResidue_zero_left hT _
  · rfl

theorem prefixAction_zero' (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) : prefixAction D T η g (0 : PrefixRing D T k) = 0 := by
  funext e
  exact (map_zero (residueHom hT 1 g) : _)

theorem residueAction_of_rho (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {g : Gal(D.L/D.F)}
    (hg : D.ρ g = 1) (m : ℕ) (x : Residue D T m) : residueAction D T m g x = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueAction D T m g (toResidue D T m y) = toResidue D T m y
  rw [residueAction_mk hT]
  congr 1
  apply Subtype.ext
  change D.ρ g y = y
  rw [hg]
  rfl

theorem extensionAction_zero (d : LowDatum D) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) (g : Gal(D.L/D.F)) :
    extensionAction d η f g 0 = 0 := by
  have hT := lowLattice_isStable d
  unfold extensionAction
  change ((0 : ZMod 2) + prefixPairing D d.lattice (f g) (prefixAction D d.lattice η g 0) +
    0 * prefixQuadratic D d.lattice (f g), prefixAction D d.lattice η g 0 + (0 : ZMod 2) • f g,
      (0 : ZMod 2)) = 0
  rw [prefixAction_zero' hT.2, prefixPairing_zero_right' hT, prefix_zero_smul']
  simp

theorem extensionAction_trivial (d : LowDatum D) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) {g : Gal(D.L/D.F)} (hη : ∀ i, η i g = 0)
    (hf : f g = 0) (hρ : D.ρ g = 1) (x : Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f g x = x := by
  have hT := lowLattice_isStable d
  have hA : prefixAction D d.lattice η g x.2.1 = x.2.1 := by
    funext e
    change residueAction D d.lattice 1 g (x.2.1 (e + fun i => η i g)) = x.2.1 e
    rw [show (fun i => η i g) = 0 from funext hη, add_zero, residueAction_of_rho hT.2 hρ]
  have hs : x.2.2 • (0 : PrefixRing D d.lattice k) = 0 := by
    rcases zmod_two_cases x.2.2 with h | h <;> rw [h]
    · exact prefix_zero_smul' _
    · exact prefix_one_smul' _
  unfold extensionAction
  rw [hf, hA, prefixPairing_zero_left' hT, prefixQuadratic_zero' hT, hs, add_zero, add_zero,
    mul_zero, add_zero]

namespace CubeFrame

variable {fr : CubeFrame D} {t₀ t₁ : ActiveTuple fr.k D.F}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem control_inertia_invariant (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε))
    {f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    {e₀ e₁ : PrimeIdeal D.F} {s : Residue D fr.d.lattice 1}
    {Z : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k)}
    (hZ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f e₀ e₁ s Z) {p : PrimeIdeal D.F}
    (hpS : p ∉ enlargedSet D) (hpI : p ∉ fr.inactive) (hpP : ∀ i, p ≠ t₀.1 i ∧ p ≠ t₁.1 i)
    (hp0 : p ≠ e₀) (hp1 : p ≠ e₁) (g : Gal(D.L/D.F)) {i : Gal(D.L/D.F)}
    (hi : i ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) :
    Z (g * i) = Z g ∧ Z (i * g) = Z g := by
  have hZi := hZ.2.2.2.2.2.1 p hpS hpI hpP hp0 hp1 i hi
  have h0 := hadm (fun _ => false, false, false)
  have h1 := hadm (fun _ => true, false, false)
  refine ⟨?_, ?_⟩
  · rw [hZ.2.1, hZi, extensionAction_zero, add_zero]
  · rw [hZ.2.1, hZi, zero_add]
    refine extensionAction_trivial fr.d _ f (fun j => ?_) (hf.2.2.2.2.1 p hpS hpP i hi) ?_ _
    · have hq0 : t₀.1 j ∉ enlargedSet D := not_mem_enlargedSet_of_mem_candidates (h0.1 j)
      have hq1 : t₁.1 j ∉ enlargedSet D := not_mem_enlargedSet_of_mem_candidates (h1.1 j)
      show sectionScalar fr.d (t₁.1 j) 1 i - sectionScalar fr.d (t₀.1 j) 1 i = 0
      rw [(sectionScalar_spec fr.d hsec _ (odd_of_not_mem_enlargedSet hS hq1) hq1).2.2.2 p hpS
        (hpP j).2 i hi, (sectionScalar_spec fr.d hsec _ (odd_of_not_mem_enlargedSet hS hq0)
        hq0).2.2.2 p hpS (hpP j).1 i hi, sub_self]
    · obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
      exact D.unram p (fun h => hpS (hS.1 h)) _ hP hl _ hi

theorem entry_unramified (hLoc : Local.UnramifiedLocalEntryAtLevel)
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
    {p : PrimeIdeal D.F} (hpS : p ∉ enlargedSet D) (hpI : p ∉ fr.inactive)
    (hpP : ∀ i, p ≠ t₀.1 i ∧ p ≠ t₁.1 i) (hpA : p ≠ t₀.2.1 ∧ p ≠ t₁.2.1)
    (hpB : p ≠ t₀.2.2 ∧ p ≠ t₁.2.2) :
    fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ (.inl p) fun z =>
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary z := by
  have hLD := isLocalData hS hsec hsep (by omega) hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
    hZ₁ hZ₂ (.inl p)
  have hadm := hF.1
  have hp2 := odd_of_not_mem_enlargedSet hS hpS
  have heven : ∀ ε, Even (ord p (Quotient.out (fr.twistAt (cubeCorner t₀ t₁ ε)))) := by
    intro ε
    have hne' : ∀ y, positionPrime (cubeCorner t₀ t₁ ε) y ≠ p := by
      rintro (i | _ | _) h
      · simp only [positionPrime, cubeCorner] at h
        split_ifs at h with hi
        · exact (hpP i).2 h.symm
        · exact (hpP i).1 h.symm
      · simp only [positionPrime, cubeCorner] at h
        split_ifs at h with hi
        · exact hpA.2 h.symm
        · exact hpA.1 h.symm
      · simp only [positionPrime, cubeCorner] at h
        split_ifs at h with hi
        · exact hpB.2 h.symm
        · exact hpB.1 h.symm
    have hχ := fr.quadraticCharacter_twistAt_selTau hS hsec _ (hadm ε) p hp2 hpS hpI
      (fun i e => hne' (.inl i) e.symm) (fun e => hne' (.inr false) e.symm)
      (fun e => hne' (.inr true) e.symm)
    by_contra hodd
    have h1 := (quadraticBit_selTau_eq_one_iff (L := D.L) _ p hp2).mpr hodd
    rw [(quadraticBit_eq_zero_iff _ _).mpr hχ] at h1
    exact zero_ne_one h1
  have hinv : ∀ g i : decomposition D.L (.inl p),
      i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      Z₁ (g * i).1 = Z₁ g.1 ∧ Z₁ (i * g).1 = Z₁ g.1 ∧ Z₂ (g * i).1 = Z₂ g.1 ∧
        Z₂ (i * g).1 = Z₂ g.1 := by
    intro g i hi
    obtain ⟨a1, a2⟩ := control_inertia_invariant hS hsec hadm hf hZ₁ hpS hpI hpP hpA.1 hpA.2 g.1 hi
    obtain ⟨b1, b2⟩ := control_inertia_invariant hS hsec hadm hf hZ₂ hpS hpI hpP hpB.1 hpB.2 g.1 hi
    exact ⟨a1, a2, b1, b2⟩
  have hfun : ∀ g h : decomposition D.L (.inl p), (∀ ε, c ε g.1 = c ε h.1) → Z₁ g.1 = Z₁ h.1 →
      Z₂ g.1 = Z₂ h.1 → fr.cornerInterpolant c Z₁ Z₂ g.1 = fr.cornerInterpolant c Z₁ Z₂ h.1 := by
    intro g h hc h1 h2
    unfold cornerInterpolant
    rw [show (fun ε => c ε g.1) = fun ε => c ε h.1 from funext hc, h1, h2]
  obtain ⟨Cl, hCl, hz⟩ := hLoc D fr.d fr.k hk p hp2 (fun h => hpS (hS.1 h)) _ _ f Z₁ Z₂ _ _ _ hLD
    heven hinv hfun
  exact ⟨Cl, hCl, hz⟩

end CubeFrame

end B0198.Moment.Cube
