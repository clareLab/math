module

public import B0198.Moment.Cube.TameValues

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum} {k : ℕ}

theorem coefficient_eq_of_low (d : LowDatum D) (Zs : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F))
    (hsep : IsSeparating d Zs E) (η : Gal(D.L/D.F) → Fin k → ZMod 2)
    (Y yt : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hlc : IsLocallyConstant fun g => Y g - yt g)
    (hcross : ∀ g h (I : Finset (Fin k)), I.card < k →
      monomialCoefficient I (Y (g * h) - yt (g * h)) = monomialCoefficient I (Y g - yt g) +
        residueAction D d.lattice 1 g (monomialCoefficient I fun e => (Y h - yt h) (e + η g)))
    (htop : ∀ g, monomialCoefficient Finset.univ (Y g) = monomialCoefficient Finset.univ (yt g))
    (htame : ∀ g ∈ tameGenerators D Zs, ∀ I : Finset (Fin k), I.card < k →
      monomialCoefficient I (Y g) = monomialCoefficient I (yt g))
    (hE : ∀ g ∈ E, ∀ I : Finset (Fin k), I.card < k →
      monomialCoefficient I (Y g) = monomialCoefficient I (yt g)) : Y = yt := by
  have hT := lowLattice_stable d
  have hsub : ∀ g I, monomialCoefficient I (Y g - yt g) =
      monomialCoefficient I (Y g) - monomialCoefficient I (yt g) :=
    fun g I => monomialCoefficient_sub I (Y g) (yt g)
  have key := eq_zero_of_crossed_low (M := Residue D d.lattice 1) residue_add_self
    (fun g => residueHom hT 1 g) η (fun g => Y g - yt g) hcross
    (fun g => by rw [hsub, htop, sub_self])
    (fun z => IsLocallyConstant z ∧ (∀ g ∈ tameGenerators D Zs, z g = 0) ∧ ∀ g ∈ E, z g = 0)
    (fun I hI => ⟨hlc.comp (monomialCoefficient I), fun g hg => by
      beta_reduce
      rw [hsub, htame g hg I hI, sub_self], fun g hg => by
      beta_reduce
      rw [hsub, hE g hg I hI, sub_self]⟩)
    (fun z hz hQ g => by rw [hsep.1 z hQ.1 hz hQ.2.1 hQ.2.2]; rfl)
  funext g
  exact sub_eq_zero.mp (key g)

theorem cornerDifference_zero (I : Finset (Fin k)) {M : Type} [AddCommGroup M] :
    cornerDifference (fun _ : Fin k → Bool => (0 : M)) I = 0 := by
  unfold cornerDifference
  simp

theorem cornerDifference_const {M : Type} [AddCommGroup M] (v : M) (I : Finset (Fin k)) :
    cornerDifference (fun _ : Fin k → Bool => v) I = if I = ∅ then v else 0 := by
  unfold cornerDifference
  rw [← Finset.sum_smul]
  have h := sum_interval_sign' ∅ I (Finset.empty_subset I)
  rw [Finset.filter_true_of_mem (fun J _ => Finset.empty_subset J)] at h
  rw [h]
  by_cases hI : I = ∅
  · subst hI
    simp
  · rw [ite_eq_right (fun e => hI e.symm), ite_eq_right hI, zero_smul]

theorem monomialCoefficient_single {T : Set (Space D.n)} (s : Residue D T 1)
    (I : Finset (Fin k)) :
    monomialCoefficient I (Pi.single (0 : Fin k → ZMod 2) s) = if I = ∅ then s else 0 := by
  unfold monomialCoefficient
  rw [Finset.sum_eq_single (0 : Fin k → ZMod 2)]
  · rw [Pi.single_eq_same]
    by_cases hI : I = ∅
    · subst hI
      simp
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have : ¬ ∀ j ∈ I, (0 : Fin k → ZMod 2) j = 1 := fun h => zmod_zero_ne_one (h i hi)
      rw [ite_eq_right this, ite_eq_right hI]
  · intro e _ he
    rw [Pi.single_eq_of_ne he, ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

namespace CubeFrame

variable {fr : CubeFrame D}

theorem halfResidue_mk (u : Lat D fr.d.lattice) :
    fr.halfResidue (toResidue D fr.d.lattice 2 (2 • u)) = toResidue D fr.d.lattice 1 u := by
  obtain ⟨y, hy, hs⟩ := Classical.epsilon_spec (p := fun s => ∃ y : Lat D fr.d.lattice,
    toResidue D fr.d.lattice 2 (2 • u) = toResidue D fr.d.lattice 2 (2 • y) ∧
      s = toResidue D fr.d.lattice 1 y) ⟨_, u, rfl, rfl⟩
  change Classical.epsilon _ = _
  rw [hs]
  refine (toResidue_one_eq_of_pow (r := 1) (j := 2) (by norm_num) ?_).symm
  rw [pow_one]
  exact hy

theorem divide_label (hk : 1 ≤ fr.k) {x : Residue D fr.d.lattice (fr.k + 1)}
    (h1 : residueMap D fr.d.lattice (fr.k + 1) 1 x = 0) :
    divideResidue 1 (fr.k + 1) x = fr.halfResidue (residueMap D fr.d.lattice (fr.k + 1) 2 x) := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp
    (mem_powerMultiples_one (j := fr.k + 1) (by omega) h1)
  rw [divideResidue_mk (by omega), residueMap_mk (by omega), pow_one, halfResidue_mk]

def IsCornerFamily (fr : CubeFrame D) (t₀ t₁ : ActiveTuple fr.k D.F)
    (c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1))
    (ℓ : fr.StrictLabel (fr.k + 1)) : Prop :=
  (∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε)) ∧
  (∀ ε, c ε ∈ representatives fr.d (fr.k + 1) (fr.twistAt (cubeCorner t₀ t₁ ε))) ∧
  (∀ ε, fr.strictLabel (fr.k + 1) (cubeCorner t₀ t₁ ε) (c ε) = ℓ) ∧
  ∀ ε g, residueMap D fr.d.lattice (fr.k + 1) 1 (c ε g) = fr.d.column g

def cornerInterpolant (fr : CubeFrame D)
    (c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1))
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k)) (g : Gal(D.L/D.F)) :
    Local.GroupRing D fr.d.lattice fr.k (fr.k + 4) :=
  interpolantOf (fr.k + 1) (fr.k + 4) (fun ε => c ε g) (Z₁ g) (Z₂ g)

variable {t₀ t₁ : ActiveTuple fr.k D.F}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem cornerInterpolant_defect (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hF : fr.IsCornerFamily t₀ t₁ c ℓ)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k)) (g h : Gal(D.L/D.F))
    (ε : Local.Corner fr.k) :
    residueMap D fr.d.lattice (fr.k + 4) (fr.k + 1) (Local.specialization ε
      (fr.cornerInterpolant c Z₁ Z₂ g + Local.groupRingAction
        (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
        (Local.differenceVector (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i))
          (twistDifference fr.d t₀.2.1 t₁.2.1) (twistDifference fr.d t₀.2.2 t₁.2.2) g) g
        (fr.cornerInterpolant c Z₁ Z₂ h) - fr.cornerInterpolant c Z₁ Z₂ (g * h))) = 0 := by
  obtain ⟨hadm, hc, hℓ, hcol⟩ := hF
  have hT := lowLattice_stable fr.d
  have hdiv := fun x => fr.corner_divisibility hS hsec hsep t₀ t₁ hadm c hc ℓ hℓ hcol x
  rw [specialization_sub, specialization_add,
    specialization_twisted hT ε _ _ _ g (cubeCorner_character hS hsec hadm ε g),
    residueMap_sub (by omega), residueMap_add (by omega), residueMap_twistedAction hT (by omega)]
  unfold cornerInterpolant
  rw [specialization_interpolantOf (by omega) _ _ _ (hdiv g),
    specialization_interpolantOf (by omega) _ _ _ (hdiv h),
    specialization_interpolantOf (by omega) _ _ _ (hdiv (g * h)), (hc ε).2.1 g h, sub_self]

theorem label_first_column (hS : IsEnlargedSet D (enlargedSet D))
    (hF : fr.IsCornerFamily t₀ t₁ c ℓ) :
    residueMap D fr.d.lattice (fr.k + 1) 1 ℓ.2.2.2.1 = 0 := by
  obtain ⟨hadm, -, hℓ, hcol⟩ := hF
  have hA := not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, false)).2.1
  have h := tame_label (q := t₀.2.1) hℓ (fun _ => false, false, false) (y := .inr false) rfl
  change c _ _ = ℓ.2.2.2.1 at h
  rw [← h, hcol]
  exact column_inertia hS fr.d hA (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hA)).1

theorem label_second_column (hS : IsEnlargedSet D (enlargedSet D))
    (hF : fr.IsCornerFamily t₀ t₁ c ℓ) :
    residueMap D fr.d.lattice (fr.k + 1) 1 ℓ.2.2.2.2 = 0 := by
  obtain ⟨hadm, -, hℓ, hcol⟩ := hF
  have hB := not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, false)).2.2.1
  have h := tame_label (q := t₀.2.2) hℓ (fun _ => false, false, false) (y := .inr true) rfl
  change c _ _ = ℓ.2.2.2.2 at h
  rw [← h, hcol]
  exact column_inertia hS fr.d hB (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hB)).1

theorem coefficientChoice_free {T : Set (Space D.n)} {N n r : ℕ}
    (b : (Fin k → Bool) → Residue D T N) (w : Finset (Fin k) → Residue D T n)
    {I : Finset (Fin k)} (h : ¬ I.card + r < N) : coefficientChoice N n r b w I = w I := by
  unfold coefficientChoice
  rw [ite_eq_right h]

theorem coefficient_first (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 1 ≤ fr.k) (hF : fr.IsCornerFamily t₀ t₁ c ℓ) (hne : ∀ i, t₀.1 i ≠ t₁.1 i)
    (hneA : t₀.2.1 ≠ t₁.2.1)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2)
    (x : Residue D fr.d.lattice 2) (hx : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.1 = x)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ₁ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.1 t₁.2.1 (fr.halfResidue x) Z₁)
    (hZ₂ : IsLocallyConstant Z₂) (g : Gal(D.L/D.F)) (e : Fin fr.k → ZMod 2) :
    residueMap D fr.d.lattice (fr.k + 4) 1 (sliceA (fr.cornerInterpolant c Z₁ Z₂ g) e) =
      (Z₁ g).2.1 e + (Z₁ g).2.2 • f g e := by
  classical
  have hF' := hF
  obtain ⟨hadm, hc, hℓ, hcol⟩ := hF
  have hT := lowLattice_stable fr.d
  have hdiv := fun y => fr.corner_divisibility hS hsec hsep t₀ t₁ hadm c hc ℓ hℓ hcol y
  have hFr : ∀ y e, residueMap D fr.d.lattice (fr.k + 4) 1
      (sliceSum (fr.cornerInterpolant c Z₁ Z₂ y) e) = f y e :=
    fun y e => prefix_coefficient hS hsec hsep hk t₀ t₁ hadm hne c hc ℓ hℓ hcol hlab f hf Z₁ Z₂ y e
  let η : Fin fr.k → Gal(D.L/D.F) → ZMod 2 := fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)
  let Y : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k := fun y e =>
    residueMap D fr.d.lattice (fr.k + 4) 1 (sliceA (fr.cornerInterpolant c Z₁ Z₂ y) e)
  let yt : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k := fun y => (Z₁ y).2.1 + (Z₁ y).2.2 • f y
  have hmc : ∀ (X : Local.GroupRing D fr.d.lattice fr.k (fr.k + 4)) (t : Local.GroupRing D
      fr.d.lattice fr.k (fr.k + 4) → (Fin fr.k → ZMod 2) → Residue D fr.d.lattice (fr.k + 4))
      (I : Finset (Fin fr.k)), monomialCoefficient I
        (fun e => residueMap D fr.d.lattice (fr.k + 4) 1 (t X e)) =
        residueMap D fr.d.lattice (fr.k + 4) 1 (monomialCoefficient I (t X)) :=
    fun X t I => monomialCoefficient_map
      (residueMapHom (D := D) (T := fr.d.lattice) (n := fr.k + 4) (l := 1) (by omega)) I (t X)
  have hsub : ∀ (I : Finset (Fin fr.k)) (a b : PrefixRing D fr.d.lattice fr.k),
      monomialCoefficient I (a - b) = monomialCoefficient I a - monomialCoefficient I b :=
    fun I a b => monomialCoefficient_sub I a b
  have hadd : ∀ (I : Finset (Fin fr.k)) (a b : PrefixRing D fr.d.lattice fr.k),
      monomialCoefficient I (a + b) = monomialCoefficient I a + monomialCoefficient I b :=
    fun I a b => monomialCoefficient_add I a b
  have hYcoef : ∀ y I, monomialCoefficient I (Y y) = residueMap D fr.d.lattice (fr.k + 4) 1
      (coefficientChoice (fr.k + 1) (fr.k + 4) 1 (cornerFamilies fun ε => c ε y).2.1
        (topCoefficient (fr.k + 1) (fr.k + 4) (cornerFamilies fun ε => c ε y).1 (Z₁ y)) I) := by
    intro y I
    rw [hmc _ sliceA]
    unfold cornerInterpolant
    rw [(slices_interpolantOf _ _ _ _ _).2.1, monomialCoefficient_prefixInterpolant]
  have hlow : ∀ y (I : Finset (Fin fr.k)), I.card < fr.k → monomialCoefficient I (Y y) =
      divideResidue (I.card + 1) (fr.k + 1)
        (cornerDifference (cornerFamilies fun ε => c ε y).2.1 I) := by
    intro y I hI
    rw [hYcoef, coefficientChoice_mod_two (by omega) _ _ (hdiv y).2.1 (by omega)]
  have hfcoef : ∀ y I, monomialCoefficient I (f y) = residueMap D fr.d.lattice (fr.k + 4) 1
      (coefficientChoice (fr.k + 1) (fr.k + 4) 0 (cornerFamilies fun ε => c ε y).1 0 I) := by
    intro y I
    have e1 : f y = fun e => residueMap D fr.d.lattice (fr.k + 4) 1
        (sliceSum (fr.cornerInterpolant c Z₁ Z₂ y) e) := funext fun e => (hFr y e).symm
    rw [e1, hmc _ sliceSum]
    unfold cornerInterpolant
    rw [(slices_interpolantOf _ _ _ _ _).1, monomialCoefficient_prefixInterpolant]
  have hytcoef : ∀ y I, monomialCoefficient I (yt y) =
      monomialCoefficient I (Z₁ y).2.1 + (Z₁ y).2.2 • monomialCoefficient I (f y) := by
    intro y I
    rw [← monomialCoefficient_smul']
    exact hadd I _ _
  have hZ0 : ∀ y, Z₁ y = 0 → ∀ I, monomialCoefficient I (yt y) = 0 := by
    intro y hy I
    rw [hytcoef, hy]
    change monomialCoefficient I (0 : PrefixRing D fr.d.lattice fr.k) +
      (0 : ZMod 2) • monomialCoefficient I (f y) = 0
    rw [monomialCoefficient_zero, residue_zero_smul', add_zero]
  have hinj : ∀ ε (i : Fin fr.k), positionPrime (cubeCorner t₀ t₁ ε) (.inr false) ≠
      positionPrime (cubeCorner t₀ t₁ ε) (.inl i) := by
    intro ε i h
    have := cornerPrime_injective (hadm ε) h
    simp at this
  have hP : ∀ i, t₀.2.1 ≠ t₀.1 i ∧ t₀.2.1 ≠ t₁.1 i ∧ t₁.2.1 ≠ t₀.1 i ∧ t₁.2.1 ≠ t₁.1 i :=
    fun i => ⟨hinj (fun _ => false, false, false) i, hinj (fun _ => true, false, false) i,
      hinj (fun _ => false, true, false) i, hinj (fun _ => true, true, false) i⟩
  have hagree : ∀ (δ : Fin fr.k → Bool) (y : Fin fr.k ⊕ Bool), y ≠ .inr false →
      positionPrime (cubeCorner t₀ t₁ (δ, false, false)) y =
        positionPrime (cubeCorner t₀ t₁ (δ, true, false)) y := by
    intro δ y hy
    rcases y with i | b
    · rfl
    · cases b
      · exact absurd rfl hy
      · rfl
  have key : Y = yt := by
    refine coefficient_eq_of_low fr.d _ _ hsep (fun y i => η i y) Y yt ?_ ?_ ?_ ?_ ?_
    · have hC : IsLocallyConstant (fr.cornerInterpolant c Z₁ Z₂) :=
        isLocallyConstant_interpolantOf _ _ c Z₁ Z₂ (fun ε => (hc ε).1) hZ₁.1 hZ₂
      have hY : IsLocallyConstant Y := hC.comp fun X e =>
        residueMap D fr.d.lattice (fr.k + 4) 1 (sliceA X e)
      have hyt : IsLocallyConstant yt := IsLocallyConstant.comp₂ hZ₁.1 hf.1
        fun z s => z.2.1 + z.2.2 • s
      exact IsLocallyConstant.comp₂ hY hyt fun a b => a - b
    · intro g h I hI
      have hU := fr.cornerInterpolant_defect hS hsec hsep hF' Z₁ Z₂ g h
      have hsl := (slice_coefficients (N := fr.k + 1) (n := fr.k + 4) (by omega) _ hU I).2.1
      have h0 := residueMap_one_of_mem (n := fr.k + 4) (by omega)
        (by omega : 1 ≤ fr.k + 1 - (1 + I.card)) hsl
      rw [show sliceA (fr.cornerInterpolant c Z₁ Z₂ g + Local.groupRingAction
          (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
          (Local.differenceVector η (twistDifference fr.d t₀.2.1 t₁.2.1)
            (twistDifference fr.d t₀.2.2 t₁.2.2) g) g (fr.cornerInterpolant c Z₁ Z₂ h) -
          fr.cornerInterpolant c Z₁ Z₂ (g * h)) = fun e =>
            (sliceA (fr.cornerInterpolant c Z₁ Z₂ g) e + sliceA (Local.groupRingAction
              (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
              (Local.differenceVector η (twistDifference fr.d t₀.2.1 t₁.2.1)
                (twistDifference fr.d t₀.2.2 t₁.2.2) g) g (fr.cornerInterpolant c Z₁ Z₂ h)) e) -
            sliceA (fr.cornerInterpolant c Z₁ Z₂ (g * h)) e from
          funext fun e => sliceA_add_sub _ _ _ e, monomialCoefficient_sub,
        monomialCoefficient_add, residueMap_sub (by omega), residueMap_add (by omega),
        ← hmc _ sliceA, ← hmc _ sliceA, ← hmc _ sliceA] at h0
      have hact : (fun e => residueMap D fr.d.lattice (fr.k + 4) 1 (sliceA (Local.groupRingAction
          (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
          (Local.differenceVector η (twistDifference fr.d t₀.2.1 t₁.2.1)
            (twistDifference fr.d t₀.2.2 t₁.2.2) g) g (fr.cornerInterpolant c Z₁ Z₂ h)) e)) =
          prefixAction D fr.d.lattice η g (Y h) +
            (Z₁ g).2.2 • prefixAction D fr.d.lattice η g (f h) := by
        funext e
        rw [coefficient_sliceA hT (by omega), ite_sub_eq_add, hFr h]
        dsimp only [Local.differenceVector]
        rw [← hZ₁.2.2.1 g]
        rfl
      have hPA : ∀ s : PrefixRing D fr.d.lattice fr.k,
          monomialCoefficient I (prefixAction D fr.d.lattice η g s) =
            residueAction D fr.d.lattice 1 g
              (monomialCoefficient I fun e => s (e + fun i => η i g)) :=
        fun s => monomialCoefficient_map (residueHom hT 1 g) I _
      rw [hact, hadd, monomialCoefficient_smul', hPA, hPA] at h0
      have eY := (sub_eq_zero.mp h0).symm
      have htc := coefficient_target_crossed hT fr.d rfl η f Z₁ g h (hf.2.1 g h) (hZ₁.2.1 g h)
      have eyt : monomialCoefficient I (yt (g * h)) = monomialCoefficient I (yt g) +
          residueAction D fr.d.lattice 1 g
            (monomialCoefficient I fun e => yt h (e + fun i => η i g)) +
            (Z₁ g).2.2 • residueAction D fr.d.lattice 1 g
              (monomialCoefficient I fun e => f h (e + fun i => η i g)) := by
        change monomialCoefficient I ((Z₁ (g * h)).2.1 + (Z₁ (g * h)).2.2 • f (g * h)) = _
        rw [htc, hadd, hadd, monomialCoefficient_smul', hPA, hPA]
      have htr : (monomialCoefficient I fun e => (Y h - yt h) (e + fun i => η i g)) =
          (monomialCoefficient I fun e => Y h (e + fun i => η i g)) -
            monomialCoefficient I fun e => yt h (e + fun i => η i g) :=
        monomialCoefficient_sub I _ _
      rw [hsub, hsub, eY, eyt, htr]
      change _ = _ + residueHom hT 1 g _
      rw [map_sub, residueHom_apply, residueHom_apply]
      abel
    · intro y
      rw [hYcoef, hytcoef, hfcoef]
      rw [coefficientChoice_free (r := 1) (I := Finset.univ) _ _ (by simp)]
      unfold topCoefficient
      rw [ite_eq_left rfl, residueMap_liftResidue (by omega)]
    · rintro y ⟨q, hqS, hqI, hq2, rfl⟩ I hI
      have hτ := (selTau_spec (L := D.L) q hq2).1
      rw [hlow _ I hI]
      by_cases hA : q = t₀.2.1 ∨ q = t₁.2.1
      · have hℓ1 : ℓ.2.2.2.1 ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 1 :=
          mem_powerMultiples_one (by omega) (label_first_column hS hF')
        have hfam : (cornerFamilies fun ε => c ε (selTau D.L q)).2.1 =
            fun _ => if q = t₀.2.1 then ℓ.2.2.2.1 else -ℓ.2.2.2.1 := by
          funext δ
          change c (δ, false, false) (selTau D.L q) - c (δ, true, false) (selTau D.L q) = _
          rcases hA with rfl | rfl
          · obtain ⟨h1, h2⟩ := tame_selected hS hsec hadm hc hℓ hqS hqI (δ, false, false)
              (δ, true, false) (.inr false) (hagree δ) rfl
              fun h : t₁.2.1 = t₀.2.1 => hneA h.symm
            rw [h1, h2, sub_zero, ite_eq_left rfl]
            rfl
          · obtain ⟨h1, h2⟩ := tame_selected hS hsec hadm hc hℓ hqS hqI (δ, true, false)
              (δ, false, false) (.inr false) (fun y hy => (hagree δ y hy).symm) rfl
              fun h : t₀.2.1 = t₁.2.1 => hneA h
            rw [h1, h2, zero_sub, ite_eq_right (fun h => hneA h.symm)]
            rfl
        have hfτ : f (selTau D.L q) = 0 := by
          refine hf.2.2.2.2.1 q hqS (fun i => ?_) _ hτ
          rcases hA with rfl | rfl
          · exact ⟨(hP i).1, (hP i).2.1⟩
          · exact ⟨(hP i).2.2.1, (hP i).2.2.2⟩
        have hZτ : Z₁ (selTau D.L q) =
            ((Z₁ (selTau D.L q)).1, Pi.single 0 (fr.halfResidue x), 1) := by
          rcases hA with rfl | rfl
          · rw [← hZ₁.2.2.2.2.2.2.1]
          · rw [← hZ₁.2.2.2.2.2.2.2]
        have hyt : yt (selTau D.L q) = Pi.single 0 (fr.halfResidue x) := by
          change (Z₁ (selTau D.L q)).2.1 + (Z₁ (selTau D.L q)).2.2 • f (selTau D.L q) = _
          rw [hZτ, hfτ]
          change Pi.single 0 (fr.halfResidue x) + (1 : ZMod 2) • (0 : PrefixRing D fr.d.lattice
            fr.k) = _
          rw [prefix_one_smul', add_zero]
        rw [hyt, monomialCoefficient_single, hfam, cornerDifference_const]
        by_cases hI0 : I = ∅
        · subst hI0
          rw [ite_eq_left rfl, ite_eq_left rfl, Finset.card_empty, zero_add]
          by_cases hq : q = t₀.2.1
          · rw [ite_eq_left hq, divide_label hk (label_first_column hS hF'), hx]
          · rw [ite_eq_right hq, divideResidue_neg (by omega) hℓ1,
              divide_label hk (label_first_column hS hF'), hx]
        · rw [ite_eq_right hI0, ite_eq_right hI0, divideResidue_zero (by omega)]
      · have hfam : (cornerFamilies fun ε => c ε (selTau D.L q)).2.1 = fun _ => 0 := by
          funext δ
          change c (δ, false, false) (selTau D.L q) - c (δ, true, false) (selTau D.L q) = 0
          rw [tame_eq_of_agree hS hsec hadm hc hℓ hqS hqI (δ, false, false) (δ, true, false)
            (.inr false) (hagree δ) (fun h => hA (Or.inl h.symm)) (fun h => hA (Or.inr h.symm)),
            sub_self]
        have hZτ : Z₁ (selTau D.L q) = 0 := by
          by_cases hPq : ∃ i, q = t₀.1 i ∨ q = t₁.1 i
          · obtain ⟨i, hi⟩ := hPq
            refine hZ₁.2.2.2.2.1 (.inl q) (Or.inr (Or.inr ⟨i, ?_⟩)) _
              (Ideal.inertia_le_stabilizer _ hτ)
            rcases hi with hi | hi
            · exact Or.inl (congrArg Sum.inl hi)
            · exact Or.inr (congrArg Sum.inl hi)
          · exact hZ₁.2.2.2.2.2.1 q hqS hqI (fun i => ⟨fun h => hPq ⟨i, Or.inl h⟩,
              fun h => hPq ⟨i, Or.inr h⟩⟩) (fun h => hA (Or.inl h)) (fun h => hA (Or.inr h)) _ hτ
        rw [hfam, cornerDifference_zero, divideResidue_zero (by omega), hZ0 _ hZτ]
    · intro y hy I hI
      have hcv : ∀ ε, c ε y = ℓ.1 ⟨y, hy⟩ := fun ε => congrFun (congrArg Prod.fst (hℓ ε)) ⟨y, hy⟩
      have hfam : (cornerFamilies fun ε => c ε y).2.1 = fun _ => 0 := by
        funext δ
        change c (δ, false, false) y - c (δ, true, false) y = 0
        rw [hcv, hcv, sub_self]
      rw [hlow y I hI, hfam, cornerDifference_zero, divideResidue_zero (by omega),
        hZ0 _ (hZ₁.2.2.2.1 y hy)]
  exact congrFun (congrFun key g) e

theorem coefficient_second (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 1 ≤ fr.k) (hF : fr.IsCornerFamily t₀ t₁ c ℓ) (hne : ∀ i, t₀.1 i ≠ t₁.1 i)
    (hneB : t₀.2.2 ≠ t₁.2.2)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2)
    (x : Residue D fr.d.lattice 2) (hx : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.2 = x)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ₂ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.2 t₁.2.2 (fr.halfResidue x) Z₂)
    (hZ₁ : IsLocallyConstant Z₁) (g : Gal(D.L/D.F)) (e : Fin fr.k → ZMod 2) :
    residueMap D fr.d.lattice (fr.k + 4) 1 (sliceB (fr.cornerInterpolant c Z₁ Z₂ g) e) =
      (Z₂ g).2.1 e + (Z₂ g).2.2 • f g e := by
  classical
  have hF' := hF
  obtain ⟨hadm, hc, hℓ, hcol⟩ := hF
  have hT := lowLattice_stable fr.d
  have hdiv := fun y => fr.corner_divisibility hS hsec hsep t₀ t₁ hadm c hc ℓ hℓ hcol y
  have hFr : ∀ y e, residueMap D fr.d.lattice (fr.k + 4) 1
      (sliceSum (fr.cornerInterpolant c Z₁ Z₂ y) e) = f y e :=
    fun y e => prefix_coefficient hS hsec hsep hk t₀ t₁ hadm hne c hc ℓ hℓ hcol hlab f hf Z₁ Z₂ y e
  let η : Fin fr.k → Gal(D.L/D.F) → ZMod 2 := fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)
  let Y : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k := fun y e =>
    residueMap D fr.d.lattice (fr.k + 4) 1 (sliceB (fr.cornerInterpolant c Z₁ Z₂ y) e)
  let yt : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k := fun y => (Z₂ y).2.1 + (Z₂ y).2.2 • f y
  have hmc : ∀ (X : Local.GroupRing D fr.d.lattice fr.k (fr.k + 4)) (t : Local.GroupRing D
      fr.d.lattice fr.k (fr.k + 4) → (Fin fr.k → ZMod 2) → Residue D fr.d.lattice (fr.k + 4))
      (I : Finset (Fin fr.k)), monomialCoefficient I
        (fun e => residueMap D fr.d.lattice (fr.k + 4) 1 (t X e)) =
        residueMap D fr.d.lattice (fr.k + 4) 1 (monomialCoefficient I (t X)) :=
    fun X t I => monomialCoefficient_map
      (residueMapHom (D := D) (T := fr.d.lattice) (n := fr.k + 4) (l := 1) (by omega)) I (t X)
  have hsub : ∀ (I : Finset (Fin fr.k)) (a b : PrefixRing D fr.d.lattice fr.k),
      monomialCoefficient I (a - b) = monomialCoefficient I a - monomialCoefficient I b :=
    fun I a b => monomialCoefficient_sub I a b
  have hadd : ∀ (I : Finset (Fin fr.k)) (a b : PrefixRing D fr.d.lattice fr.k),
      monomialCoefficient I (a + b) = monomialCoefficient I a + monomialCoefficient I b :=
    fun I a b => monomialCoefficient_add I a b
  have hYcoef : ∀ y I, monomialCoefficient I (Y y) = residueMap D fr.d.lattice (fr.k + 4) 1
      (coefficientChoice (fr.k + 1) (fr.k + 4) 1 (cornerFamilies fun ε => c ε y).2.2.1
        (topCoefficient (fr.k + 1) (fr.k + 4) (cornerFamilies fun ε => c ε y).1 (Z₂ y)) I) := by
    intro y I
    rw [hmc _ sliceB]
    unfold cornerInterpolant
    rw [(slices_interpolantOf _ _ _ _ _).2.2, monomialCoefficient_prefixInterpolant]
  have hlow : ∀ y (I : Finset (Fin fr.k)), I.card < fr.k → monomialCoefficient I (Y y) =
      divideResidue (I.card + 1) (fr.k + 1)
        (cornerDifference (cornerFamilies fun ε => c ε y).2.2.1 I) := by
    intro y I hI
    rw [hYcoef, coefficientChoice_mod_two (by omega) _ _ (hdiv y).2.2.1 (by omega)]
  have hfcoef : ∀ y I, monomialCoefficient I (f y) = residueMap D fr.d.lattice (fr.k + 4) 1
      (coefficientChoice (fr.k + 1) (fr.k + 4) 0 (cornerFamilies fun ε => c ε y).1 0 I) := by
    intro y I
    have e1 : f y = fun e => residueMap D fr.d.lattice (fr.k + 4) 1
        (sliceSum (fr.cornerInterpolant c Z₁ Z₂ y) e) := funext fun e => (hFr y e).symm
    rw [e1, hmc _ sliceSum]
    unfold cornerInterpolant
    rw [(slices_interpolantOf _ _ _ _ _).1, monomialCoefficient_prefixInterpolant]
  have hytcoef : ∀ y I, monomialCoefficient I (yt y) =
      monomialCoefficient I (Z₂ y).2.1 + (Z₂ y).2.2 • monomialCoefficient I (f y) := by
    intro y I
    rw [← monomialCoefficient_smul']
    exact hadd I _ _
  have hZ0 : ∀ y, Z₂ y = 0 → ∀ I, monomialCoefficient I (yt y) = 0 := by
    intro y hy I
    rw [hytcoef, hy]
    change monomialCoefficient I (0 : PrefixRing D fr.d.lattice fr.k) +
      (0 : ZMod 2) • monomialCoefficient I (f y) = 0
    rw [monomialCoefficient_zero, residue_zero_smul', add_zero]
  have hinj : ∀ ε (i : Fin fr.k), positionPrime (cubeCorner t₀ t₁ ε) (.inr true) ≠
      positionPrime (cubeCorner t₀ t₁ ε) (.inl i) := by
    intro ε i h
    have := cornerPrime_injective (hadm ε) h
    simp at this
  have hP : ∀ i, t₀.2.2 ≠ t₀.1 i ∧ t₀.2.2 ≠ t₁.1 i ∧ t₁.2.2 ≠ t₀.1 i ∧ t₁.2.2 ≠ t₁.1 i :=
    fun i => ⟨hinj (fun _ => false, false, false) i, hinj (fun _ => true, false, false) i,
      hinj (fun _ => false, false, true) i, hinj (fun _ => true, false, true) i⟩
  have hagree : ∀ (δ : Fin fr.k → Bool) (y : Fin fr.k ⊕ Bool), y ≠ .inr true →
      positionPrime (cubeCorner t₀ t₁ (δ, false, false)) y =
        positionPrime (cubeCorner t₀ t₁ (δ, false, true)) y := by
    intro δ y hy
    rcases y with i | b
    · rfl
    · cases b
      · rfl
      · exact absurd rfl hy
  have key : Y = yt := by
    refine coefficient_eq_of_low fr.d _ _ hsep (fun y i => η i y) Y yt ?_ ?_ ?_ ?_ ?_
    · have hC : IsLocallyConstant (fr.cornerInterpolant c Z₁ Z₂) :=
        isLocallyConstant_interpolantOf _ _ c Z₁ Z₂ (fun ε => (hc ε).1) hZ₁ hZ₂.1
      have hY : IsLocallyConstant Y := hC.comp fun X e =>
        residueMap D fr.d.lattice (fr.k + 4) 1 (sliceB X e)
      have hyt : IsLocallyConstant yt := IsLocallyConstant.comp₂ hZ₂.1 hf.1
        fun z s => z.2.1 + z.2.2 • s
      exact IsLocallyConstant.comp₂ hY hyt fun a b => a - b
    · intro g h I hI
      have hU := fr.cornerInterpolant_defect hS hsec hsep hF' Z₁ Z₂ g h
      have hsl := (slice_coefficients (N := fr.k + 1) (n := fr.k + 4) (by omega) _ hU I).2.2.1
      have h0 := residueMap_one_of_mem (n := fr.k + 4) (by omega)
        (by omega : 1 ≤ fr.k + 1 - (1 + I.card)) hsl
      rw [show sliceB (fr.cornerInterpolant c Z₁ Z₂ g + Local.groupRingAction
          (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
          (Local.differenceVector η (twistDifference fr.d t₀.2.1 t₁.2.1)
            (twistDifference fr.d t₀.2.2 t₁.2.2) g) g (fr.cornerInterpolant c Z₁ Z₂ h) -
          fr.cornerInterpolant c Z₁ Z₂ (g * h)) = fun e =>
            (sliceB (fr.cornerInterpolant c Z₁ Z₂ g) e + sliceB (Local.groupRingAction
              (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
              (Local.differenceVector η (twistDifference fr.d t₀.2.1 t₁.2.1)
                (twistDifference fr.d t₀.2.2 t₁.2.2) g) g (fr.cornerInterpolant c Z₁ Z₂ h)) e) -
            sliceB (fr.cornerInterpolant c Z₁ Z₂ (g * h)) e from
          funext fun e => sliceB_add_sub _ _ _ e, monomialCoefficient_sub,
        monomialCoefficient_add, residueMap_sub (by omega), residueMap_add (by omega),
        ← hmc _ sliceB, ← hmc _ sliceB, ← hmc _ sliceB] at h0
      have hact : (fun e => residueMap D fr.d.lattice (fr.k + 4) 1 (sliceB (Local.groupRingAction
          (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
          (Local.differenceVector η (twistDifference fr.d t₀.2.1 t₁.2.1)
            (twistDifference fr.d t₀.2.2 t₁.2.2) g) g (fr.cornerInterpolant c Z₁ Z₂ h)) e)) =
          prefixAction D fr.d.lattice η g (Y h) +
            (Z₂ g).2.2 • prefixAction D fr.d.lattice η g (f h) := by
        funext e
        rw [coefficient_sliceB hT (by omega), ite_sub_eq_add, hFr h]
        dsimp only [Local.differenceVector]
        rw [← hZ₂.2.2.1 g]
        rfl
      have hPA : ∀ s : PrefixRing D fr.d.lattice fr.k,
          monomialCoefficient I (prefixAction D fr.d.lattice η g s) =
            residueAction D fr.d.lattice 1 g
              (monomialCoefficient I fun e => s (e + fun i => η i g)) :=
        fun s => monomialCoefficient_map (residueHom hT 1 g) I _
      rw [hact, hadd, monomialCoefficient_smul', hPA, hPA] at h0
      have eY := (sub_eq_zero.mp h0).symm
      have htc := coefficient_target_crossed hT fr.d rfl η f Z₂ g h (hf.2.1 g h) (hZ₂.2.1 g h)
      have eyt : monomialCoefficient I (yt (g * h)) = monomialCoefficient I (yt g) +
          residueAction D fr.d.lattice 1 g
            (monomialCoefficient I fun e => yt h (e + fun i => η i g)) +
            (Z₂ g).2.2 • residueAction D fr.d.lattice 1 g
              (monomialCoefficient I fun e => f h (e + fun i => η i g)) := by
        change monomialCoefficient I ((Z₂ (g * h)).2.1 + (Z₂ (g * h)).2.2 • f (g * h)) = _
        rw [htc, hadd, hadd, monomialCoefficient_smul', hPA, hPA]
      have htr : (monomialCoefficient I fun e => (Y h - yt h) (e + fun i => η i g)) =
          (monomialCoefficient I fun e => Y h (e + fun i => η i g)) -
            monomialCoefficient I fun e => yt h (e + fun i => η i g) :=
        monomialCoefficient_sub I _ _
      rw [hsub, hsub, eY, eyt, htr]
      change _ = _ + residueHom hT 1 g _
      rw [map_sub, residueHom_apply, residueHom_apply]
      abel
    · intro y
      rw [hYcoef, hytcoef, hfcoef]
      rw [coefficientChoice_free (r := 1) (I := Finset.univ) _ _ (by simp)]
      unfold topCoefficient
      rw [ite_eq_left rfl, residueMap_liftResidue (by omega)]
    · rintro y ⟨q, hqS, hqI, hq2, rfl⟩ I hI
      have hτ := (selTau_spec (L := D.L) q hq2).1
      rw [hlow _ I hI]
      by_cases hA : q = t₀.2.2 ∨ q = t₁.2.2
      · have hℓ1 : ℓ.2.2.2.2 ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 1 :=
          mem_powerMultiples_one (by omega) (label_second_column hS hF')
        have hfam : (cornerFamilies fun ε => c ε (selTau D.L q)).2.2.1 =
            fun _ => if q = t₀.2.2 then ℓ.2.2.2.2 else -ℓ.2.2.2.2 := by
          funext δ
          change c (δ, false, false) (selTau D.L q) - c (δ, false, true) (selTau D.L q) = _
          rcases hA with rfl | rfl
          · obtain ⟨h1, h2⟩ := tame_selected hS hsec hadm hc hℓ hqS hqI (δ, false, false)
              (δ, false, true) (.inr true) (hagree δ) rfl
              fun h : t₁.2.2 = t₀.2.2 => hneB h.symm
            rw [h1, h2, sub_zero, ite_eq_left rfl]
            rfl
          · obtain ⟨h1, h2⟩ := tame_selected hS hsec hadm hc hℓ hqS hqI (δ, false, true)
              (δ, false, false) (.inr true) (fun y hy => (hagree δ y hy).symm) rfl
              fun h : t₀.2.2 = t₁.2.2 => hneB h
            rw [h1, h2, zero_sub, ite_eq_right (fun h => hneB h.symm)]
            rfl
        have hfτ : f (selTau D.L q) = 0 := by
          refine hf.2.2.2.2.1 q hqS (fun i => ?_) _ hτ
          rcases hA with rfl | rfl
          · exact ⟨(hP i).1, (hP i).2.1⟩
          · exact ⟨(hP i).2.2.1, (hP i).2.2.2⟩
        have hZτ : Z₂ (selTau D.L q) =
            ((Z₂ (selTau D.L q)).1, Pi.single 0 (fr.halfResidue x), 1) := by
          rcases hA with rfl | rfl
          · rw [← hZ₂.2.2.2.2.2.2.1]
          · rw [← hZ₂.2.2.2.2.2.2.2]
        have hyt : yt (selTau D.L q) = Pi.single 0 (fr.halfResidue x) := by
          change (Z₂ (selTau D.L q)).2.1 + (Z₂ (selTau D.L q)).2.2 • f (selTau D.L q) = _
          rw [hZτ, hfτ]
          change Pi.single 0 (fr.halfResidue x) + (1 : ZMod 2) • (0 : PrefixRing D fr.d.lattice
            fr.k) = _
          rw [prefix_one_smul', add_zero]
        rw [hyt, monomialCoefficient_single, hfam, cornerDifference_const]
        by_cases hI0 : I = ∅
        · subst hI0
          rw [ite_eq_left rfl, ite_eq_left rfl, Finset.card_empty, zero_add]
          by_cases hq : q = t₀.2.2
          · rw [ite_eq_left hq, divide_label hk (label_second_column hS hF'), hx]
          · rw [ite_eq_right hq, divideResidue_neg (by omega) hℓ1,
              divide_label hk (label_second_column hS hF'), hx]
        · rw [ite_eq_right hI0, ite_eq_right hI0, divideResidue_zero (by omega)]
      · have hfam : (cornerFamilies fun ε => c ε (selTau D.L q)).2.2.1 = fun _ => 0 := by
          funext δ
          change c (δ, false, false) (selTau D.L q) - c (δ, false, true) (selTau D.L q) = 0
          rw [tame_eq_of_agree hS hsec hadm hc hℓ hqS hqI (δ, false, false) (δ, false, true)
            (.inr true) (hagree δ) (fun h => hA (Or.inl h.symm)) (fun h => hA (Or.inr h.symm)),
            sub_self]
        have hZτ : Z₂ (selTau D.L q) = 0 := by
          by_cases hPq : ∃ i, q = t₀.1 i ∨ q = t₁.1 i
          · obtain ⟨i, hi⟩ := hPq
            refine hZ₂.2.2.2.2.1 (.inl q) (Or.inr (Or.inr ⟨i, ?_⟩)) _
              (Ideal.inertia_le_stabilizer _ hτ)
            rcases hi with hi | hi
            · exact Or.inl (congrArg Sum.inl hi)
            · exact Or.inr (congrArg Sum.inl hi)
          · exact hZ₂.2.2.2.2.2.1 q hqS hqI (fun i => ⟨fun h => hPq ⟨i, Or.inl h⟩,
              fun h => hPq ⟨i, Or.inr h⟩⟩) (fun h => hA (Or.inl h)) (fun h => hA (Or.inr h)) _ hτ
        rw [hfam, cornerDifference_zero, divideResidue_zero (by omega), hZ0 _ hZτ]
    · intro y hy I hI
      have hcv : ∀ ε, c ε y = ℓ.1 ⟨y, hy⟩ := fun ε => congrFun (congrArg Prod.fst (hℓ ε)) ⟨y, hy⟩
      have hfam : (cornerFamilies fun ε => c ε y).2.2.1 = fun _ => 0 := by
        funext δ
        change c (δ, false, false) y - c (δ, false, true) y = 0
        rw [hcv, hcv, sub_self]
      rw [hlow y I hI, hfam, cornerDifference_zero, divideResidue_zero (by omega),
        hZ0 _ (hZ₂.2.2.2.1 y hy)]
  exact congrFun (congrFun key g) e

end CubeFrame

end B0198.Moment.Cube
