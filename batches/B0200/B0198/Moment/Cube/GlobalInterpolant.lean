module

public import B0198.Moment.Cube.CubeCoefficients

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

def liftResidue (n : ℕ) (x : Residue D T 1) : Residue D T n :=
  toResidue D T n (Classical.choose (QuotientAddGroup.mk_surjective x))

theorem residueMap_liftResidue {n : ℕ} (hn : 1 ≤ n) (x : Residue D T 1) :
    residueMap D T n 1 (liftResidue n x) = x := by
  unfold liftResidue
  rw [residueMap_mk hn]
  exact Classical.choose_spec (QuotientAddGroup.mk_surjective x)

def topCoefficient (N n : ℕ) (b : (Fin k → Bool) → Residue D T N)
    (z : Extension (PrefixRing D T k)) : Finset (Fin k) → Residue D T n :=
  fun I => if I = Finset.univ then liftResidue n (monomialCoefficient Finset.univ z.2.1 +
    z.2.2 • residueMap D T n 1 (coefficientChoice N n 0 b 0 Finset.univ)) else 0

def interpolantOf (N n : ℕ) (c : Local.Corner k → Residue D T N)
    (z₁ z₂ : Extension (PrefixRing D T k)) : Local.GroupRing D T k n :=
  cubeInterpolant N n c (topCoefficient N n (cornerFamilies c).1 z₁)
    (topCoefficient N n (cornerFamilies c).1 z₂) 0

def cornerOf (ε : Fin k ⊕ Bool → Bool) : Local.Corner k :=
  (fun i => ε (.inl i), ε (.inr false), ε (.inr true))

theorem cornerAt_eq {F : Type} [Field F] [NumberField F] (t₀ t₁ : ActiveTuple k F)
    (ε : Fin k ⊕ Bool → Bool) : cornerAt t₀ t₁ ε = cubeCorner t₀ t₁ (cornerOf ε) := rfl

theorem isLocallyConstant_interpolantOf {X : Type} [TopologicalSpace X] (N n : ℕ)
    (c : Local.Corner k → X → Residue D T N) (z₁ z₂ : X → Extension (PrefixRing D T k))
    (hc : ∀ ε, IsLocallyConstant (c ε)) (h₁ : IsLocallyConstant z₁)
    (h₂ : IsLocallyConstant z₂) :
    IsLocallyConstant fun x => interpolantOf (D := D) N n (fun ε => c ε x) (z₁ x) (z₂ x) := by
  have hcs : IsLocallyConstant fun x => fun ε => c ε x := isLocallyConstant_pi _ hc
  have h12 : IsLocallyConstant fun x => (z₁ x, z₂ x) :=
    IsLocallyConstant.comp₂ h₁ h₂ Prod.mk
  exact IsLocallyConstant.comp₂ hcs h12 fun cs zz => interpolantOf N n cs zz.1 zz.2

namespace CubeFrame

variable (fr : CubeFrame D)

theorem corner_divisibility (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (t₀ t₁ : ActiveTuple fr.k D.F) (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε))
    (c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1))
    (hc : ∀ ε, c ε ∈ representatives fr.d (fr.k + 1) (fr.twistAt (cubeCorner t₀ t₁ ε)))
    (ℓ : fr.StrictLabel (fr.k + 1))
    (hℓ : ∀ ε, fr.strictLabel (fr.k + 1) (cubeCorner t₀ t₁ ε) (c ε) = ℓ)
    (hcol : ∀ ε g, residueMap D fr.d.lattice (fr.k + 1) 1 (c ε g) = fr.d.column g)
    (g : Gal(D.L/D.F)) : CornerDivisibility fun ε => c ε g := by
  have h8 := fr.mixedDifference_mem_powerMultiples hS hsec hsep (by omega : 1 ≤ fr.k + 1) t₀ t₁
    (fun ε => hadm (cornerOf ε)) (fun ε => c (cornerOf ε)) (fun ε => hc (cornerOf ε)) ℓ
    (fun ε => hℓ (cornerOf ε)) (fun ε => hcol (cornerOf ε))
  exact cornerDivisibility_of _ fun L hL ε => h8 L hL ε g

end CubeFrame

theorem specialization_interpolantOf {N n : ℕ} (hN : N ≤ n) (c : Local.Corner k → Residue D T N)
    (z₁ z₂ : Extension (PrefixRing D T k)) (hc : CornerDivisibility c) (ε : Local.Corner k) :
    residueMap D T n N (Local.specialization ε (interpolantOf N n c z₁ z₂)) = c ε :=
  specialization_cubeInterpolant hN c _ _ _ hc ε

theorem slices_interpolantOf (N n : ℕ) (c : Local.Corner k → Residue D T N)
    (z₁ z₂ : Extension (PrefixRing D T k)) :
    sliceSum (interpolantOf N n c z₁ z₂) = prefixInterpolant N n 0 (cornerFamilies c).1 0 ∧
    sliceA (interpolantOf N n c z₁ z₂) =
      prefixInterpolant N n 1 (cornerFamilies c).2.1 (topCoefficient N n (cornerFamilies c).1 z₁) ∧
    sliceB (interpolantOf N n c z₁ z₂) =
      prefixInterpolant N n 1 (cornerFamilies c).2.2.1
        (topCoefficient N n (cornerFamilies c).1 z₂) :=
  ⟨(slices_assemble _ _ _ _).1, (slices_assemble _ _ _ _).2.1, (slices_assemble _ _ _ _).2.2.1⟩

theorem fourier_coefficient {N n : ℕ} (hN : N ≤ n) (hk : k < N) (c : Local.Corner k → Residue D T N)
    (z₁ z₂ : Extension (PrefixRing D T k)) (hc : CornerDivisibility c) (e : Fin k → ZMod 2) :
    residueMap D T n 1 (sliceSum (interpolantOf N n c z₁ z₂) e) =
      divideResidue k N (fourierSum (fun δ => c (δ, false, false)) e) := by
  rw [(slices_interpolantOf N n c z₁ z₂).1]
  set F := prefixInterpolant N n 0 (cornerFamilies c).1 0
  have hspec : ∀ δ, residueMapHom (T := T) hN (evaluationAtSigns δ F) = c (δ, false, false) := by
    intro δ
    have h := prefixInterpolant_spec hN (cornerFamilies c).1 0 hc.1 δ
    rw [pow_zero, one_smul] at h
    exact h
  have hsum : residueMapHom (T := T) hN (((2 : ℤ) ^ k) • F e) =
      fourierSum (fun δ => c (δ, false, false)) e := by
    rw [← sum_characterSign_evaluation, map_sum]
    unfold fourierSum
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [map_zsmul, hspec]
  have hpow : ((2 : ℤ) ^ k) • residueMap D T n N (F e) = 2 ^ k • residueMap D T n N (F e) := by
    rw [← natCast_zsmul]
    push_cast
    rfl
  rw [← hsum, map_zsmul]
  change _ = divideResidue k N (((2 : ℤ) ^ k) • residueMap D T n N (F e))
  rw [hpow, divideResidue_pow_smul hk]
  exact (residueMap_comp hN (by omega) (F e)).symm

namespace CubeFrame

variable {fr : CubeFrame D}

theorem prefix_coefficient (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 1 ≤ fr.k) (t₀ t₁ : ActiveTuple fr.k D.F)
    (hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε)) (hne : ∀ i, t₀.1 i ≠ t₁.1 i)
    (c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1))
    (hc : ∀ ε, c ε ∈ representatives fr.d (fr.k + 1) (fr.twistAt (cubeCorner t₀ t₁ ε)))
    (ℓ : fr.StrictLabel (fr.k + 1))
    (hℓ : ∀ ε, fr.strictLabel (fr.k + 1) (cubeCorner t₀ t₁ ε) (c ε) = ℓ)
    (hcol : ∀ ε g, residueMap D fr.d.lattice (fr.k + 1) 1 (c ε g) = fr.d.column g)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k))
    (g : Gal(D.L/D.F)) (e : Fin fr.k → ZMod 2) :
    residueMap D fr.d.lattice (fr.k + 4) 1
      (sliceSum (interpolantOf (fr.k + 1) (fr.k + 4) (fun ε => c ε g) (Z₁ g) (Z₂ g)) e) =
        f g e := by
  have hdiv := fr.corner_divisibility hS hsec hsep t₀ t₁ hadm c hc ℓ hℓ hcol g
  rw [fourier_coefficient (N := fr.k + 1) (n := fr.k + 4) (by omega) (by omega) _ _ _ hdiv e]
  have hsol := CubeFrame.prefix_solution (fr := fr) (t₀ := t₀.1) (t₁ := t₁.1) (A := t₀.2.1)
    (B := t₀.2.2)
    (c := fun δ => c (δ, false, false)) (ℓ := ℓ) hS hsec hsep hk
    (fun δ => hadm (δ, false, false)) hne (fun δ => hc (δ, false, false))
    (fun δ => hℓ (δ, false, false)) (fun δ => hcol (δ, false, false)) hlab
  have := prefix_cocycle_uniqueness D fr.d _ _ hsep _ _ f _ hf hsol
  rw [this]

end CubeFrame

end B0198.Moment.Cube
