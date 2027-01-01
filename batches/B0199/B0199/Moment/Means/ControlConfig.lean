module

public import B0199.Moment.Means.ControlFacts

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem scalarSection_family
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hn : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) :
    IsLocallyConstant (sectionScalar d q 1) ∧
      (∀ g h, sectionScalar d q 1 (g * h) = sectionScalar d q 1 g + sectionScalar d q 1 h) ∧
      sectionScalar d q 1 (selTau D q) = 1 ∧
      ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ≠ q →
        ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F), sectionScalar d q 1 g = 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (hsec D d).2.2.2.2.1 q hq hn 1 rfl
  exact ⟨h1, h2, h3, h4⟩

variable {fr : Shape D d m} {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}

theorem prefixDifference_additive
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hP : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D ∧
      Ideal.absNorm (P₀ i).asIdeal ≡ 1 [MOD D.p] ∧ Ideal.absNorm (P₁ i).asIdeal ≡ 1 [MOD D.p])
    (i : Fin (m - 2)) (g h : Gal(D.L/D.F)) :
    fr.prefixDifference P₀ P₁ i (g * h) =
      fr.prefixDifference P₀ P₁ i g + fr.prefixDifference P₀ P₁ i h := by
  unfold Shape.prefixDifference
  rw [(scalarSection_family hsec (hP i).2.1 (hP i).2.2.2).2.1,
    (scalarSection_family hsec (hP i).1 (hP i).2.2.1).2.1]
  ring

theorem prefixDifference_isLocallyConstant
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hP : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D ∧
      Ideal.absNorm (P₀ i).asIdeal ≡ 1 [MOD D.p] ∧ Ideal.absNorm (P₁ i).asIdeal ≡ 1 [MOD D.p])
    (i : Fin (m - 2)) : IsLocallyConstant (fr.prefixDifference P₀ P₁ i) := by
  unfold Shape.prefixDifference
  have h1 := (scalarSection_family (d := d) hsec (hP i).2.1 (hP i).2.2.2).1
  have h0 := (scalarSection_family (d := d) hsec (hP i).1 (hP i).2.2.1).1
  exact (IsLocallyConstant.const _).mul (h1.sub h0)

theorem prefixDifference_unramified
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hP : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D ∧
      Ideal.absNorm (P₀ i).asIdeal ≡ 1 [MOD D.p] ∧ Ideal.absNorm (P₁ i).asIdeal ≡ 1 [MOD D.p])
    (i : Fin (m - 2)) (q : PrimeIdeal D.F) (hq : q ∉ enlargedSet D) (hqi : q ≠ P₀ i)
    (hqi' : q ≠ P₁ i) (g : Gal(D.L/D.F)) (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    fr.prefixDifference P₀ P₁ i g = 0 := by
  unfold Shape.prefixDifference
  rw [(scalarSection_family hsec (hP i).2.1 (hP i).2.2.2).2.2.2 q hq hqi' g hg,
    (scalarSection_family hsec (hP i).1 (hP i).2.2.1).2.2.2 q hq hqi g hg, sub_zero, mul_zero]

theorem zeta_pow_eq_one (hζ : Main.ZetaSpec) : (zetaL D : D.L) ^ D.p = 1 := by
  rw [← Units.val_pow_eq_pow_val, (hζ D).pow_eq_one, Units.val_one]

theorem isControlConfiguration_of
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hbd : Arith.PrefixFieldBoundsP) (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hfs : Main.FormScaleSpec) (hls : Main.LevelSignSpec) (hm : 2 ≤ m)
    (hsign : (-1 : ℤˣ) ^ m = levelSign D d.lattice)
    (hP : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D ∧
      Ideal.absNorm (P₀ i).asIdeal ≡ 1 [MOD D.p] ∧ Ideal.absNorm (P₁ i).asIdeal ≡ 1 [MOD D.p])
    (hsol : ∃ f, IsPrefixSolution fr P₀ P₁ f) : IsControlConfiguration fr P₀ P₁ := by
  have hs : IsPrefixSolution fr P₀ P₁ (prefixSolution fr P₀ P₁) := Classical.epsilon_spec hsol
  have hη := prefixDifference_additive (fr := fr) hsec hP
  have hηc := prefixDifference_isLocallyConstant (fr := fr) hsec hP
  have hf := hs.2.1
  have hfc := hs.1
  obtain ⟨J, C, hK, -⟩ := hbd D d (m - 2)
  obtain ⟨hfin, hgal, hK₀, -, hunr⟩ := hK (↑fr.separators) (prefixPairs P₀ P₁)
    (fr.prefixDifference P₀ P₁) (prefixSolution fr P₀ P₁)
    ⟨fun i => ⟨(hP i).1, (hP i).2.1⟩, fun i => ⟨hηc i, hη i⟩,
      fun i q hq hqP g hg => prefixDifference_unramified hsec hP i q hq (hqP i).1 (hqP i).2 g hg,
      hs⟩
  exact
    { solution := hs
      finiteDimensional := hfin
      isGalois := hgal
      finite := prefixField_quotient_finite hlat hζ hη hf hηc hfc
      isOpen := prefixField_fixingSubgroup_isOpen hlat hζ hη hf hηc hfc
      roots := hK₀ (roots_mem_residualField hζ d.lattice (zeta_pow_eq_one hζ))
      trivial := fun h hh X => xiAct_prefixField_trivial hfs hlat hls hζ hη hf hηc hfc hh X
      distrib := xiAct_distrib hfs hlat hls d.1.1.2 hη hf
        (prefixForm_comm hfs hlat hls d.1.1.2 hm hsign)
      additive := hη
      locallyConstant := hηc
      unramified := fun q hq hqP => hunr q hq fun i => hqP i
      outside := fun i => ⟨(hP i).1, (hP i).2.1⟩
      primitive := (IsPrimitiveRoot.coe_units_iff).mpr (hζ D)
      etaUnramified := fun i q hq hqP g hg =>
        prefixDifference_unramified hsec hP i q hq (hqP i).1 (hqP i).2 g hg }

end B0199.Moment.Means
