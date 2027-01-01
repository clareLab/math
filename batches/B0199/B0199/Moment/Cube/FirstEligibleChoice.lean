module

public import B0199.Moment.Cube.ResidueFormFacts
public import B0199.Moment.Cube.SpecifiedFacts

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem Shape.eq_of_tuple (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {fr fr' : Shape D d m}
    {x : ActiveTuple m D.F} (hH : fr.H = fr'.H) (hR : fr.R = fr'.R) (hadm : fr.IsAdmissible x)
    (hadm' : fr'.IsAdmissible x) (htw : fr.twistAt x = fr'.twistAt x) : fr = fr' := by
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  have hrec : ∀ s, fr.record s = fr'.record s := by
    intro s
    have c1 := (hadm.1 s).2.2.2.1
    have c1' := (hadm'.1 s).2.2.2.1
    have b1 := (hadm.1 s).2.2.2.2
    have b1' := (hadm'.1 s).2.2.2.2
    have g1 := fr.twistAt_selTau hsec hT hS hadm s
    have g1' := fr'.twistAt_selTau hsec hT hS hadm' s
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← c1, ← c1', hH]
    · funext i
      exact Bool.eq_iff_iff.mpr ⟨fun h => (b1' i).mp ((b1 i).mpr h),
        fun h => (b1 i).mp ((b1' i).mpr h)⟩
    · change fr.γ s = fr'.γ s
      rw [← g1, ← g1', htw]
  have hin : fr.inactive = fr'.inactive := by
    ext q
    have h1 := fr.supportSet_twistAt hsec hT hS hadm
    have h2 := fr'.supportSet_twistAt hsec hT hS hadm'
    rw [htw, h2] at h1
    constructor
    · intro hq
      have hq1 : q ∈ (↑fr'.inactive ∪ Set.range x : Set (PrimeIdeal D.F)) := by
        rw [h1]
        exact Or.inl hq
      rcases hq1 with hq1 | ⟨s, rfl⟩
      · exact hq1
      · exact absurd hq (fr.ne_inactive hadm s)
    · intro hq
      have hq1 : q ∈ (↑fr.inactive ∪ Set.range x : Set (PrimeIdeal D.F)) := by
        rw [← h1]
        exact Or.inl hq
      rcases hq1 with hq1 | ⟨s, rfl⟩
      · exact hq1
      · exact absurd hq (fr'.ne_inactive hadm' s)
  have hbase : fr.base = fr'.base := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    have e := fr.twistAt_spec x hsec hx g
    have e' := fr'.twistAt_spec x hsec hx g
    have hγ : ∀ s, fr.γ s = fr'.γ s := fun s => congrArg (fun e => e.2.2) (hrec s)
    rw [htw] at e
    simp only [hγ] at e
    exact add_right_cancel (e.symm.trans e')
  have e1 : fr.prefixRecords = fr'.prefixRecords := funext fun i => hrec (.inl i)
  have e2 : fr.recordA = fr'.recordA := hrec (posA m)
  have e3 : fr.recordB = fr'.recordB := hrec (posB m)
  cases fr
  cases fr'
  simp only [Shape.mk.injEq]
  exact ⟨hH, hR, e1, e2, e3, hin, hbase⟩

theorem firstEligibleChoice_of (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hF : Main.FormScaleSpec) (hL : Main.LowLatticesSpec) (hinj : StrictLabelInjective) :
    FirstEligibleChoice := by
  intro D d m R H hm χ hχ τ hτ hτr hfull
  have hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d) := (hsecs D d).2.2.2.2.1
  obtain ⟨fr, x, hH, hR, hadm, htw, hx⟩ := exists_shape hT hsecs hS hζ hcf hm R H hχ hτ hτr hfull
    (exists_residueForm_ne_zero hF hL d)
  have hτ' : τ ∈ representatives D d.lattice 2 (fr.twistAt x) := by rw [htw]; exact hτ
  have hlab : fr.labelledRep x 2 (fr.strictLabel 2 x τ) = τ := by
    obtain ⟨hmem, hℓ⟩ := fr.labelledRep_spec x 2 (fr.strictLabel 2 x τ) ⟨τ, hτ', rfl⟩
    exact hinj D d m fr x 2 (by norm_num) hadm _ hmem τ hτ' hℓ
  have hfe : fr.IsFirstEligible (fr.strictLabel 2 x τ) :=
    fr.isFirstEligible_of hS hT hζ hcf hsec hadm τ (by rw [hH, htw]; exact hx)
  refine ⟨⟨fr, fr.table x, fr.strictLabel 2 x τ, x⟩, ⟨hH, hR, hadm, rfl, rfl, hfe, htw, hlab⟩, ?_⟩
  rintro ⟨fr', t', ℓ', x'⟩ ⟨hH', hR', hadm', ht', hℓ', hfe', htw', -⟩
  simp only at hH' hR' hadm' ht' hℓ' hfe' htw'
  subst ht' hℓ'
  have hx' : IsFirstEligibleAt d m H χ τ x' := by
    have := fr'.isFirstEligibleAt_of hS hT hζ hcf hsec hadm' τ hfe'
    rwa [hH', htw'] at this
  have hxx : x' = x := eq_of_isFirstEligibleAt hχ.2.1 hx' hx
  subst hxx
  have hfr : fr' = fr := Shape.eq_of_tuple hS hT hsec (hH'.trans hH.symm) (hR'.trans hR.symm)
    hadm' hadm (htw'.trans htw.symm)
  subst hfr
  rfl

end B0199.Moment.Cube
