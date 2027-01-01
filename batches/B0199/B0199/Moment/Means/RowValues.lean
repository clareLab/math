module

public import B0199.Moment.Means.ResidualKernel
public import B0199.Moment.Means.RowSubgroups
public import B0199.Moment.Means.Conditions
public import B0198.Moment.Means.PrimeChoices

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

variable {D : Datum}

theorem row_values (hgen : Local.TameGeneratorP)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hbig : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec) (hlat : Main.LowLatticesSpec)
    (hcol : Main.LowColumnsSpec) (d : LowDatum D) (qi qj : PrimeIdeal D.F)
    (li lj : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
    (mi mj : Residue D d.lattice 1 × ZMod D.p) (γi γj : ZMod D.p)
    (hqi : qi ∉ enlargedSet D ∧ Ideal.absNorm qi.asIdeal ≡ 1 [MOD D.p])
    (hqj : qj ∉ enlargedSet D ∧ Ideal.absNorm qj.asIdeal ≡ 1 [MOD D.p])
    (hli : extendedDualAction d (selPhi D qi) li = li)
    (hlj : extendedDualAction d (selPhi D qj) lj = lj)
    (hmi : extendedAction d (selPhi D qi) mi = mi) (hmj : extendedAction d (selPhi D qj) mj = mj) :
    let H := Subgroup.closure (insert (selPhi D qj)
      ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)))
    let ψ : Gal(D.L/D.F) → ZMod D.p := fun h =>
      γi * lj (sectionExtended d qi mi h) + γj * sectionExtendedDual d qi li h mj
    IsLocallyConstant ψ ∧ (∀ g ∈ H, ∀ h ∈ H, ψ (g * h) = ψ g + ψ h) ∧
    (∀ k, ψ (k * selTau D qi * k⁻¹) =
      γi * lj (extendedAction d k mi) + γj * (cyclotomicModP D k * li (extendedAction d k⁻¹ mj))) ∧
    ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ≠ qi → ∀ P : Ideal (𝓞 D.L), P.IsPrime →
      P.LiesOver r.asIdeal → ∀ g ∈ P.inertia Gal(D.L/D.F), ψ g = 0 := by
  intro H ψ
  have hS := hbig D
  have hpr : ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → (D.p : 𝓞 D.F) ∉ r.asIdeal :=
    fun r hr h => hr (hS.2.1 r h)
  have hSr : ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ∉ D.S := fun r hr h => hr (hS.1 h)
  have hact := extendedAction_distrib d
  have hκ := cyclotomicModP_character D
  have sM : IsSectionFamilyP d (extendedAction d) (sectionExtended d) := (hsec D d).2.2.1
  have sD : IsSectionFamilyP d (extendedDualAction d) (sectionExtendedDual d) :=
    (hsec D d).2.2.2.1
  obtain ⟨uL, uC, uT, uV, -⟩ := sM qi hqi.1 hqi.2 mi hmi
  obtain ⟨wL, wC, wT, wV, -⟩ := sD qi hqi.1 hqi.2 li hli
  have hwD := isDualCocycle_of_extendedDualAction d _ wC
  have hψ : ψ = rowValue (sectionExtended d qi mi) (sectionExtendedDual d qi li) γi γj lj mj :=
    rfl
  have hinert : ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D →
      ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F),
        (∀ x, extendedAction d g x = x) ∧ cyclotomicModP D g = 1 := by
    intro r hr g hg
    obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) r
    exact ⟨extendedAction_inertia hζ hcol d r (hSr r hr) (hpr r hr) _ hP hl g hg,
      cyclotomicModP_inertia D (hζ D) r (hpr r hr) _ g hg⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hψ]
    exact isLocallyConstant_rowValue uL wL γi γj lj mj
  · intro g hg h _
    rw [hψ]
    refine row_additive_closure hκ hact uC hwD _ γi γj lj mj ?_ hg h
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · refine ⟨cyclotomicModP_selPhi hζ hgen qj (hpr qj hqj.1) hqj.2, hmj, fun z => ?_⟩
      rw [← extendedDualAction_apply, hlj]
    · have hx' : x⁻¹ ∈ (residualField D d.lattice).fixingSubgroup := inv_mem hx
      refine ⟨cyclotomicModP_residual D (hζ D) d.lattice x hx,
        extendedAction_of_mem_fixing hlat hcol d x hx mj, fun z => ?_⟩
      rw [extendedAction_of_mem_fixing hlat hcol d _ hx' z,
        cyclotomicModP_residual D (hζ D) d.lattice x hx, one_mul]
  · intro k
    rw [hψ]
    have hτ := hinert qi hqi.1 (selTau D qi) (hgen D qi (hpr qi hqi.1)).1.1
    rw [row_conj hκ hact uC hwD hτ.1 hτ.2 γi γj lj mj k, uT, wT]
  · intro r hr hrq P hP hl g hg
    obtain ⟨k, g', hg', rfl⟩ := B0198.Moment.Means.inertia_conj_primeAbove r P hP hl g hg
    rw [hψ]
    exact row_conj_zero hκ hact uC hwD (hinert r hr g' hg').1 (hinert r hr g' hg').2
      (uV r hr hrq g' hg') (wV r hr hrq g' hg') γi γj lj mj k

end B0199.Moment.Means
