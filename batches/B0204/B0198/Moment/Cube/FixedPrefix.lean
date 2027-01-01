module

public import B0198.Moment.Cube.FixedCornerClosure
public import B0198.Moment.Cube.PrefixExistence

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem character_eq_zero_on_decomposition {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (q : PrimeIdeal F) (hq : (2 : 𝓞 F) ∉ q.asIdeal)
    (χ : Gal(L/F) → ZMod 2) (hlc : IsLocallyConstant χ)
    (hmul : ∀ g h, χ (g * h) = χ g + χ h) (hτ : χ (selTau L q) = 0)
    (hφ : χ (selPhi L q) = 0) (g : decomposition L (.inl q)) : χ g.1 = 0 := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨hτi, hτm⟩ := selTau_spec (L := L) q hq
  obtain ⟨hφF, hφd⟩ := selPhi_spec (L := L) q
  have hτd : selTau L q ∈ decomposition L (.inl q) := Ideal.inertia_le_stabilizer _ hτi
  have h1 : χ 1 = 0 := by
    have e := hmul 1 1
    rw [one_mul] at e
    simpa using e
  let ψ : decomposition L (.inl q) →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (χ x.1)
      map_one' := by
        show Multiplicative.ofAdd (χ 1) = 1
        rw [h1]
        rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (χ (x.1 * y.1)) = _
        rw [hmul]
        rfl }
  have hψlc : IsLocallyConstant ψ :=
    (hlc.comp_continuous continuous_subtype_val).comp Multiplicative.ofAdd
  have h2 : ∀ z : Multiplicative (ZMod 2), z ^ (2 ^ 1 : ℕ) = 1 := by decide
  obtain ⟨i, j, hij⟩ := (B0198.RamifiedCharacters.decomposition_image F L q (primeAbove L q)
    hq hP hl ⟨_, hτd⟩ ⟨_, hφd⟩ hτi hτm hφF 1 h2 ψ hψlc).2 g
  have hone : ψ g = 1 := by
    refine hij.trans ?_
    show Multiplicative.ofAdd (χ (selTau L q)) ^ i * Multiplicative.ofAdd (χ (selPhi L q)) ^ j = 1
    rw [hτ, hφ, ofAdd_zero, one_pow, one_pow, mul_one]
  exact Multiplicative.ofAdd.injective (hone.trans ofAdd_zero.symm)

variable {D : Datum}

namespace CubeFrame

variable {fr : CubeFrame D}

theorem exists_lift_representative_fixed {spec : Specification fr} {t : ActiveTuple fr.k D.F}
    (h : fr.SatisfiesFixed spec t) (hk : 2 ≤ fr.k) {ℓ : fr.StrictLabel (fr.k + 1)}
    (hℓ : ℓ ∈ spec.lifts) :
    ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt t), fr.strictLabel (fr.k + 1) t c = ℓ ∧
      (∀ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c g) = fr.d.column g) ∧
      ∀ i, residueMap D fr.d.lattice (fr.k + 1) 2 (c (selTau D.L (t.1 i))) =
        spec.column.2.2.1 i := by
  obtain ⟨-, -, c₂, -, hl₂, hcol, -, c₃, -, -, h32, hlift⟩ := h
  obtain ⟨c, hc, hl, h3⟩ := hlift ℓ hℓ
  have e2 : ∀ g, residueMap D fr.d.lattice (fr.k + 1) 2 (c g) = c₂ g := by
    intro g
    rw [← residueMap_comp (j := fr.k + 1) (l := 3) (m := 2) (by omega) (by norm_num), h3, h32]
  refine ⟨c, hc, hl, fun g => ?_, fun i => ?_⟩
  · rw [← residueMap_comp (j := fr.k + 1) (l := 2) (m := 1) (by omega) (by norm_num), e2,
      hcol]
  · rw [e2, ← hl₂]
    rfl

end CubeFrame

theorem prefixCocycleOfLiftsFixed_of (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    PrefixCocycleOfLiftsFixed := by
  intro D fr spec t₀ t₁ A B hk hfirst hlifts hne hsat
  have hS := hbig D
  have hsd := hsec D fr.d
  have hsep := isSeparating_separatingSet hTame hS fr.d fr.inactive
  have hT := lowLattice_stable fr.d
  have hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ) := fun δ => (hsat δ).1
  obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hlifts
  choose c hc hℓ hcol hlab2 using fun δ =>
    CubeFrame.exists_lift_representative_fixed (hsat δ) (by omega) hmem
  have hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2 := by
    intro i
    apply mem_powerMultiples_of_residueMap (by omega)
    have h1 : residueMap D fr.d.lattice (fr.k + 1) 2 (c (fun _ => false) (selTau D.L (t₀ i))) =
        spec.column.2.2.1 i := hlab2 _ i
    have h2 : c (fun _ => false) (selTau D.L (t₀ i)) = ℓ.2.2.1 i :=
      congrFun (congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.2.1) (hℓ fun _ => false)) i
    rw [← h2, h1]
    exact (hfirst.1 i).1.2.1
  have hsol := CubeFrame.prefix_solution hS hsd hsep (by omega) hadm hne hc hℓ hcol hlab
  have huniq : ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀ i, t₁ i)) (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f →
      f = fun g e => divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e) :=
    fun f hf => prefix_cocycle_uniqueness D fr.d _ _ hsep _ _ f _ hf hsol
  refine ⟨⟨_, hsol, huniq⟩, fun f hf => ?_⟩
  rw [huniq f hf]
  have split : ∀ b : Bool, IsSplitIn (prefixField fr.d
      (fun i => twistDifference fr.d (t₀ i) (t₁ i))
      fun g e => divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e))
      (if b then B else A) := by
    intro b g hg
    have hlev : IsSplitIn (levelField fr.d (fr.k + 1)) (if b then B else A) := by
      have hP : fr.PositionLargeSplit (.inr (.inr b)) := by
        cases b
        · exact hfirst.2.1.1
        · exact hfirst.2.1.2.1
      have h := ((fr.positionLargeSplit_iff (hadm fun _ => false) (.inr (.inr b))).mp hP).2
      cases b <;> exact h
    have hK : g ∈ levelKernel hT (fr.k + 1 + 5) := by
      refine fixingSubgroup_fixedField_le (isClosed_levelKernel (lowLattice_isStable fr.d) _) ?_
        (hlev g hg)
      intro g' hg'
      exact hg'.2.1
    have hq : (if b then B else A) ∉ enlargedSet D := by
      cases b
      · exact (hadm fun _ => false).2.1.1
      · exact (hadm fun _ => false).2.2.1.1
    have hη : ∀ i, twistDifference fr.d (t₀ i) (t₁ i) g = 0 := by
      intro i
      have hsc : sectionScalar fr.d (t₀ i) 1 (selPhi D.L (if b then B else A)) =
            sectionScalar fr.d (t₁ i) 1 (selPhi D.L (if b then B else A)) ∧
          sectionScalar fr.d (t₀ i) 1 (selTau D.L (if b then B else A)) =
            sectionScalar fr.d (t₁ i) 1 (selTau D.L (if b then B else A)) := by
        have h := ((hsat fun _ => false).2.1 (.inr (.inl i)) (.inr (.inr b))).trans
          ((hsat fun j => decide (j = i)).2.1 (.inr (.inl i)) (.inr (.inr b))).symm
        have h' := congrArg TableEntry.scalar h
        cases b <;>
          simpa [CubeFrame.fixedPlaceTable, CubeFrame.primeAt, CubeFrame.prefixCorner] using h'
      have h0 := sectionScalar_spec fr.d hsd (t₀ i)
        (odd_of_not_mem_enlargedSet hS ((hadm fun _ => false).1 i).1) ((hadm fun _ => false).1 i).1
      have h1 := sectionScalar_spec fr.d hsd (t₁ i)
        (odd_of_not_mem_enlargedSet hS ((hadm fun _ => true).1 i).1) ((hadm fun _ => true).1 i).1
      refine character_eq_zero_on_decomposition _ (odd_of_not_mem_enlargedSet hS hq)
        (twistDifference fr.d (t₀ i) (t₁ i)) (h1.1.sub h0.1) (fun g h => ?_) ?_ ?_ ⟨g, hg⟩
      · simp only [twistDifference, h0.2.1, h1.2.1]
        abel
      · simp only [twistDifference, hsc.2, sub_self]
      · simp only [twistDifference, hsc.1, sub_self]
    have hgk : ∀ y ∈ Lat D fr.d.lattice, D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 1) :=
      fun y hy => scaled_antitone (by omega) (hK y hy)
    refine mem_fixingSubgroup_fixedField_closure ?_
    refine ⟨?_, hη, CubeFrame.prefix_solution_endpoint hS hsd hadm hc hℓ hcol b rfl hg hgk hη⟩
    rw [fixingSubgroup_residualField (lowLattice_isStable fr.d)]
    exact fun y hy => scaled_antitone (by omega) (hK y hy)
  exact ⟨split false, split true⟩

end B0198.Moment.Cube
