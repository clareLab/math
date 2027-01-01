module

public import B0199.Statements.Main
public import B0199.Theorems.Stability
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] in
theorem le_of_image_subset {G : Type} [Group G] {O H H' : Subgroup G} (hH' : O ≤ H')
    (h : ((QuotientGroup.mk : G → G ⧸ O) '' (H : Set G)) ⊆ QuotientGroup.mk '' (H' : Set G)) :
    H ≤ H' := by
  intro g hg
  obtain ⟨g', hg', hgg⟩ := h ⟨g, hg, rfl⟩
  have hO : g'⁻¹ * g ∈ O := QuotientGroup.eq.mp hgg
  simpa using H'.mul_mem hg' (hH' hO)

omit [Fact p.Prime] in
theorem finite_subgroups_ge (O : Subgroup Gal(L/F)) (hO : IsOpen (O : Set Gal(L/F))) :
    {H : Subgroup Gal(L/F) | O ≤ H}.Finite := by
  have := Subgroup.quotient_finite_of_isOpen O hO
  refine Set.Finite.of_finite_image (f := fun H : Subgroup Gal(L/F) =>
    ((QuotientGroup.mk : Gal(L/F) → Gal(L/F) ⧸ O) '' (H : Set Gal(L/F)))) (Set.toFinite _) ?_
  intro H hH H' hH' he
  exact le_antisymm (le_of_image_subset hH' he.le) (le_of_image_subset hH he.ge)

theorem eq_fixedField_of_fixingSubgroup_le {H : Subgroup Gal(L/F)}
    (hopen : IsOpen (H : Set Gal(L/F))) (hH : H ≠ ⊤) {B : IntermediateField F L}
    [FiniteDimensional F B] (hB : Module.finrank F B = p) (hle : B.fixingSubgroup ≤ H) :
    B = IntermediateField.fixedField H := by
  let H' : ClosedSubgroup Gal(L/F) := ⟨H, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H'.1).fixingSubgroup = H'.1 :=
    InfiniteGalois.fixingSubgroup_fixedField H'
  have hle' : IntermediateField.fixedField H'.1 ≤ B := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B,
      IntermediateField.le_fixedField_iff_le_fixingSubgroup, hfix]
    exact hle
  have hne : IntermediateField.fixedField H'.1 ≠ ⊥ := by
    intro h
    apply hH
    change H'.1 = ⊤
    rw [← hfix, h, IntermediateField.fixingSubgroup_bot]
  have hdvd := IntermediateField.finrank_dvd_of_le_right hle'
  rw [hB] at hdvd
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h1 | h1
  · exact absurd (IntermediateField.finrank_eq_one_iff.mp h1) hne
  · exact (IntermediateField.eq_of_le_of_finrank_le hle' (by rw [h1, hB])).symm

variable (X : CurveRealization p F L)

omit [IsAlgClosure F L] in
theorem smul_vsub_of_abelJacobi (hAJ : AbelJacobiP X) (g : Gal(L/F)) (y z : X.Pic₁) :
    g • (y -ᵥ z) = g • y -ᵥ g • z := by
  have h := hAJ.2.2.1 g (y -ᵥ z) z
  rw [vsub_vadd] at h
  rw [h, vadd_vsub]

theorem vsub_mem_of_cyclicField (hAJ : AbelJacobiP X) {Y : ℝ} {B : IntermediateField F L}
    (hB : B ∈ cyclicFields p F L Y)
    (hJ : X.jacobian.pointsOver B = X.jacobian.pointsOver ⊥) (y : X.Pic₁)
    (hy : ∀ g ∈ B.fixingSubgroup, g • y = y) (g : Gal(L/F)) :
    g • y -ᵥ y ∈ X.jacobian.pointsOver ⊥ ∧ p • (g • y -ᵥ y) = 0 := by
  obtain ⟨-, hχB⟩ := fieldCharacter_spec hB
  have hfix : B.fixingSubgroup = (fieldCharacter p L B).1.ker := by
    have := fixingSubgroup_fieldOf (fieldCharacter p L B)
    rwa [hχB] at this
  have hnormal : B.fixingSubgroup.Normal := by
    rw [hfix]
    exact MonoidHom.normal_ker _
  have hmem : ∀ h : Gal(L/F), h • y -ᵥ y ∈ X.jacobian.pointsOver ⊥ := by
    intro h
    rw [← hJ]
    intro k hk
    rw [smul_vsub_of_abelJacobi X hAJ, hy k hk]
    have hc : h⁻¹ * k * h ∈ B.fixingSubgroup := by
      have := hnormal.conj_mem k hk h⁻¹
      rwa [inv_inv] at this
    have := hy _ hc
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    rw [this]
  have hadd : ∀ h h' : Gal(L/F), (h * h') • y -ᵥ y = (h' • y -ᵥ y) + (h • y -ᵥ y) := by
    intro h h'
    rw [← vsub_add_vsub_cancel ((h * h') • y) (h • y) y, mul_smul,
      ← smul_vsub_of_abelJacobi X hAJ h (h' • y) y,
      (mem_pointsOver_bot X.jacobian _).mp (hmem h') h]
  have hpow : ∀ n : ℕ, (g ^ n) • y -ᵥ y = n • (g • y -ᵥ y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hadd, ih, succ_nsmul, add_comm]
  have hfin : Finite (Multiplicative (ZMod p)) := Nat.finite_of_card_ne_zero (by
    rw [card_multiplicative_zmod]
    exact (Fact.out : p.Prime).ne_zero)
  have hgp : g ^ p ∈ B.fixingSubgroup := by
    rw [hfix, MonoidHom.mem_ker, map_pow]
    have h1 := pow_card_eq_one' (G := Multiplicative (ZMod p)) (x := (fieldCharacter p L B).1 g)
    rwa [card_multiplicative_zmod] at h1
  refine ⟨hmem g, ?_⟩
  rw [← hpow, hy _ hgp, vsub_self]

omit [IsAlgClosure F L] in
theorem nsmul_vsub_mem_bot (hAJ : AbelJacobiP X) {y y₀ : X.Pic₁}
    (hy : ∀ g : Gal(L/F), g • y -ᵥ y ∈ X.jacobian.pointsOver ⊥ ∧ p • (g • y -ᵥ y) = 0)
    (hy₀ : ∀ g : Gal(L/F), g • y₀ -ᵥ y₀ ∈ X.jacobian.pointsOver ⊥ ∧
      p • (g • y₀ -ᵥ y₀) = 0) :
    p • (y -ᵥ y₀) ∈ X.jacobian.pointsOver ⊥ := by
  rw [mem_pointsOver_bot]
  intro g
  have e1 : g • (y -ᵥ y₀) = (g • y -ᵥ y) - (g • y₀ -ᵥ y₀) + (y -ᵥ y₀) := by
    rw [smul_vsub_of_abelJacobi X hAJ, ← vadd_vsub_vadd_comm, vsub_vadd, vsub_vadd]
  rw [smul_comm g p (y -ᵥ y₀), e1, nsmul_add, nsmul_sub, (hy g).2, (hy₀ g).2, sub_zero,
    zero_add]

variable {X}

theorem exists_exceptional_fields_curve {𝒜 : CyclicRealizationClass}
    {𝒞 : CurveRealizationClass} (hE : StabilityHypotheses 𝒜 𝒞) (hX : X ∈ 𝒞 p F L) :
    ∃ E : Set (IntermediateField F L), E.Finite ∧ ∀ (Y : ℝ) (B : IntermediateField F L),
      B ∈ cyclicFields p F L Y → X.jacobian.pointsOver B = X.jacobian.pointsOver ⊥ → B ∉ E →
        {x : X.Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x} := by
  obtain ⟨hJ, hAJ⟩ := hE.abelJacobi p F L X hX
  have hMW := hE.mordellWeil p F L _ hJ
  have hTF := hE.torsionFinite p F L _ hJ
  have hGD := hE.geoDiscrete p F L _ hJ
  have hinj := hAJ.1
  have hequiv := hAJ.2.1
  have hopen := hAJ.2.2.2.2.2.2.2
  have hstab : ∀ (x : X.Pts) (g : Gal(L/F)), g • X.abel x = X.abel x → g • x = x :=
    fun x g h => hinj (by rw [hequiv]; exact h)
  obtain ⟨R, hRfin, hR⟩ :=
    exists_finite_representatives (hMW ⊥ inferInstance) hTF p (Fact.out : p.Prime).pos
  by_cases h0 : ∃ x₀ : X.Pts, ∀ g : Gal(L/F), g • X.abel x₀ -ᵥ X.abel x₀ ∈
      X.jacobian.pointsOver ⊥ ∧ p • (g • X.abel x₀ -ᵥ X.abel x₀) = 0
  · obtain ⟨x₀, hx₀⟩ := h0
    let O : X.jacobian.Geo → Subgroup Gal(L/F) := fun r =>
      MulAction.stabilizer Gal(L/F) r ⊓ MulAction.stabilizer Gal(L/F) x₀
    have hO : ∀ r, IsOpen (O r : Set Gal(L/F)) := fun r => (hGD r).inter (hopen x₀)
    refine ⟨⋃ r ∈ R, IntermediateField.fixedField '' {H : Subgroup Gal(L/F) | O r ≤ H},
      hRfin.biUnion fun r _ => (finite_subgroups_ge (O r) (hO r)).image _, ?_⟩
    intro Y B hB hgood hBE
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx g _ => hx g)
    by_contra hnot
    have hy := vsub_mem_of_cyclicField X hAJ hB hgood (X.abel x)
      (fun g hg => by rw [← hequiv, hx g hg])
    obtain ⟨r, hrR, hdr⟩ := hR _ (nsmul_vsub_mem_bot X hAJ hy hx₀)
    have hle : O r ≤ MulAction.stabilizer Gal(L/F) x := by
      rintro g ⟨hgr, hgx₀⟩
      refine MulAction.mem_stabilizer_iff.mpr (hstab x g ?_)
      have hd : g • (X.abel x -ᵥ X.abel x₀) = X.abel x -ᵥ X.abel x₀ := by
        have e : X.abel x -ᵥ X.abel x₀ = (X.abel x -ᵥ X.abel x₀ - r) + r := by abel
        rw [e, smul_add, (mem_pointsOver_bot _ _).mp hdr g, MulAction.mem_stabilizer_iff.mp hgr]
      have hx0' : g • X.abel x₀ = X.abel x₀ := by
        rw [← hequiv, MulAction.mem_stabilizer_iff.mp hgx₀]
      have := hAJ.2.2.1 g (X.abel x -ᵥ X.abel x₀) (X.abel x₀)
      rwa [vsub_vadd, hd, hx0', vsub_vadd] at this
    have hne : MulAction.stabilizer Gal(L/F) x ≠ ⊤ := by
      intro htop
      refine hnot fun g => ?_
      have : g ∈ MulAction.stabilizer Gal(L/F) x := by
        rw [htop]
        exact Subgroup.mem_top g
      exact this
    have hfd : FiniteDimensional F B := hB.1
    have hBeq := eq_fixedField_of_fixingSubgroup_le (hopen x) hne hB.2.2.1
      (fun g hg => hx g hg)
    exact hBE (Set.mem_biUnion hrR ⟨_, hle, hBeq.symm⟩)
  · refine ⟨∅, Set.finite_empty, fun Y B hB hgood _ => ?_⟩
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx g _ => hx g)
    exact absurd ⟨x, vsub_mem_of_cyclicField X hAJ hB hgood (X.abel x)
      (fun g hg => by rw [← hequiv, hx g hg])⟩ h0

end B0199.Cyclic

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem curveStability_of_sparse {p : ℕ} [Fact p.Prime] {F L : Type} [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] {𝒜 : CyclicRealizationClass}
    {𝒞 : CurveRealizationClass} (hE : StabilityHypotheses 𝒜 𝒞) {k l : ℕ}
    {A : Fin k → CyclicRealization p F L}
    {X : Fin l → CurveRealization p F L} (hA : ∀ i, A i ∈ 𝒜 p F L)
    (hbadA : ∀ i, SelmerSparse (A i)) (hX : ∀ j, X j ∈ 𝒞 p F L)
    (hbadX : ∀ j, SelmerSparse (X j).jacobian) :
    Tendsto (fieldMass p F L fun B => (∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
      (A i).corank B = (A i).corank ⊥) ∧
      ∀ j, {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})
      atTop (𝓝 1) := by
  let J : Fin l → CyclicRealization p F L := fun j => (X j).jacobian
  have h1 := diophantineStability_of_sparse hE hA hbadA
  have h2 := diophantineStability_of_sparse (A := J) hE
    (fun j => (hE.abelJacobi p F L (X j) (hX j)).1) hbadX
  choose E hEfin hEgood using fun j => exists_exceptional_fields_curve hE (hX j)
  obtain ⟨c, hc, hev⟩ := eventually_scale_le_cyclicFields p F L hE.cyclicFieldCount
  have hsb : ∀ᶠ Y in atTop, 1 < supportBound p F Y :=
    (tendsto_supportBound (p := p) (F := F)).eventually (eventually_gt_atTop 1)
  have hpos : ∀ᶠ Y in atTop, 0 < ((cyclicFields p F L Y).ncard : ℝ) := by
    filter_upwards [hev, hsb] with Y hY h1
    exact lt_of_lt_of_le (mul_pos hc (scale_pos _ h1)) hY
  have hC : Tendsto (fun Y => ((cyclicFields p F L Y).ncard : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hev ((((tendsto_scale_atTop (p := p) (F := F) (L := L)).comp
      (tendsto_supportBound (p := p) (F := F)))).const_mul_atTop hc)
  have hbad : ∀ P : IntermediateField F L → Prop, Tendsto (fieldMass p F L P) atTop (𝓝 1) →
      Tendsto (fun Y => ({B | B ∈ cyclicFields p F L Y ∧ ¬ P B}.ncard : ℝ) /
        ((cyclicFields p F L Y).ncard : ℝ)) atTop (𝓝 0) := by
    intro P hP
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hP
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [hpos] with Y hY
    have hfin := Set.finite_of_ncard_pos (s := cyclicFields p F L Y) (by exact_mod_cast hY)
    have := ncard_filter_add hfin P
    unfold fieldMass
    field_simp
    linarith
  have hEU : (⋃ j, E j).Finite := Set.finite_iUnion hEfin
  have hE0 : Tendsto (fun Y => ((⋃ j, E j).ncard : ℝ) / ((cyclicFields p F L Y).ncard : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hC
  refine tendsto_fieldMass_one _ hpos ?_
  have hlim := ((hbad _ h1).add (hbad _ h2)).add hE0
  rw [zero_add, zero_add] at hlim
  refine squeeze_zero' (Eventually.of_forall fun Y =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hpos] with Y hY
  have hfin := Set.finite_of_ncard_pos (s := cyclicFields p F L Y) (by exact_mod_cast hY)
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hY.le
  set PA : IntermediateField F L → Prop := fun B => ∀ i, (A i).pointsOver B =
    (A i).pointsOver ⊥ ∧ (A i).corank B = (A i).corank ⊥ with hPA
  set PJ : IntermediateField F L → Prop := fun B => ∀ j, (J j).pointsOver B =
    (J j).pointsOver ⊥ ∧ (J j).corank B = (J j).corank ⊥ with hPJ
  have hsub : {B | B ∈ cyclicFields p F L Y ∧ ¬ (PA B ∧ ∀ j, {x : (X j).Pts |
      ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})} ⊆
      ({B | B ∈ cyclicFields p F L Y ∧ ¬ PA B} ∪ {B | B ∈ cyclicFields p F L Y ∧ ¬ PJ B}) ∪
        ⋃ j, E j := by
    rintro B ⟨hB, hQ⟩
    by_cases hA' : PA B
    · by_cases hJ' : PJ B
      · right
        by_contra hBE
        exact hQ ⟨hA', fun j => hEgood j Y B hB (hJ' j).1
          fun (h : B ∈ E j) => hBE (Set.mem_iUnion.mpr ⟨j, h⟩)⟩
      · exact Or.inl (Or.inr ⟨hB, hJ'⟩)
    · exact Or.inl (Or.inl ⟨hB, hA'⟩)
  have hfA : {B | B ∈ cyclicFields p F L Y ∧ ¬ PA B}.Finite := hfin.subset fun B h => h.1
  have hfJ : {B | B ∈ cyclicFields p F L Y ∧ ¬ PJ B}.Finite := hfin.subset fun B h => h.1
  calc _ ≤ ((({B | B ∈ cyclicFields p F L Y ∧ ¬ PA B} ∪
          {B | B ∈ cyclicFields p F L Y ∧ ¬ PJ B}) ∪ ⋃ j, E j).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub ((hfA.union hfJ).union hEU)
    _ ≤ (({B | B ∈ cyclicFields p F L Y ∧ ¬ PA B} ∪
          {B | B ∈ cyclicFields p F L Y ∧ ¬ PJ B}).ncard : ℝ) + ((⋃ j, E j).ncard : ℝ) := by
        exact_mod_cast Set.ncard_union_le _ _
    _ ≤ _ := by
        have := Set.ncard_union_le {B | B ∈ cyclicFields p F L Y ∧ ¬ PA B}
          {B | B ∈ cyclicFields p F L Y ∧ ¬ PJ B}
        have : ((({B | B ∈ cyclicFields p F L Y ∧ ¬ PA B} ∪
            {B | B ∈ cyclicFields p F L Y ∧ ¬ PJ B}).ncard : ℕ) : ℝ) ≤
            (({B | B ∈ cyclicFields p F L Y ∧ ¬ PA B}.ncard : ℕ) : ℝ) +
              (({B | B ∈ cyclicFields p F L Y ∧ ¬ PJ B}.ncard : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith

end B0199.Cyclic
