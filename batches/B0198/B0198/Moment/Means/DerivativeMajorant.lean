module

public import B0198.Moment.Means.VertexRows
public import B0198.Moment.Means.RectangleMajorant
public import B0198.Moment.Means.ColumnTransfer

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField
open B0198.RamifiedCharacters (Extension)
open scoped BigOperators

variable {D : Datum}

def rectangleBound (K₀ A B Δ : ℝ) (n : ℕ) (C₀ : ℝ) : ℝ :=
  K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
    (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))

theorem rectangleBound_nonneg {K₀ A B Δ : ℝ} (n : ℕ) {C₀ : ℝ} (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hΔ : 0 ≤ Δ) : 0 ≤ rectangleBound K₀ A B Δ n C₀ := by
  unfold rectangleBound
  have hlog : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
  refine mul_nonneg (mul_nonneg (mul_nonneg hK₀ hA) (by linarith)) (add_nonneg ?_ ?_)
  · exact div_nonneg (pow_nonneg hlog n) (Real.sqrt_nonneg A)
  · exact div_nonneg (Real.rpow_nonneg (mul_nonneg hΔ hA) _)
      (Real.rpow_nonneg (by linarith) _)

open scoped Classical in
theorem derivative_majorant (hrect : Arith.GaloisRectangleDyadic) (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (n : ℕ) (c : ℝ) (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (fr : CubeFrame D) (spec : Specification fr) (J : ℕ)
      (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
        Extension (PrefixRing D fr.d.lattice fr.k)) (A B Δ : ℝ),
      2 ≤ A → 2 ≤ B → 0 ≤ Δ → 1 ≤ fr.k →
      (∀ x y, HasReferenceSections fr (fr.halfResidue spec.column.2.2.2.1) J x y (Zf x y)) →
      betaResidue D fr.d.lattice (fr.halfResidue spec.column.2.2.2.1)
        (fr.halfResidue spec.column.2.2.2.2) = 1 →
      Function.Injective (fun i => (fr.prefixRecords i).1) →
      (∀ i, (fr.prefixRecords i).1 ≠ fr.recordA.1 ∧ (fr.prefixRecords i).1 ≠ fr.recordB.1) →
      fr.recordA.1 ≠ fr.recordB.1 →
      (∀ i, ∀ p ∈ candidates D fr.k fr.X (fr.prefixRecords i), primeNorm p ≤ A) →
      (∀ p ∈ candidates D fr.k fr.X fr.recordA, primeNorm p ≤ A) →
      (∀ p ∈ candidates D fr.k fr.X fr.recordB, primeNorm p ∈ Set.Icc B (2 * B)) →
      (Ideal.absNorm (Ideal.span {(2 : 𝓞 D.F)}) : ℝ) ^ 2 * ∏ p ∈ enlargedSet D, primeNorm p ≤ A →
      (Fintype.card fr.axisA.carrier : ℝ) ≤ c * A →
      (Fintype.card fr.axisB.carrier : ℝ) ≤ c * B →
      (∀ (P : (Fin fr.k → Bool) → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
        (f : (Fin fr.k → Bool) → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
        (Rp : Finset (PrimeIdeal D.F)),
        (∀ ν, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) (P ν)
          (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν)) →
        (∀ ν i, (P ν i).1 ∈ candidates D fr.k fr.X (fr.prefixRecords i) ∧
          (P ν i).2 ∈ candidates D fr.k fr.X (fr.prefixRecords i)) →
        (∀ ν i, (P ν i).1 ∈ Rp ∧ (P ν i).2 ∈ Rp) → Rp.card ≤ 3 * fr.k →
        ∀ [NumberField (prefixCompositum fr P f)],
          Module.finrank ℚ (prefixCompositum fr P f) ≤ n ∧
          Module.finrank D.F (prefixCompositum fr P f) ≤ n ∧
          |(absoluteDiscriminant (prefixCompositum fr P f) : ℝ)| ≤ Δ) →
      ∀ x z y, apart fr.prefixAxes x y → apart fr.prefixAxes x z →
      majorant (derivative fr.prefixAxes
          (fun x' a b => restrictedSign fr spec Zf (prefixCondition fr) x' y a b) x z)
        (rectangleBound K₀ A B Δ n (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ) /
            ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) +
          (2 ^ fr.k * J : ℝ) / Fintype.card fr.axisA.carrier) := by
  obtain ⟨K₀, hK₀, hR⟩ := rectangle_majorant hrect n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro fr spec J Zf A B Δ hA hB hΔ hk hanc hβ hcell hcAB hAB hnP hnA hnB hS hα hβc hT x z y
    hxy hxz
  set F := derivative fr.prefixAxes
    (fun x' a b => restrictedSign fr spec Zf (prefixCondition fr) x' y a b) x z with hFdef
  have hFprod : ∀ a b, F a b =
      ∏ ε, restrictedSign fr spec Zf (prefixCondition fr) (vertex fr.prefixAxes ε x z) y a b :=
    fun a b => derivative_restrictedSign fr spec Zf _ y x z a b
  have hF1 : ∀ a b, ‖F a b‖ ≤ 1 := fun a b => by
    rw [hFprod, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun ε _ => norm_restrictedSign fr spec Zf _ _ y a b)
  have hcardα : (0 : ℝ) < Fintype.card fr.axisA.carrier := by
    exact_mod_cast Fintype.card_pos
  have hcardβ : (0 : ℝ) < Fintype.card fr.axisB.carrier := by
    exact_mod_cast Fintype.card_pos
  have hRB := rectangleBound_nonneg (K₀ := K₀) (A := A) (B := B) (Δ := Δ) n
    (C₀ := (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ)) hK₀.le (by linarith)
    (by linarith) hΔ
  have hKnn : 0 ≤ rectangleBound K₀ A B Δ n (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ) /
      ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) +
      (2 ^ fr.k * J : ℝ) / Fintype.card fr.axisA.carrier :=
    add_nonneg (div_nonneg hRB (mul_pos hcardα hcardβ).le) (div_nonneg (by positivity) hcardα.le)
  obtain ⟨R, C, hRC⟩ := restriction_rectangle fr x z y
  by_cases hne : ∃ a₀ b₀, a₀ ∈ R ∧ b₀ ∈ C
  swap
  · have h0 : ∀ a b, F a b = 0 := fun a b => by
      rw [hFprod]
      exact prod_restrictedSign_of_not fr spec Zf fun hall => hne ⟨a, b, (hRC a b).mp hall⟩
    refine majorant_mono (majorant_of_rows (∅ : Finset fr.axisA.carrier) (fun a b _ => h0 a b)
      hF1) ?_
    rw [Finset.card_empty, Nat.cast_zero, zero_div]
    exact hKnn
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hne
  have hg₀ := (hRC a₀ b₀).mpr ⟨ha₀, hb₀⟩
  have hent : ∀ (ν : Fin fr.k → Bool) i, ∃ p,
      (if ν i then fr.prefixEntry z i else fr.prefixEntry x i) = some p := by
    intro ν i
    obtain ⟨t, -, ht, -⟩ := hg₀ (castVertex fr ν)
    rw [tupleAt_eq_some_iff] at ht
    exact ⟨t.1 i, (prefixEntry_castVertex fr ν x z i).symm.trans (ht.1 i)⟩
  have hx : ∀ i, ∃ p, fr.prefixEntry x i = some p := fun i => by
    simpa using hent (fun _ => false) i
  have hz : ∀ i, ∃ p, fr.prefixEntry z i = some p := fun i => by
    simpa using hent (fun _ => true) i
  have hy : ∀ i, ∃ p, fr.prefixEntry y i = some p := fun i => by
    obtain ⟨-, Q, -, hQ, -⟩ := hg₀ (castVertex fr fun _ => false)
    exact ⟨Q i, hQ i⟩
  choose P₁ hP₁ using hx
  choose P₂ hP₂ using hz
  choose P₀ hP₀ using hy
  have hc₀ : ∀ i, P₀ i ∈ candidates D fr.k fr.X (fr.prefixRecords i) :=
    fun i => mem_candidates_of_padding (hP₀ i)
  have hc₁ : ∀ i, P₁ i ∈ candidates D fr.k fr.X (fr.prefixRecords i) :=
    fun i => mem_candidates_of_padding (hP₁ i)
  have hc₂ : ∀ i, P₂ i ∈ candidates D fr.k fr.X (fr.prefixRecords i) :=
    fun i => mem_candidates_of_padding (hP₂ i)
  have hS₀ : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D ∧ P₂ i ∉ enlargedSet D :=
    fun i => ⟨not_mem_of_candidate (hc₀ i), not_mem_of_candidate (hc₁ i),
      not_mem_of_candidate (hc₂ i)⟩
  have hap : ∀ {u w : Points fr.prefixAxes} {Pu Pw : Fin fr.k → PrimeIdeal D.F},
      apart fr.prefixAxes u w → (∀ i, fr.prefixEntry u i = some (Pu i)) →
      (∀ i, fr.prefixEntry w i = some (Pw i)) → ∀ i, Pu i ≠ Pw i := by
    intro u w Pu Pw huw hu hw i h
    have hne := (apart_axisList_iff fr.k _ u w).mp huw i
    have e₀ : padding D fr.k fr.X (fr.prefixRecords i) (pointValue fr.k _ u i) = some (Pu i) :=
      hu i
    have e₁ : padding D fr.k fr.X (fr.prefixRecords i) (pointValue fr.k _ w i) = some (Pu i) :=
      h ▸ hw i
    exact hne (padding_injective (exists_padding fr.k fr.X _) e₀ e₁)
  have hpre : ∀ i j, i ≠ j → ∀ p p', p ∈ candidates D fr.k fr.X (fr.prefixRecords i) →
      p' ∈ candidates D fr.k fr.X (fr.prefixRecords j) → p ≠ p' :=
    fun i j hij p p' hp hp' => ne_of_cell hp hp' fun h => hij (hcell h)
  have hdist : ∀ i j, P₁ j ≠ P₀ i ∧ P₁ j ≠ P₂ i ∧ (i ≠ j → P₁ j ≠ P₁ i) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨hap hxy hP₁ hP₀ i, hap hxz hP₁ hP₂ i, fun h => absurd rfl h⟩
    · exact ⟨hpre j i (Ne.symm hij) _ _ (hc₁ j) (hc₀ i),
        hpre j i (Ne.symm hij) _ _ (hc₁ j) (hc₂ i),
        fun _ => hpre j i (Ne.symm hij) _ _ (hc₁ j) (hc₁ i)⟩
  have hVnot := vertexPairs_not_mem hS₀
  have hVent : ∀ ν i, fr.prefixEntry (vertex fr.prefixAxes (castVertex fr ν) x z) i =
      some (vertexPairs P₀ P₁ P₂ ν i).1 ∧
        fr.prefixEntry y i = some (vertexPairs P₀ P₁ P₂ ν i).2 := by
    intro ν i
    refine ⟨?_, hP₀ i⟩
    rw [prefixEntry_castVertex]
    simp only [vertexPairs]
    split_ifs
    · exact hP₂ i
    · exact hP₁ i
  have hcondV : ∀ ν a b, prefixCondition fr (vertex fr.prefixAxes (castVertex fr ν) x z) y a b →
      ∃ e e', padding D fr.k fr.X fr.recordA a = some e ∧
        padding D fr.k fr.X fr.recordB b = some e' ∧
        (∃ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
          (vertexPairs P₀ P₁ P₂ ν) (fun i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
            (vertexPairs P₀ P₁ P₂ ν i).2) f) ∧
        ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
          (vertexPairs P₀ P₁ P₂ ν) (fun i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
            (vertexPairs P₀ P₁ P₂ ν i).2) f →
          IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
            (vertexPairs P₀ P₁ P₂ ν i).2) f) e ∧
          IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
            (vertexPairs P₀ P₁ P₂ ν i).2) f) e' := by
    intro ν a b hg
    obtain ⟨t, Q, ht, hQ, hsol, hspl⟩ := hg
    rw [tupleAt_eq_some_iff] at ht
    have e1 : ∀ i, t.1 i = (vertexPairs P₀ P₁ P₂ ν i).1 :=
      fun i => Option.some_injective _ ((ht.1 i).symm.trans (hVent ν i).1)
    have e2 : ∀ i, Q i = (vertexPairs P₀ P₁ P₂ ν i).2 :=
      fun i => Option.some_injective _ ((hQ i).symm.trans (hVent ν i).2)
    have hpair : (fun i => (t.1 i, Q i)) = vertexPairs P₀ P₁ P₂ ν :=
      funext fun i => Prod.ext (e1 i) (e2 i)
    have hη : (fun i => twistDifference fr.d (t.1 i) (Q i)) = fun i =>
        twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2 :=
      funext fun i => by rw [e1, e2]
    rw [hpair, hη] at hsol hspl
    exact ⟨t.2.1, t.2.2, ht.2.1, ht.2.2, hsol, hspl⟩
  have hsolv : ∀ ν, ∃ f, PrefixProblem fr.d
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) (vertexPairs P₀ P₁ P₂ ν)
      (fun i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
        (vertexPairs P₀ P₁ P₂ ν i).2) f := fun ν => by
    obtain ⟨-, -, -, -, h, -⟩ := hcondV ν a₀ b₀ (hg₀ _)
    exact h
  have hdata := fun ν => hanc (vertex fr.prefixAxes (castVertex fr ν) x z) y
    (vertexPairs P₀ P₁ P₂ ν) (hVent ν) (hVnot ν) (hsolv ν)
  choose fν hfν anc hanc_card hanc_sec using hdata
  have hfd : ∀ ν, FiniteDimensional D.F (prefixField fr.d (fun i => twistDifference fr.d
      (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (fν ν)) := fun ν =>
    finiteDimensional_prefixField fr.d _
      (fun i => twistDifference_mul hsec hbig fr.d (hVnot ν i).1 (hVnot ν i).2)
      (fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hVnot ν i).1 (hVnot ν i).2)
      (fν ν) (hfν ν).2.1 (hfν ν).1
  set T := prefixCompositum fr (vertexPairs P₀ P₁ P₂) fν with hTdef
  have hTfd : FiniteDimensional D.F T := IntermediateField.finiteDimensional_iSup_of_finite
  let _ : NumberField T := numberField_intermediateField T
  have _ : IsAlgClosure T D.L := isAlgClosure_intermediateField T
  have hVcand : ∀ ν i, (vertexPairs P₀ P₁ P₂ ν i).1 ∈ candidates D fr.k fr.X (fr.prefixRecords i) ∧
      (vertexPairs P₀ P₁ P₂ ν i).2 ∈ candidates D fr.k fr.X (fr.prefixRecords i) := by
    intro ν i
    refine ⟨?_, hc₀ i⟩
    simp only [vertexPairs]
    split_ifs
    · exact hc₂ i
    · exact hc₁ i
  have hVR : ∀ ν i, (vertexPairs P₀ P₁ P₂ ν i).1 ∈
      Finset.univ.image P₀ ∪ Finset.univ.image P₁ ∪ Finset.univ.image P₂ ∧
      (vertexPairs P₀ P₁ P₂ ν i).2 ∈
        Finset.univ.image P₀ ∪ Finset.univ.image P₁ ∪ Finset.univ.image P₂ := by
    intro ν i
    refine ⟨?_, by simp [vertexPairs]⟩
    simp only [vertexPairs]
    split_ifs <;> simp
  have hRcard : (Finset.univ.image P₀ ∪ Finset.univ.image P₁ ∪ Finset.univ.image P₂).card ≤
      3 * fr.k := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    have h₀ := (Finset.card_image_le (s := Finset.univ) (f := P₀)).trans
      (le_of_eq (Finset.card_fin fr.k))
    have h₁ := (Finset.card_image_le (s := Finset.univ) (f := P₁)).trans
      (le_of_eq (Finset.card_fin fr.k))
    have h₂ := (Finset.card_image_le (s := Finset.univ) (f := P₂)).trans
      (le_of_eq (Finset.card_fin fr.k))
    omega
  obtain ⟨hdegQ, hdegF, hdisc⟩ := hT (vertexPairs P₀ P₁ P₂) fν _ hfν hVcand hVR hRcard
  obtain ⟨Ra, hRa⟩ : ∃ Ra : Finset fr.axisA.carrier, ∀ a, a ∈ Ra ↔ a ∈ R ∧
      ∃ ν, ∃ e, padding D fr.k fr.X fr.recordA a = some e ∧ e ∈ anc ν :=
    ⟨R.filter fun a : fr.axisA.carrier =>
      ∃ ν, ∃ e, padding D fr.k fr.X fr.recordA a = some e ∧ e ∈ anc ν,
      fun a => Finset.mem_filter⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Finset fr.axisA.carrier, ∀ a, a ∈ R' ↔ a ∈ R ∧
      ¬ ∃ ν, ∃ e, padding D fr.k fr.X fr.recordA a = some e ∧ e ∈ anc ν :=
    ⟨R.filter fun a : fr.axisA.carrier =>
      ¬ ∃ ν, ∃ e, padding D fr.k fr.X fr.recordA a = some e ∧ e ∈ anc ν,
      fun a => Finset.mem_filter⟩
  have hRa_card : (Ra.card : ℝ) ≤ 2 ^ fr.k * J := by
    have h1 : ∀ ν, ((Finset.univ : Finset fr.axisA.carrier).filter fun a : fr.axisA.carrier =>
        ∃ e, padding D fr.k fr.X fr.recordA a = some e ∧ e ∈ anc ν).card ≤ J := by
      intro ν
      refine le_trans ?_ (hanc_card ν)
      refine Finset.card_le_card_of_injOn
        (fun a => (padding D fr.k fr.X fr.recordA a).getD (P₀ ⟨0, hk⟩)) ?_ ?_
      · intro a ha
        obtain ⟨e, he, hea⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        simp only [he, Option.getD_some]
        exact hea
      · intro a ha a' ha' h
        obtain ⟨e, he, -⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        obtain ⟨e', he', -⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha')).2
        simp only [he, he', Option.getD_some] at h
        subst h
        exact padding_injective (exists_padding _ _ _) he he'
    have h2 : Ra ⊆ (Finset.univ : Finset (Fin fr.k → Bool)).biUnion fun ν =>
        (Finset.univ : Finset fr.axisA.carrier).filter fun a : fr.axisA.carrier =>
          ∃ e, padding D fr.k fr.X fr.recordA a = some e ∧ e ∈ anc ν := by
      intro a ha
      obtain ⟨ν, e, he, hea⟩ := ((hRa a).mp ha).2
      exact Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hea⟩⟩
    have hN : Ra.card ≤ 2 ^ fr.k * J := by
      calc Ra.card ≤ _ := Finset.card_le_card h2
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _ν : Fin fr.k → Bool, J := Finset.sum_le_sum fun ν _ => by convert h1 ν
        _ = 2 ^ fr.k * J := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hN
  have hrow : ∀ a, a ∈ R' → ∃ e, padding D fr.k fr.X fr.recordA a = some e ∧
      ∃ e₀ : (Fin fr.k → Bool) → PrimeIdeal D.F,
      ∃ θ : (Fin fr.k → Bool) → Gal(D.L/D.F) → ZMod 2, ∀ ν, e₀ ν ∈ anc ν ∧
        (∃ a', padding D fr.k fr.X fr.recordA a' = some (e₀ ν)) ∧
        IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1) (vertexPairs P₀ P₁ P₂ ν) (fν ν)
          (e₀ ν) e (θ ν) (Zf (vertex fr.prefixAxes (castVertex fr ν) x z) y a) := by
    intro a ha
    rw [hR'] at ha
    have hcond := (hRC a b₀).mpr ⟨ha.1, hb₀⟩
    obtain ⟨e, -, he, -, -, -⟩ := hcondV (fun _ => false) a b₀ (hcond _)
    have hce := mem_candidates_of_padding he
    have hper : ∀ ν, ∃ e₀ ∈ anc ν, (∃ a', padding D fr.k fr.X fr.recordA a' = some e₀) ∧
        ∃ θ, IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1)
          (vertexPairs P₀ P₁ P₂ ν) (fν ν) e₀ e θ
          (Zf (vertex fr.prefixAxes (castVertex fr ν) x z) y a) := by
      intro ν
      obtain ⟨e1, _, he1, _, _, hspl⟩ := hcondV ν a b₀ (hcond _)
      have hee : e1 = e := Option.some_injective _ (he1.symm.trans he)
      subst hee
      refine hanc_sec ν a e1 he1 (not_mem_of_candidate hce) (fun i => ⟨?_, ?_⟩)
        (hspl (fν ν) (hfν ν)).1
      · simp only [vertexPairs]
        split_ifs
        · exact ne_of_cell hce (hc₂ i) (hcAB i).1.symm
        · exact ne_of_cell hce (hc₁ i) (hcAB i).1.symm
      · exact ne_of_cell hce (hc₀ i) (hcAB i).1.symm
    choose e₀ he₀ ha' θ hθ using hper
    exact ⟨e, he, e₀, θ, fun ν => ⟨he₀ ν, ha' ν, hθ ν⟩⟩
  choose eA heA e₀ θ hdat using hrow
  obtain ⟨ψ, hψ⟩ : ∃ ψ : fr.axisA.carrier → Gal(D.L/T) →* ℤˣ, ∀ a (h : a ∈ R'), ψ a =
      rowCharacter fr (fun ν => Zf (vertex fr.prefixAxes (castVertex fr ν) x z) y a)
        (fun ν => extensionAction fr.d (fun i => twistDifference fr.d
          (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (fν ν))
        (fun ν => (hdat a h ν).2.2.2.1) T (extensionAction_compositum hsec hbig fr hfν hVnot)
        (fr.halfResidue spec.column.2.2.2.2) :=
    ⟨fun a => if h : a ∈ R' then rowCharacter fr
        (fun ν => Zf (vertex fr.prefixAxes (castVertex fr ν) x z) y a)
        (fun ν => extensionAction fr.d (fun i => twistDifference fr.d
          (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (fν ν))
        (fun ν => (hdat a h ν).2.2.2.1) T (extensionAction_compositum hsec hbig fr hfν hVnot)
        (fr.halfResidue spec.column.2.2.2.2) else 1, fun a h => by simp [h]⟩
  have hcol : ∀ b, b ∈ C → ∃ Bp, padding D fr.k fr.X fr.recordB b = some Bp ∧
      selPhi D.L Bp ∈ T.fixingSubgroup := by
    intro b hb
    have hcond := (hRC a₀ b).mpr ⟨ha₀, hb⟩
    obtain ⟨-, Bp, -, hBp, -, -⟩ := hcondV (fun _ => false) a₀ b (hcond _)
    refine ⟨Bp, hBp, mem_fixingSubgroup_iSup (fun ν => prefixField fr.d (fun i =>
      twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (fν ν))
      fun ν => ?_⟩
    obtain ⟨_, e', _, he', _, hspl⟩ := hcondV ν a₀ b (hcond _)
    have hee : e' = Bp := Option.some_injective _ (he'.symm.trans hBp)
    subst hee
    exact (hspl (fν ν) (hfν ν)).2 _ (selPhi_spec e').2
  choose Bof hBof hφT using hcol
  have hcol2 : ∀ b (h : b ∈ C), ∃ qb : PrimeIdeal T, primeNorm qb = primeNorm (Bof b h) ∧
      (primeAbove D.L (Bof b h)).LiesOver qb.asIdeal ∧
      IsFrobenius D.L qb (primeAbove D.L (Bof b h))
        (T.fixingSubgroupEquiv ⟨selPhi D.L (Bof b h), hφT b h⟩) := by
    intro b h
    have := (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) (Bof b h)).1
    have := (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) (Bof b h)).2
    exact ⟨_, frobenius_under T (Bof b h) (primeAbove D.L (Bof b h)) (selPhi D.L (Bof b h))
      (selPhi_spec _).1 (hφT b h)⟩
  choose qOf hqN hqL hqF using hcol2
  have hunder : ∀ b (h : b ∈ C), Bof b h = primeUnder (qOf b h) := by
    intro b h
    have := hqL b h
    have : (qOf b h).asIdeal.LiesOver (primeUnder (F := D.F) (qOf b h)).asIdeal :=
      liesOver_primeUnder _
    have := (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) (Bof b h)).2
    have : (primeAbove D.L (Bof b h)).LiesOver (primeUnder (F := D.F) (qOf b h)).asIdeal :=
      Ideal.LiesOver.trans _ (qOf b h).asIdeal _
    ext1
    rw [Ideal.over_def (primeAbove D.L (Bof b h)) (Bof b h).asIdeal,
      Ideal.over_def (primeAbove D.L (Bof b h)) (primeUnder (F := D.F) (qOf b h)).asIdeal]
  obtain ⟨qc, hqc⟩ : ∃ qc : fr.axisB.carrier → PrimeIdeal T, ∀ b (h : b ∈ C), qc b = qOf b h :=
    ⟨fun b => if h : b ∈ C then qOf b h else qOf b₀ hb₀, fun b h => by simp [h]⟩
  obtain ⟨Pc, hPc⟩ : ∃ Pc : fr.axisB.carrier → Ideal (𝓞 D.L), ∀ b (h : b ∈ C),
      Pc b = primeAbove D.L (Bof b h) :=
    ⟨fun b => if h : b ∈ C then primeAbove D.L (Bof b h) else ⊥, fun b h => by simp [h]⟩
  obtain ⟨φc, hφc⟩ : ∃ φc : fr.axisB.carrier → Gal(D.L/T), ∀ b (h : b ∈ C),
      φc b = T.fixingSubgroupEquiv ⟨selPhi D.L (Bof b h), hφT b h⟩ :=
    ⟨fun b => if h : b ∈ C then T.fixingSubgroupEquiv ⟨selPhi D.L (Bof b h), hφT b h⟩ else 1,
      fun b h => by simp [h]⟩
  obtain ⟨Ms, hMs⟩ : ∃ Ms : (a : fr.axisA.carrier) → a ∈ R' → Finset (PrimeIdeal D.F),
      ∀ a h, Ms a h = Finset.univ.image P₀ ∪ Finset.univ.image P₁ ∪ Finset.univ.image P₂ ∪
        Finset.univ.image (e₀ a h) ∪ {eA a h} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : fr.axisA.carrier → Finset (PrimeIdeal T), ∀ a (h : a ∈ R'),
      Z a = primesAbove T (enlargedSet D ∪ Ms a h) :=
    ⟨fun a => if h : a ∈ R' then primesAbove T (enlargedSet D ∪ Ms a h) else ∅,
      fun a h => by simp [h]⟩
  have hMsmem : ∀ a (h : a ∈ R'), (∀ i, P₀ i ∈ enlargedSet D ∪ Ms a h ∧
      P₁ i ∈ enlargedSet D ∪ Ms a h ∧ P₂ i ∈ enlargedSet D ∪ Ms a h) ∧
      (∀ ν, e₀ a h ν ∈ enlargedSet D ∪ Ms a h) ∧ eA a h ∈ enlargedSet D ∪ Ms a h := by
    intro a h
    rw [hMs a h]
    refine ⟨fun i => ⟨?_, ?_, ?_⟩, fun ν => ?_, ?_⟩ <;> simp
  have hVmem : ∀ a (h : a ∈ R'), ∀ ν i, (vertexPairs P₀ P₁ P₂ ν i).1 ∈ enlargedSet D ∪ Ms a h ∧
      (vertexPairs P₀ P₁ P₂ ν i).2 ∈ enlargedSet D ∪ Ms a h := by
    intro a h ν i
    refine ⟨?_, ((hMsmem a h).1 i).1⟩
    simp only [vertexPairs]
    split_ifs
    · exact ((hMsmem a h).1 i).2.2
    · exact ((hMsmem a h).1 i).2.1
  have hMsN : ∀ a (h : a ∈ R'), ∀ p ∈ Ms a h, primeNorm p ≤ A := by
    intro a h p hp
    rw [hMs a h] at hp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hp
    rcases hp with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨ν, rfl⟩) | rfl
    · exact hnP i _ (hc₀ i)
    · exact hnP i _ (hc₁ i)
    · exact hnP i _ (hc₂ i)
    · obtain ⟨a', ha'⟩ := (hdat a h ν).2.1
      exact hnA _ (mem_candidates_of_padding ha')
    · exact hnA _ (mem_candidates_of_padding (heA a h))
  have hMscard : ∀ a (h : a ∈ R'), (Ms a h).card ≤ 3 * fr.k + 2 ^ fr.k + 1 := by
    intro a h
    rw [hMs a h]
    have u1 := Finset.card_union_le (Finset.univ.image P₀ ∪ Finset.univ.image P₁ ∪
      Finset.univ.image P₂ ∪ Finset.univ.image (e₀ a h)) {eA a h}
    have u2 := Finset.card_union_le (Finset.univ.image P₀ ∪ Finset.univ.image P₁ ∪
      Finset.univ.image P₂) (Finset.univ.image (e₀ a h))
    have u3 := Finset.card_union_le (Finset.univ.image P₀ ∪ Finset.univ.image P₁)
      (Finset.univ.image P₂)
    have u4 := Finset.card_union_le (Finset.univ.image P₀) (Finset.univ.image P₁)
    have c0 : (Finset.univ.image P₀).card ≤ fr.k :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have c1 : (Finset.univ.image P₁).card ≤ fr.k :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have c2 : (Finset.univ.image P₂).card ≤ fr.k :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have c3 : (Finset.univ.image (e₀ a h)).card ≤ 2 ^ fr.k :=
      Finset.card_image_le.trans (by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    have c4 := Finset.card_singleton (eA a h)
    omega
  have hnotanc : ∀ a (h : a ∈ R'), ∀ ν, ∀ e ∈ anc ν, eA a h ≠ e := by
    intro a h ν e he hae
    exact ((hR' a).mp h).2 ⟨ν, eA a h, heA a h, hae ▸ he⟩
  have hC₀ : (1 : ℝ) ≤ (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := hR T D.L hdegQ A B (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ) hA hB hC₀
    R' C ψ Z qc Pc φc
    (fun a h => by
      rw [hψ a h]
      exact continuous_rowCharacter_compositum hsec hbig fr hfν hVnot
        (hY := fun ν => (hdat a h ν).2.2) (fr.halfResidue spec.column.2.2.2.2))
    (fun a h p h2 => by
      rw [hZ a h]
      exact dyadic_mem_primesAbove hbig T Finset.subset_union_left p h2)
    (fun a h p hp Q hQ hl g hg => by
      rw [hZ a h] at hp
      rw [hψ a h]
      exact rowCharacter_unramified hsec hbig fr hfν hVnot (hY := fun ν => (hdat a h ν).2.2)
        (fr.halfResidue spec.column.2.2.2.2) Finset.subset_union_left (hVmem a h)
        (fun ν => ((hMsmem a h).2.1 ν)) (hMsmem a h).2.2 p hp Q hQ hl hg)
    (fun a h => by
      rw [hZ a h]
      exact rayModulus_le_pow (enlargedSet D) (Ms a h) _ (fun P hP => mem_primesAbove.mp hP)
        (by linarith) hS (hMsN a h) (hMscard a h) hdegF)
    (fun a h a' h' hne => by
      rw [hψ a h, hψ a' h']
      have hcA := mem_candidates_of_padding (heA a h)
      exact rowCharacter_separates hsec hbig fr hk hS₀ hdist hfν hβ
        (fun ν => (hdat a h ν).2.2) (fun ν => (hdat a' h' ν).2.2) (not_mem_of_candidate hcA)
        (fun i => ⟨ne_of_cell hcA (hc₀ i) (hcAB i).1.symm, ne_of_cell hcA (hc₁ i) (hcAB i).1.symm,
          ne_of_cell hcA (hc₂ i) (hcAB i).1.symm⟩)
        (fun ν => hnotanc a h ν _ (hdat a h ν).1) (fun ν => hnotanc a h ν _ (hdat a' h' ν).1)
        (fun he => hne (padding_injective (exists_padding _ _ _) (heA a h) (he ▸ heA a' h'))))
    (fun b hb b' hb' h => by
      have hb1 := Finset.mem_coe.mp hb
      have hb2 := Finset.mem_coe.mp hb'
      rw [hqc b hb1, hqc b' hb2] at h
      have hB : Bof b hb1 = Bof b' hb2 := by rw [hunder b hb1, hunder b' hb2, h]
      exact padding_injective (exists_padding _ _ _) (hBof b hb1) (hB ▸ hBof b' hb2))
    (fun b h => by
      rw [hPc b h, hqc b h, hφc b h]
      exact ⟨(B0198.RamifiedCharacters.primeAbove_spec (L := D.L) (Bof b h)).1, hqL b h,
        hqF b h⟩)
    (fun b hb a h hmem => by
      rw [hqc b hb, hZ a h] at hmem
      obtain ⟨p, hp, hl⟩ := mem_primesAbove.mp hmem
      have hpB : p = Bof b hb := (eq_primeUnder hl).trans (hunder b hb).symm
      rw [hpB, Finset.mem_union, hMs a h] at hp
      have hcB := mem_candidates_of_padding (hBof b hb)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hp
      rcases hp with hS' | (((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩) | ⟨ν, hi⟩) | hi
      · exact not_mem_of_candidate hcB hS'
      · exact ne_of_cell (hc₀ i) hcB (hcAB i).2 hi
      · exact ne_of_cell (hc₁ i) hcB (hcAB i).2 hi
      · exact ne_of_cell (hc₂ i) hcB (hcAB i).2 hi
      · obtain ⟨a', ha'⟩ := (hdat a h ν).2.1
        exact ne_of_cell (mem_candidates_of_padding ha') hcB hAB hi
      · exact ne_of_cell (mem_candidates_of_padding (heA a h)) hcB hAB hi.symm)
    (fun b h => by
      rw [hqc b h, hqN b h]
      exact hnB _ (mem_candidates_of_padding (hBof b h)))
    (le_trans (by exact_mod_cast Finset.card_le_univ R') hα)
    (le_trans (by exact_mod_cast Finset.card_le_univ C) hβc)
  have hexp : (0 : ℝ) ≤ 20 * (n + 1 : ℝ) *
      (1 + (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ)) := by positivity
  have hdisc' : ((absoluteDiscriminant T : ℝ) * A) ^ (20 * (n + 1 : ℝ) *
      (1 + (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ))) ≤
      (Δ * A) ^ (20 * (n + 1 : ℝ) *
        (1 + (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ))) := by
    refine (le_abs_self _).trans ((Real.abs_rpow_le_abs_rpow _ _).trans ?_)
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hexp
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < A)]
    exact mul_le_mul_of_nonneg_right hdisc (by linarith)
  have hkey' : majorant (fun a b => if a ∈ R' ∧ b ∈ C then (((ψ a (φc b) : ℤˣ) : ℤ) : ℂ) else 0)
      (rectangleBound K₀ A B Δ n (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ) /
        ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier)) := by
    refine majorant_mono key ?_
    unfold rectangleBound
    refine div_le_div_of_nonneg_right ?_ (mul_pos hcardα hcardβ).le
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hK₀.le (by linarith)) (by linarith))
    refine add_le_add le_rfl ?_
    exact div_le_div_of_nonneg_right hdisc' (Real.rpow_nonneg (by linarith) _)
  have hF₁ : ∀ a b, (if a ∈ R' ∧ b ∈ C then (((ψ a (φc b) : ℤˣ) : ℤ) : ℂ) else 0) =
      if a ∈ Ra then 0 else F a b := by
    intro a b
    by_cases hRa' : a ∈ Ra
    · have hnR' : a ∉ R' := fun h => ((hR' a).mp h).2 ((hRa a).mp hRa').2
      rw [ite_eq_left hRa', ite_eq_right fun h => hnR' h.1]
    · rw [ite_eq_right hRa']
      by_cases hab : a ∈ R ∧ b ∈ C
      · have hR'a : a ∈ R' := (hR' a).mpr ⟨hab.1, fun h => hRa' ((hRa a).mpr ⟨hab.1, h⟩)⟩
        rw [ite_eq_left ⟨hR'a, hab.2⟩, hFprod,
          prod_restrictedSign_of_all fr spec Zf ((hRC a b).mpr hab) (hBof b hab.2),
          rowSign_castVertex, hψ a hR'a, hφc b hab.2, rowCharacter_apply]
      · have hR'C : ¬ (a ∈ R' ∧ b ∈ C) := fun h => hab ⟨((hR' a).mp h.1).1, h.2⟩
        rw [ite_eq_right hR'C, hFprod,
          prod_restrictedSign_of_not fr spec Zf fun h => hab ((hRC a b).mp h)]
  have hreference : majorant (fun a b => if a ∈ Ra then F a b else 0)
      ((2 ^ fr.k * J : ℝ) / Fintype.card fr.axisA.carrier) := by
    refine majorant_mono (majorant_of_rows Ra (fun a b ha => ite_eq_right ha) fun a b => ?_)
      (div_le_div_of_nonneg_right hRa_card hcardα.le)
    split_ifs
    · exact hF1 a b
    · simp
  refine majorant_congr (majorant_add (majorant_congr hkey' hF₁) hreference) fun a b => ?_
  split_ifs <;> simp

end B0198.Moment.Means
