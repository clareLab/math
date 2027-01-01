module

public import B0199.Statements.Main
public import B0199.Theorems.Points

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Asymptotics

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

omit [Fact p.Prime] [NumberField F] in
theorem tendsto_scale_atTop : Tendsto (scale p F L) atTop atTop := by
  set e := kappa p F L - 1
  have hhalf : Tendsto (fun H : ℝ => H ^ (1 / 2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hhalf
  rcases le_or_gt 0 e with he | he
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with H hH
    have hH1 : 1 ≤ H := (Real.one_le_exp (by norm_num)).trans hH
    have hlog : 1 ≤ Real.log H := by rwa [Real.le_log_iff_exp_le (by linarith)]
    unfold scale
    calc H ^ (1 / 2 : ℝ) ≤ H ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _ = H * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ H * Real.log H ^ e :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hlog he) (by linarith)
  · have hr : 0 < 1 / (2 * -e) := by
      have : 0 < -e := by linarith
      positivity
    have hlo := (isLittleO_log_rpow_atTop hr).bound one_pos
    filter_upwards [hlo, eventually_ge_atTop (Real.exp 1)] with H hb hH
    have hH1 : 1 ≤ H := (Real.one_le_exp (by norm_num)).trans hH
    have hH0 : 0 < H := by linarith
    have hlog : 1 ≤ Real.log H := by rwa [Real.le_log_iff_exp_le hH0]
    rw [one_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at hb
    have h1 : Real.log H ^ (-e) ≤ H ^ (1 / 2 : ℝ) := by
      calc Real.log H ^ (-e) ≤ (H ^ (1 / (2 * -e))) ^ (-e) :=
            Real.rpow_le_rpow (by linarith) hb (by linarith)
        _ = H ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hH0.le]
            congr 1
            field_simp
            exact div_self he.ne
    have h2 : 0 < Real.log H ^ (-e) := Real.rpow_pos_of_pos (by linarith) _
    unfold scale
    have h3 : Real.log H ^ e = (Real.log H ^ (-e))⁻¹ := by
      rw [Real.rpow_neg (by linarith), inv_inv]
    rw [h3]
    calc H ^ (1 / 2 : ℝ) = H * (H ^ (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul hH0.le]
          nth_rewrite 2 [← Real.rpow_one H]
          rw [← Real.rpow_add hH0]
          norm_num
      _ ≤ H * (Real.log H ^ (-e))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ h2 h1) hH0.le

variable [IsAlgClosure F L]

theorem exists_exceptional_fields {𝒜 : CyclicRealizationClass} {𝒞 : CurveRealizationClass}
    (hE : StabilityHypotheses 𝒜 𝒞) {A : CyclicRealization p F L} (hA : A ∈ 𝒜 p F L) :
    ∃ E : Set (IntermediateField F L), E.Finite ∧ ∀ (X : ℝ) (B : IntermediateField F L),
      B ∈ cyclicFields p F L X → A.selmerTwist (fieldCharacter p L B) = ⊥ → B ∉ E →
        A.pointsOver B = A.pointsOver ⊥ ∧ A.corank B = A.corank ⊥ := by
  have hMW := hE.mordellWeil p F L A hA
  have hRS := hE.rankShapiro p F L A hA
  have hSS := hE.selmerShapiro p F L A hA
  have hTF := hE.torsionFinite p F L A hA
  have hGD := hE.geoDiscrete p F L A hA
  obtain ⟨N, hN0, hNdef⟩ := hE.torsionBoundedDegree p F L A hA
  obtain ⟨R, hRfin, hR⟩ := exists_finite_representatives (hMW ⊥ inferInstance) hTF N hN0
  refine ⟨(fun r => IntermediateField.fixedField (MulAction.stabilizer Gal(L/F) r)) '' R,
    hRfin.image _, fun X B hB hsel hBE => ?_⟩
  obtain ⟨hχ1, hχB⟩ := fieldCharacter_spec hB
  have hfd : FiniteDimensional F B := hB.1
  have hBp : Module.finrank F B = p := hB.2.2.1
  refine ⟨le_antisymm (fun x hx => ?_) (pointsOver_bot_le A B), ?_⟩
  · rw [← hχB] at hx
    have hn := exists_nsmul_mem_bot hMW hRS _ hχ1 hsel x hx
    have hNx := nsmul_mem_bot N hNdef _ hχ1 x hx hn
    obtain ⟨r, hrR, hxr⟩ := hR x hNx
    rw [hχB] at hx
    have hrB : r ∈ A.pointsOver B := by
      have : r = x - (x - r) := by abel
      rw [this]
      exact (A.pointsOver B).sub_mem hx (pointsOver_bot_le A B hxr)
    by_cases hr : r ∈ A.pointsOver ⊥
    · have : x = (x - r) + r := by abel
      rw [this]
      exact (A.pointsOver ⊥).add_mem hxr hr
    · exact absurd ⟨r, hrR, (eq_fixedField_stabilizer hGD r hr hBp hrB).symm⟩ hBE
  · have h := hSS _ hχ1
    rw [hχB, hsel, finrank_bot, add_zero] at h
    exact h

end B0199.Cyclic

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem diophantineStability_of_sparse {p : ℕ} [Fact p.Prime] {F L : Type} [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] {𝒜 : CyclicRealizationClass}
    {𝒞 : CurveRealizationClass} (hE : StabilityHypotheses 𝒜 𝒞) {k : ℕ}
    {A : Fin k → CyclicRealization p F L} (hA : ∀ i, A i ∈ 𝒜 p F L)
    (hbad : ∀ i, SelmerSparse (A i)) :
    Tendsto (fieldMass p F L fun B => ∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
      (A i).corank B = (A i).corank ⊥) atTop (𝓝 1) := by
  choose E hEfin hEgood using fun i => exists_exceptional_fields hE (hA i)
  obtain ⟨c, hc, hev⟩ := eventually_scale_le_cyclicFields p F L hE.cyclicFieldCount
  have hsb : ∀ᶠ X in atTop, 1 < supportBound p F X :=
    (tendsto_supportBound (p := p) (F := F)).eventually (eventually_gt_atTop 1)
  have hpos : ∀ᶠ X in atTop, 0 < ((cyclicFields p F L X).ncard : ℝ) := by
    filter_upwards [hev, hsb] with X hX h1
    exact lt_of_lt_of_le (mul_pos hc (scale_pos _ h1)) hX
  refine tendsto_fieldMass_one _ hpos ?_
  let Bad : Fin k → ℝ → Set (PChar p F L) := fun i H =>
    {χ | χ ∈ charSample p L (A i).badPrimes H ∧ (A i).selmerTwist χ ≠ ⊥}
  have hlim : Tendsto (fun X => c⁻¹ * ∑ i, (((Bad i (supportBound p F X)).ncard : ℝ) /
      scale p F L (supportBound p F X) + ((E i).ncard : ℝ) / scale p F L (supportBound p F X)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun X => ∑ i, (((Bad i (supportBound p F X)).ncard : ℝ) /
        scale p F L (supportBound p F X) + ((E i).ncard : ℝ) /
          scale p F L (supportBound p F X))) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun i _ =>
        ((hbad i).2.comp (tendsto_supportBound (p := p) (F := F))).add
          ((tendsto_const_nhds (x := ((E i).ncard : ℝ))).div_atTop
            ((tendsto_scale_atTop (p := p) (F := F) (L := L)).comp
              (tendsto_supportBound (p := p) (F := F))))
      simpa using this
    simpa using h.const_mul c⁻¹
  refine squeeze_zero' (Eventually.of_forall fun X =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hev, hsb, hpos] with X hX h1 hcard
  have hfinC := Set.finite_of_ncard_pos (s := cyclicFields p F L X) (by exact_mod_cast hcard)
  have hsub : {B | B ∈ cyclicFields p F L X ∧ ¬ ∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
      (A i).corank B = (A i).corank ⊥} ⊆ ⋃ i, ({B | B ∈ cyclicFields p F L X ∧
        (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥} ∪ E i) := by
    intro B ⟨hB, hnot⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hcon
    obtain ⟨h1', h2'⟩ := hEgood i X B hB (hcon.1 hB) hcon.2
    exact hi h1' h2'
  have hfinU : ∀ i, ({B | B ∈ cyclicFields p F L X ∧
      (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥} ∪ E i).Finite := fun i =>
    (hfinC.subset (t := {B | B ∈ cyclicFields p F L X ∧
      (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥}) fun _ h => h.1).union (hEfin i)
  have hsel : ∀ i, (({B | B ∈ cyclicFields p F L X ∧
      (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥}).ncard : ℝ) ≤
        ((Bad i (supportBound p F X)).ncard : ℝ) := by
    intro i
    exact_mod_cast Set.ncard_le_ncard_of_injOn (s := {B | B ∈ cyclicFields p F L X ∧
      (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥}) (t := Bad i (supportBound p F X))
      (fieldCharacter p L)
      (fun B h => ⟨discSample_subset (A i).badPrimes X (fieldCharacter_mem_discSample h.1), h.2⟩)
      ((fieldCharacter_injOn X).mono fun B h => h.1) ((hbad i).1 _)
  have hn : ({B | B ∈ cyclicFields p F L X ∧ ¬ ∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
      (A i).corank B = (A i).corank ⊥}.ncard : ℝ) ≤
      ∑ i, (((Bad i (supportBound p F X)).ncard : ℝ) + ((E i).ncard : ℝ)) := by
    calc _ ≤ ((⋃ i, ({B | B ∈ cyclicFields p F L X ∧
          (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥} ∪ E i)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub (Set.finite_iUnion hfinU)
      _ ≤ ∑ i, (({B | B ∈ cyclicFields p F L X ∧
          (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥} ∪ E i).ncard : ℝ) := by
          exact_mod_cast Set.ncard_iUnion_le_of_fintype _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc (({B | B ∈ cyclicFields p F L X ∧
                (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥} ∪ E i).ncard : ℝ)
              ≤ (({B | B ∈ cyclicFields p F L X ∧
                (A i).selmerTwist (fieldCharacter p L B) ≠ ⊥}).ncard : ℝ) + ((E i).ncard : ℝ) := by
                exact_mod_cast Set.ncard_union_le _ _
            _ ≤ _ := by linarith [hsel i]
  have hscale := scale_pos (p := p) (F := F) (L := L) _ h1
  calc _ ≤ c⁻¹ * (({B | B ∈ cyclicFields p F L X ∧ ¬ ∀ i, (A i).pointsOver B =
          (A i).pointsOver ⊥ ∧ (A i).corank B = (A i).corank ⊥}.ncard : ℝ) /
            scale p F L (supportBound p F X)) :=
        ratio_le_of_lower (Nat.cast_nonneg _) hc hscale hX
    _ ≤ c⁻¹ * ∑ i, (((Bad i (supportBound p F X)).ncard : ℝ) /
        scale p F L (supportBound p F X) +
          ((E i).ncard : ℝ) / scale p F L (supportBound p F X)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
        have he : ∑ i, (((Bad i (supportBound p F X)).ncard : ℝ) /
            scale p F L (supportBound p F X) + ((E i).ncard : ℝ) /
              scale p F L (supportBound p F X)) =
            (∑ i, (((Bad i (supportBound p F X)).ncard : ℝ) + ((E i).ncard : ℝ))) /
              scale p F L (supportBound p F X) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => (add_div _ _ _).symm
        rw [he]
        exact div_le_div_of_nonneg_right hn hscale.le

end B0199.Cyclic
