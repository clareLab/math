module

public import B0199.Statements.Main
public import B0199.Theorems.MomentBounds

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

section NewCorank

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

open scoped Classical in
def CyclicRealization.NewCorankMomentsBounded (A : CyclicRealization p F L) : Prop :=
  let n : IntermediateField F L → ℝ := fun B => (A.corank B : ℝ) - A.corank ⊥
  let c : ℝ := constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension))
  let b : ℝ → ℝ := fun X => Real.log (Real.log X)
  let S := A.badPrimes
  let avg : ℝ → (PChar p F L → ℝ) → ℝ := fun H f =>
    (∑ᶠ χ ∈ charSample p L S H, f χ) / ((charSample p L S H).ncard : ℝ)
  ∃ (C : ℝ) (G : ℝ → Set (Set (PrimeIdeal F))),
    (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ X in atTop,
      fieldMass p F L (fun B => A.supportOfField B ∉ G (supportBound p F X)) X * b X ^ M ≤
        C₁) ∧
    (∀ᶠ X in atTop, fieldAverage p F L (fun B => if A.supportOfField B ∈ G (supportBound p F X)
      then (p : ℝ) ^ (n B / ((p - 1) * c)) else 0) X ≤ C) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ᶠ X in atTop,
      fieldMass p F L (fun B => (t : ℝ) * (p - 1) ≤ n B) X ≤ C * (p : ℝ) ^ (-(t : ℝ) / c)) ∧
    (∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ X in atTop, fieldAverage p F L (fun B => n B ^ h) X ≤ C₂) ∧
    (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ H in atTop,
      avg H (fun χ => if supportSet p L S χ ∉ G H then 1 else 0) * b H ^ M ≤ C₁) ∧
    (∀ᶠ H in atTop, avg H (fun χ => if supportSet p L S χ ∈ G H
      then (p : ℝ) ^ (n (fieldOf p L χ) / ((p - 1) * c)) else 0) ≤ C) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ᶠ H in atTop,
      avg H (fun χ => if (t : ℝ) * (p - 1) ≤ n (fieldOf p L χ) then 1 else 0) ≤
        C * (p : ℝ) ^ (-(t : ℝ) / c)) ∧
    ∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ H in atTop, avg H (fun χ => n (fieldOf p L χ) ^ h) ≤ C₂

end NewCorank

theorem finsum_mem_eq_ncard_of {α : Type} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (P : α → Prop) (h1 : ∀ x ∈ s, P x → f x = 1) (h0 : ∀ x ∈ s, ¬ P x → f x = 0) :
    ∑ᶠ x ∈ s, f x = ({x | x ∈ s ∧ P x}.ncard : ℝ) := by
  classical
  rw [← finsum_mem_indicator hs P]
  refine finsum_mem_congr rfl fun x hx => ?_
  by_cases h : P x
  · rw [h1 x hx h, ite_eq_left h]
  · rw [h0 x hx h, ite_eq_right h]

theorem tail_bound {a b c ε s N C : ℝ} (hab : a ≤ b) (hb : b ≤ c * ε * s) (hcs : c * s ≤ N)
    (hC : 1 ≤ C) (hε : 0 < ε) (hN : 0 ≤ N) : a ≤ C * ε * N :=
  calc a ≤ b := hab
    _ ≤ c * ε * s := hb
    _ = ε * (c * s) := by ring
    _ ≤ ε * N := mul_le_mul_of_nonneg_left hcs hε.le
    _ = 1 * (ε * N) := by ring
    _ ≤ C * (ε * N) := mul_le_mul_of_nonneg_right hC (mul_nonneg hε.le hN)
    _ = C * ε * N := by ring

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

theorem eventually_loglog_supportBound : ∀ᶠ X in atTop,
    0 ≤ Real.log (Real.log (supportBound p F X)) ∧
      Real.log (Real.log X) ≤ 2 * Real.log (Real.log (supportBound p F X)) := by
  set d := absoluteDiscriminant F
  have hd1 : 1 ≤ d := one_le_absoluteDiscriminant
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hp1 := sub_one_pos_real (p := p)
  set a : ℝ := 1 / (2 * ((p : ℝ) - 1)) with ha
  have ha0 : 0 < a := by positivity
  set M := max (2 * p * Real.log d) (max (1 / a) (Real.exp (-2 * Real.log a)))
  have hM : 0 < M := lt_max_of_lt_right (lt_max_of_lt_left (by positivity))
  filter_upwards [eventually_ge_atTop (Real.exp M)] with X hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos M) hX
  have hlogX : M ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact hX
  have hdp : 0 < d ^ p := pow_pos (one_pos.trans_le hd1) p
  have hlogsb : Real.log (supportBound p F X) =
      (Real.log X - p * Real.log d) / ((p : ℝ) - 1) := by
    unfold supportBound
    rw [Real.log_rpow (by positivity), Real.log_div hX0.ne' hdp.ne', Real.log_pow]
    ring
  have h1 : 2 * p * Real.log d ≤ Real.log X := le_trans (le_max_left _ _) hlogX
  have h2 : 1 / a ≤ Real.log X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX
  have h3 : Real.exp (-2 * Real.log a) ≤ Real.log X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX
  have hlX : 0 < Real.log X := lt_of_lt_of_le hM hlogX
  have hlow : a * Real.log X ≤ Real.log (supportBound p F X) := by
    rw [hlogsb, ha, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hp1]
    nlinarith
  have hone : 1 ≤ a * Real.log X := by
    rw [div_le_iff₀ ha0] at h2
    linarith
  have hll : Real.log (a * Real.log X) ≤ Real.log (Real.log (supportBound p F X)) :=
    Real.log_le_log (by linarith) hlow
  have hsplit : Real.log (a * Real.log X) = Real.log a + Real.log (Real.log X) :=
    Real.log_mul ha0.ne' hlX.ne'
  have hlla : -2 * Real.log a ≤ Real.log (Real.log X) := by
    rw [Real.le_log_iff_exp_le hlX]
    exact h3
  refine ⟨le_trans (Real.log_nonneg hone) hll, ?_⟩
  linarith

theorem eventually_loglog_nonneg : ∀ᶠ X : ℝ in atTop, 0 ≤ Real.log (Real.log X) := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  exact Real.log_nonneg (by rw [Real.le_log_iff_exp_le hX0]; exact hX)

theorem le_inv_mul_of_mul_le {c s N : ℝ} (hc : 0 < c) (h : c * s ≤ N) : s ≤ c⁻¹ * N := by
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact h

end B0199.Cyclic

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology
open scoped Classical in
theorem boundedNewRankMoments_of_family {p : ℕ} [Fact p.Prime] {F L : Type} [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] {𝒜 : CyclicRealizationClass}
    (hE : MomentHypotheses 𝒜) {A : CyclicRealization p F L}
    (hA : A ∈ 𝒜 p F L) {k : ℕ} {m : Fin k → ℕ}
    (σ : ∀ i, Representation ℚ_[p] Gal(L/F) (SpaceP p (m i)))
    (Z' : ∀ i, Module.End ℚ_[p] (SpaceP p (m i))) (C' : ∀ i, LocalConditionsP p L (σ i) (Z' i))
    (hcore : ∀ i, CoreConclusion p L (σ i) (Z' i) A.badPrimes (C' i)) (hbad : SelmerSparse A)
    (hPT1 : ∀ χ : PChar p F L, χ.1 ≠ 1 → ∀ T : Fin k → ℝ, (∀ i, 0 ≤ T i) →
      (∀ i, IsGeneratingP p L (σ i) (Z' i) A.badPrimes (C' i) χ →
        (p : ℝ) ^ ((selmerRankP p L (σ i) (Z' i) A.badPrimes (C' i) χ : ℝ) / ((p : ℝ) - 1)) ≤
          T i) →
      (p : ℝ) ^ (((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) /
        (((p : ℝ) - 1) * constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)))) ≤
        1 + ∑ i, T i)
    (hPT2 : ∀ h : ℕ, 1 ≤ h → ∀ χ : PChar p F L, χ.1 ≠ 1 → ∀ U : Fin k → ℝ, (∀ i, 0 ≤ U i) →
      (∀ i, IsGeneratingP p L (σ i) (Z' i) A.badPrimes (C' i) χ →
        (1 + (selmerRankP p L (σ i) (Z' i) A.badPrimes (C' i) χ : ℝ)) ^ h ≤ U i) →
      ((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) ^ h ≤ (k : ℝ) ^ h * ∑ i, U i) :
    let n : IntermediateField F L → ℝ := fun B => (A.corank B : ℝ) - A.corank ⊥
    let c : ℝ := constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension))
    let b : ℝ → ℝ := fun X => Real.log (Real.log X)
    let S := A.badPrimes
    let avg : ℝ → (PChar p F L → ℝ) → ℝ := fun H f =>
      (∑ᶠ χ ∈ charSample p L S H, f χ) / ((charSample p L S H).ncard : ℝ)
    ∃ (C : ℝ) (G : ℝ → Set (Set (PrimeIdeal F))),
      (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ X in atTop,
        fieldMass p F L (fun B => A.supportOfField B ∉ G (supportBound p F X)) X * b X ^ M ≤
          C₁) ∧
      (∀ᶠ X in atTop, fieldAverage p F L (fun B => if A.supportOfField B ∈ G (supportBound p F X)
        then (p : ℝ) ^ (n B / ((p - 1) * c)) else 0) X ≤ C) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ᶠ X in atTop,
        fieldMass p F L (fun B => (t : ℝ) * (p - 1) ≤ n B) X ≤ C * (p : ℝ) ^ (-(t : ℝ) / c)) ∧
      (∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ X in atTop, fieldAverage p F L (fun B => n B ^ h) X ≤ C₂) ∧
      (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ H in atTop,
        avg H (fun χ => if supportSet p L S χ ∉ G H then 1 else 0) * b H ^ M ≤ C₁) ∧
      (∀ᶠ H in atTop, avg H (fun χ => if supportSet p L S χ ∈ G H
        then (p : ℝ) ^ (n (fieldOf p L χ) / ((p - 1) * c)) else 0) ≤ C) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ᶠ H in atTop,
        avg H (fun χ => if (t : ℝ) * (p - 1) ≤ n (fieldOf p L χ) then 1 else 0) ≤
          C * (p : ℝ) ^ (-(t : ℝ) / c)) ∧
      ∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ H in atTop, avg H (fun χ => n (fieldOf p L χ) ^ h) ≤ C₂
  := by
  dsimp only
  have hSS := hE.selmerShapiro p F L A hA
  have hfin : ∀ (i : Fin k) H, (charSample p L A.badPrimes H).Finite :=
    fun i => (hcore i).2.1
  have h3 := fun i => (hcore i).2.2.1
  choose Gi Ki hGi1 hGi2 using fun i => (hcore i).2.2.2.1
  obtain ⟨hbfin, hblim⟩ := hbad
  obtain ⟨c₀, hc₀, hev₀⟩ := eventually_scale_le_charSample p F L hE.cyclicFieldCount A.badPrimes
  obtain ⟨c₁, hc₁, hev₁⟩ := eventually_scale_le_cyclicFields p F L hE.cyclicFieldCount
  have hsb : ∀ᶠ X in atTop, 1 < supportBound p F X :=
    (tendsto_supportBound (p := p) (F := F)).eventually (eventually_gt_atTop 1)
  have hpos : ∀ᶠ X in atTop, 0 < ((cyclicFields p F L X).ncard : ℝ) := by
    filter_upwards [hev₁, hsb] with X hX h1
    exact lt_of_lt_of_le (mul_pos hc₁ (scale_pos _ h1)) hX
  let T : Fin k → ℝ → PChar p F L → ℝ := fun i H χ =>
    if supportSet p L A.badPrimes χ ∈ Gi i H ∧ IsGeneratingP p L (σ i) (Z' i)
      A.badPrimes (C' i) χ then (p : ℝ) ^ ((selmerRankP p L (σ i)
        (Z' i) A.badPrimes (C' i) χ : ℝ) / (p - 1)) else 0
  have hT0 : ∀ i H χ, 0 ≤ T i H χ := fun i H χ => by
    simp only [T]
    split_ifs <;> positivity
  let U : ℕ → Fin k → PChar p F L → ℝ := fun h i χ =>
    if IsGeneratingP p L (σ i) (Z' i) A.badPrimes (C' i) χ
    then (1 + (selmerRankP p L (σ i) (Z' i) A.badPrimes
      (C' i) χ : ℝ)) ^ h else 0
  have hU0 : ∀ h i χ, 0 ≤ U h i χ := fun h i χ => by
    simp only [U]
    split_ifs <;> positivity
  let G : ℝ → Set (Set (PrimeIdeal F)) := fun H => {s | ∀ i, s ∈ Gi i H}
  have PT1 : ∀ H (χ : PChar p F L), χ.1 ≠ 1 → supportSet p L A.badPrimes χ ∈ G H →
      (p : ℝ) ^ (((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) / (((p : ℝ) - 1) *
        constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)))) ≤
        1 + ∑ i, T i H χ := fun H χ hχ hG' =>
    hPT1 χ hχ (fun i => T i H χ) (fun i => hT0 i H χ) fun i hgen => by simp [T, hG' i, hgen]
  have PT2 : ∀ h, 1 ≤ h → ∀ χ : PChar p F L, χ.1 ≠ 1 →
      ((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) ^ h ≤
        (k : ℝ) ^ h * ∑ i, U h i χ := fun h hh χ hχ =>
    hPT2 h hh χ hχ (fun i => U h i χ) (fun i => hU0 h i χ) fun i hgen => by simp [U, hgen]
  have hU : ∀ h i, ∀ᶠ H in atTop, (∑ᶠ χ ∈ charSample p L A.badPrimes H, U h i χ) ≤
      scale p F L H := fun h i => by
    filter_upwards [(h3 i h).eventually (gt_mem_nhds one_pos), eventually_gt_atTop 1]
      with H hH h1
    rw [div_lt_iff₀ (scale_pos H h1), one_mul] at hH
    exact hH.le
  have hdisc : ∀ X (B : IntermediateField F L), B ∈ cyclicFields p F L X →
      fieldCharacter p L B ∈ charSample p L A.badPrimes (supportBound p F X) := fun X B hB =>
    discSample_subset A.badPrimes X (fieldCharacter_mem_discSample hB)
  let Kp : Fin k → ℝ := fun i => max (Ki i) 0
  have hKp0 : ∀ i, 0 ≤ Kp i := fun i => le_max_right _ _
  have hS0 : 0 ≤ ∑ i, Kp i * (c₀⁻¹ + c₁⁻¹) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hKp0 i) (by positivity)
  have hC1 : (1 : ℝ) ≤ 1 + ∑ i, Kp i * (c₀⁻¹ + c₁⁻¹) := by linarith
  have hlast : ∀ (N s c' : ℝ), 0 ≤ N → 0 < c' → c' * s ≤ N → (c' = c₀ ∨ c' = c₁) →
      N + ∑ i, Kp i * s ≤ (1 + ∑ i, Kp i * (c₀⁻¹ + c₁⁻¹)) * N := by
    intro N s c' hN hc' hs hc
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    have hsN := le_inv_mul_of_mul_le hc' hs
    have hi : 0 ≤ Kp i := hKp0 i
    have h0 : 0 ≤ c₀⁻¹ := by positivity
    have h1 : 0 ≤ c₁⁻¹ := by positivity
    have hinv : c'⁻¹ ≤ c₀⁻¹ + c₁⁻¹ := by
      rcases hc with h | h <;> rw [h] <;> linarith
    calc Kp i * s ≤ Kp i * (c'⁻¹ * N) := mul_le_mul_of_nonneg_left hsN hi
      _ ≤ Kp i * ((c₀⁻¹ + c₁⁻¹) * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hN) hi
      _ = Kp i * (c₀⁻¹ + c₁⁻¹) * N := by ring
  refine ⟨1 + ∑ i, Kp i * (c₀⁻¹ + c₁⁻¹), G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    choose C1 hC1' using fun i => hGi1 i M
    refine ⟨2 ^ M * ∑ i, max (C1 i) 0 * c₁⁻¹, ?_⟩
    filter_upwards [hev₁, hsb, hpos, (tendsto_supportBound (p := p) (F := F)).eventually
      (eventually_all.mpr hC1'), eventually_loglog_supportBound (p := p) (F := F),
      eventually_loglog_nonneg] with X hX h1 hcard hC hll hb0
    have hcyc := Set.finite_of_ncard_pos (s := cyclicFields p F L X) (by exact_mod_cast hcard)
    have hs := scale_pos (p := p) (F := F) (L := L) _ h1
    have hsub : ({B | B ∈ cyclicFields p F L X ∧
        A.supportOfField B ∉ G (supportBound p F X)}.ncard : ℝ) ≤
        ∑ i, ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
          supportSet p L A.badPrimes χ ∉ Gi i (supportBound p F X)}.ncard : ℝ) := by
      have hU' : (⋃ i, {χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
          supportSet p L A.badPrimes χ ∉ Gi i (supportBound p F X)}).Finite :=
        Set.finite_iUnion fun i => (hfin i _).subset fun χ h => h.1
      calc _ ≤ ((⋃ i, {χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
            supportSet p L A.badPrimes χ ∉ Gi i (supportBound p F X)}).ncard : ℝ) := by
            refine Nat.cast_le.mpr <| Set.ncard_le_ncard_of_injOn (fieldCharacter p L)
              (fun B hB => ?_) ((fieldCharacter_injOn X).mono fun B h => h.1) hU'
            have hng : ¬ ∀ i, supportSet p L A.badPrimes (fieldCharacter p L B) ∈
                Gi i (supportBound p F X) := hB.2
            push Not at hng
            obtain ⟨i, hi⟩ := hng
            exact Set.mem_iUnion.mpr ⟨i, hdisc X B hB.1, hi⟩
        _ ≤ _ := by exact_mod_cast Set.ncard_iUnion_le_of_fintype _
    have hsum0 : 0 ≤ ∑ i, ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
        supportSet p L A.badPrimes χ ∉ Gi i (supportBound p F X)}.ncard : ℝ) :=
      Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    unfold fieldMass
    rw [div_mul_eq_mul_div, div_le_iff₀ hcard]
    calc _ ≤ (∑ i, ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
          supportSet p L A.badPrimes χ ∉ Gi i (supportBound p F X)}.ncard : ℝ)) *
            (2 * Real.log (Real.log (supportBound p F X))) ^ M :=
          mul_le_mul hsub (pow_le_pow_left₀ hb0 hll.2 M) (pow_nonneg hb0 M) hsum0
      _ = 2 ^ M * ∑ i, ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
          supportSet p L A.badPrimes χ ∉ Gi i (supportBound p F X)}.ncard : ℝ) *
            Real.log (Real.log (supportBound p F X)) ^ M := by
          rw [mul_pow, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 ^ M * ∑ i, max (C1 i) 0 * (c₁⁻¹ * ((cyclicFields p F L X).ncard : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
          refine (hC i).trans ?_
          calc C1 i * scale p F L (supportBound p F X)
              ≤ max (C1 i) 0 * scale p F L (supportBound p F X) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_inv_mul_of_mul_le hc₁ hX) (le_max_right _ _)
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  · filter_upwards [hev₁, hsb, hpos, (tendsto_supportBound (p := p) (F := F)).eventually
      (eventually_all.mpr hGi2)] with X hX h1 hcard hK
    have hcyc := Set.finite_of_ncard_pos (s := cyclicFields p F L X) (by exact_mod_cast hcard)
    have hs := scale_pos (p := p) (F := F) (L := L) _ h1
    unfold fieldAverage
    rw [div_le_iff₀ hcard]
    calc _ ≤ ∑ᶠ B ∈ cyclicFields p F L X,
          (1 + ∑ i, T i (supportBound p F X) (fieldCharacter p L B)) := by
          refine finsum_mem_le_of_le hcyc fun B hB => ?_
          obtain ⟨hχ1, hχB⟩ := fieldCharacter_spec hB
          split_ifs with hG'
          · have := PT1 (supportBound p F X) (fieldCharacter p L B) hχ1 hG'
            rw [hχB] at this
            exact this
          · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
              hT0 i (supportBound p F X) (fieldCharacter p L B)
            linarith
      _ = ((cyclicFields p F L X).ncard : ℝ) + ∑ i, ∑ᶠ B ∈ cyclicFields p F L X,
          T i (supportBound p F X) (fieldCharacter p L B) := finsum_mem_one_add_sum hcyc _
      _ ≤ ((cyclicFields p F L X).ncard : ℝ) + ∑ i, Kp i * scale p F L (supportBound p F X) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          refine (finsum_fieldCharacter_le _ (hfin i _) (hdisc X) hcyc
            fun χ _ => hT0 i _ χ).trans ((hK i).trans ?_)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
      _ ≤ _ := hlast _ _ c₁ (Nat.cast_nonneg _) hc₁ hX (Or.inr rfl)
  · intro t ht
    have hε : 0 < (p : ℝ) ^ (-(t : ℝ) /
        (constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    have htp : (0 : ℝ) < (t : ℝ) * ((p : ℝ) - 1) :=
      mul_pos (by exact_mod_cast ht) (sub_one_pos_real (p := p))
    filter_upwards [hev₁, hsb, hpos,
      (hblim.comp (tendsto_supportBound (p := p) (F := F))).eventually
        (gt_mem_nhds (mul_pos hc₁ hε))] with X hX h1 hcard hbad
    change ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧ A.selmerTwist χ ≠ ⊥}.ncard :
      ℝ) / scale p F L (supportBound p F X) < _ at hbad
    have hs := scale_pos (p := p) (F := F) (L := L) _ h1
    rw [div_lt_iff₀ hs] at hbad
    unfold fieldMass
    rw [div_le_iff₀ hcard]
    have hle : ({B | B ∈ cyclicFields p F L X ∧ (t : ℝ) * ((p : ℝ) - 1) ≤
        (A.corank B : ℝ) - A.corank ⊥}.ncard : ℝ) ≤
        ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
          A.selmerTwist χ ≠ ⊥}.ncard : ℝ) := by
      refine Nat.cast_le.mpr <| Set.ncard_le_ncard_of_injOn (fieldCharacter p L) (fun B hB => ?_)
        ((fieldCharacter_injOn X).mono fun B h => h.1) (hbfin _)
      obtain ⟨hχ1, hχB⟩ := fieldCharacter_spec hB.1
      refine ⟨hdisc X B hB.1, selmerTwist_ne_bot_of_newCorank hSS _ hχ1 htp ?_⟩
      rw [hχB]
      exact hB.2
    exact tail_bound hle hbad.le hX hC1 hε (Nat.cast_nonneg _)
  · intro h
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · refine ⟨1, Eventually.of_forall fun X => ?_⟩
      simp only [pow_zero]
      unfold fieldAverage
      by_cases hcyc : (cyclicFields p F L X).Finite
      · rw [finsum_mem_one hcyc]
        exact div_self_le_one _
      · rw [Set.Infinite.ncard hcyc, Nat.cast_zero, div_zero]
        exact zero_le_one
    · refine ⟨(k : ℝ) ^ h * k * c₁⁻¹, ?_⟩
      filter_upwards [hev₁, hsb, hpos, (tendsto_supportBound (p := p) (F := F)).eventually
        (eventually_all.mpr (hU h))] with X hX h1 hcard hUX
      have hcyc := Set.finite_of_ncard_pos (s := cyclicFields p F L X) (by exact_mod_cast hcard)
      have hk : (0 : ℝ) ≤ (k : ℝ) ^ h := by positivity
      unfold fieldAverage
      rw [div_le_iff₀ hcard]
      calc _ ≤ ∑ᶠ B ∈ cyclicFields p F L X,
            (k : ℝ) ^ h * ∑ i, U h i (fieldCharacter p L B) := by
            refine finsum_mem_le_of_le hcyc fun B hB => ?_
            obtain ⟨hχ1, hχB⟩ := fieldCharacter_spec hB
            have := PT2 h hh (fieldCharacter p L B) hχ1
            rw [hχB] at this
            exact this
        _ = (k : ℝ) ^ h * ∑ i, ∑ᶠ B ∈ cyclicFields p F L X,
            U h i (fieldCharacter p L B) := finsum_mem_mul_sum hcyc _ _
        _ ≤ (k : ℝ) ^ h * ∑ _i : Fin k, scale p F L (supportBound p F X) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hk
            exact (finsum_fieldCharacter_le _ (hfin i _) (hdisc X) hcyc
              fun χ _ => hU0 h i χ).trans (hUX i)
        _ = (k : ℝ) ^ h * k * scale p F L (supportBound p F X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ (k : ℝ) ^ h * k * (c₁⁻¹ * ((cyclicFields p F L X).ncard : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_inv_mul_of_mul_le hc₁ hX) (by positivity)
        _ = _ := by ring
  · intro M
    choose C1 hC1' using fun i => hGi1 i M
    refine ⟨∑ i, max (C1 i) 0 * c₀⁻¹, ?_⟩
    filter_upwards [hev₀, eventually_gt_atTop 1, eventually_all.mpr hC1',
      eventually_loglog_nonneg] with H hH h1 hC hb0
    by_cases hf : (charSample p L A.badPrimes H).Finite
    · have hN := hH hf
      have hs := scale_pos (p := p) (F := F) (L := L) H h1
      have hNpos : 0 < ((charSample p L A.badPrimes H).ncard : ℝ) :=
        lt_of_lt_of_le (mul_pos hc₀ hs) hN
      refine (le_of_eq ?_).trans (?_ : ({χ | χ ∈ charSample p L A.badPrimes H ∧
        supportSet p L A.badPrimes χ ∉ G H}.ncard : ℝ) /
          ((charSample p L A.badPrimes H).ncard : ℝ) * Real.log (Real.log H) ^ M ≤ _)
      · congr 2
        exact finsum_mem_eq_ncard_of hf _ _ (fun χ _ h => by rw [ite_eq_left h])
          (fun χ _ h => by rw [ite_eq_right h])
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      have hcount : ({χ | χ ∈ charSample p L A.badPrimes H ∧
          supportSet p L A.badPrimes χ ∉ G H}.ncard : ℝ) ≤
          ∑ i, ({χ | χ ∈ charSample p L A.badPrimes H ∧
            supportSet p L A.badPrimes χ ∉ Gi i H}.ncard : ℝ) := by
        calc _ ≤ ((⋃ i, {χ | χ ∈ charSample p L A.badPrimes H ∧
              supportSet p L A.badPrimes χ ∉ Gi i H}).ncard : ℝ) := by
              refine Nat.cast_le.mpr <| Set.ncard_le_ncard (fun χ hχ => ?_)
                (Set.finite_iUnion fun i => hf.subset fun χ h => h.1)
              have hng : ¬ ∀ i, supportSet p L A.badPrimes χ ∈ Gi i H := hχ.2
              push Not at hng
              obtain ⟨i, hi⟩ := hng
              exact Set.mem_iUnion.mpr ⟨i, hχ.1, hi⟩
          _ ≤ _ := by exact_mod_cast Set.ncard_iUnion_le_of_fintype _
      calc _ ≤ (∑ i, ({χ | χ ∈ charSample p L A.badPrimes H ∧
            supportSet p L A.badPrimes χ ∉ Gi i H}.ncard : ℝ)) * Real.log (Real.log H) ^ M :=
            mul_le_mul_of_nonneg_right hcount (pow_nonneg hb0 M)
        _ = ∑ i, ({χ | χ ∈ charSample p L A.badPrimes H ∧
            supportSet p L A.badPrimes χ ∉ Gi i H}.ncard : ℝ) * Real.log (Real.log H) ^ M :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ i, max (C1 i) 0 * (c₀⁻¹ * ((charSample p L A.badPrimes H).ncard : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => (hC i).trans ?_
            calc C1 i * scale p F L H ≤ max (C1 i) 0 * scale p F L H :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
              _ ≤ _ := mul_le_mul_of_nonneg_left (le_inv_mul_of_mul_le hc₀ hN) (le_max_right _ _)
        _ = _ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero, zero_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (by positivity)
  · filter_upwards [hev₀, eventually_gt_atTop 1, eventually_all.mpr hGi2] with H hH h1 hK
    by_cases hf : (charSample p L A.badPrimes H).Finite
    · have hN := hH hf
      have hs := scale_pos (p := p) (F := F) (L := L) H h1
      have hNpos : 0 < ((charSample p L A.badPrimes H).ncard : ℝ) :=
        lt_of_lt_of_le (mul_pos hc₀ hs) hN
      rw [div_le_iff₀ hNpos]
      calc _ ≤ ∑ᶠ χ ∈ charSample p L A.badPrimes H, (1 + ∑ i, T i H χ) := by
            refine finsum_mem_le_of_le hf fun χ hχ => ?_
            split_ifs with hG'
            · exact PT1 H χ hχ.1 hG'
            · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hT0 i H χ
              linarith
        _ = ((charSample p L A.badPrimes H).ncard : ℝ) +
            ∑ i, ∑ᶠ χ ∈ charSample p L A.badPrimes H, T i H χ := finsum_mem_one_add_sum hf _
        _ ≤ ((charSample p L A.badPrimes H).ncard : ℝ) + ∑ i, Kp i * scale p F L H :=
            add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
              (hK i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le))
        _ ≤ _ := hlast _ _ c₀ (Nat.cast_nonneg _) hc₀ hN (Or.inl rfl)
    · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero]
      linarith
  · intro t ht
    have hε : 0 < (p : ℝ) ^ (-(t : ℝ) /
        (constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    have htp : (0 : ℝ) < (t : ℝ) * ((p : ℝ) - 1) :=
      mul_pos (by exact_mod_cast ht) (sub_one_pos_real (p := p))
    filter_upwards [hev₀, eventually_gt_atTop 1, hblim.eventually (gt_mem_nhds (mul_pos hc₀ hε))]
      with H hH h1 hbad
    by_cases hf : (charSample p L A.badPrimes H).Finite
    · have hN := hH hf
      have hs := scale_pos (p := p) (F := F) (L := L) H h1
      have hNpos : 0 < ((charSample p L A.badPrimes H).ncard : ℝ) :=
        lt_of_lt_of_le (mul_pos hc₀ hs) hN
      rw [div_lt_iff₀ hs] at hbad
      refine (le_of_eq ?_).trans (?_ : ({χ | χ ∈ charSample p L A.badPrimes H ∧
        (t : ℝ) * ((p : ℝ) - 1) ≤ (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥}.ncard : ℝ) /
          ((charSample p L A.badPrimes H).ncard : ℝ) ≤ _)
      · congr 1
        exact finsum_mem_eq_ncard_of hf _ _ (fun χ _ h => by rw [ite_eq_left h])
          (fun χ _ h => by rw [ite_eq_right h])
      rw [div_le_iff₀ hNpos]
      have hle : ({χ | χ ∈ charSample p L A.badPrimes H ∧ (t : ℝ) * ((p : ℝ) - 1) ≤
          (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥}.ncard : ℝ) ≤
          ({χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.ncard : ℝ) := by
        refine Nat.cast_le.mpr <| Set.ncard_le_ncard (fun χ hχ => ⟨hχ.1, ?_⟩) (hbfin H)
        exact selmerTwist_ne_bot_of_newCorank hSS χ hχ.1.1 htp hχ.2
      exact tail_bound hle hbad.le hN hC1 hε (Nat.cast_nonneg _)
    · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero]
      positivity
  · intro h
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · refine ⟨1, Eventually.of_forall fun H => ?_⟩
      simp only [pow_zero]
      by_cases hf : (charSample p L A.badPrimes H).Finite
      · rw [finsum_mem_one hf]
        exact div_self_le_one _
      · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero]
        exact zero_le_one
    · refine ⟨(k : ℝ) ^ h * k * c₀⁻¹, ?_⟩
      filter_upwards [hev₀, eventually_gt_atTop 1, eventually_all.mpr (hU h)] with H hH h1 hUH
      have hk : (0 : ℝ) ≤ (k : ℝ) ^ h := by positivity
      by_cases hf : (charSample p L A.badPrimes H).Finite
      · have hN := hH hf
        have hs := scale_pos (p := p) (F := F) (L := L) H h1
        have hNpos : 0 < ((charSample p L A.badPrimes H).ncard : ℝ) :=
          lt_of_lt_of_le (mul_pos hc₀ hs) hN
        rw [div_le_iff₀ hNpos]
        calc _ ≤ ∑ᶠ χ ∈ charSample p L A.badPrimes H, (k : ℝ) ^ h * ∑ i, U h i χ :=
              finsum_mem_le_of_le hf fun χ hχ => PT2 h hh χ hχ.1
          _ = (k : ℝ) ^ h * ∑ i, ∑ᶠ χ ∈ charSample p L A.badPrimes H, U h i χ :=
              finsum_mem_mul_sum hf _ _
          _ ≤ (k : ℝ) ^ h * ∑ _i : Fin k, scale p F L H :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hUH i) hk
          _ = (k : ℝ) ^ h * k * scale p F L H := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ (k : ℝ) ^ h * k *
              (c₀⁻¹ * ((charSample p L A.badPrimes H).ncard : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_inv_mul_of_mul_le hc₀ hN) (by positivity)
          _ = _ := by ring
      · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero]
        positivity

theorem newCorankMomentsBounded_of_selfDual (hG : Statements.GeneratingClassesOdd) {p : ℕ}
    [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] {𝒜 : CyclicRealizationClass} (hE : MomentHypotheses 𝒜) (hp2 : p ≠ 2)
    {A : CyclicRealization p F L} (hA : A ∈ 𝒜 p F L) (hS : A.SelfDualConstituents) :
    A.NewCorankMomentsBounded := by
  obtain ⟨D⟩ := nonempty_decomposition _
    (isSemisimpleUnder_tensorD A.rep (hE.faltings p F L A hA).1)
  have hSS := hE.selmerShapiro p F L A hA
  have hcore := fun i => part_coreConclusion D i hG hE.toSelmerHypotheses hp2 hA hS
  exact boundedNewRankMoments_of_family hE hA (fun i => partRep A D i) (fun i => partOp A D i)
    (fun i => partConditions A D i) hcore (selmer_bad hG hE.toSelmerHypotheses hp2 hA hS)
    (fun χ hχ T hT0 hT => rpow_newCorank_le D hSS χ hχ (fun i => (hcore i).1 χ) T hT0 hT)
    (fun h hh χ hχ U hU0 hU => pow_newCorank_le D hSS χ hχ (fun i => (hcore i).1 χ) hh U hU0 hU)

end B0199.Cyclic
