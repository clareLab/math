module

public import B0108.Cocycle.Finite
public import B0108.Info.Countable
public import B0039.Sofic.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory Filter

namespace B0108

open B0039

def CocycleReductionPossiblyEmpty : Prop :=
  ∀ {Γ Λ Ω : Type} [Group Γ] [Group Λ] [Countable Λ] [MeasurableSpace Λ]
    [DiscreteMeasurableSpace Λ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
    HadamardFixedPointProperty Γ → ∀ (Y : HadamardSpace) [TopologicalSpace.SeparableSpace Y]
    (ρ : Λ →* (Y ≃ᵢ Y)), MetricallyProper ρ → ∀ [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [MulAction Γ Ω] [MeasurableConstSMul Γ Ω]
    [ErgodicSMul Γ Ω μ] (α : Γ → Ω → Λ), (∀ g, Measurable (α g)) →
    (∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) →
    ∃ (h : Ω → Λ) (L : Subgroup Λ), Measurable h ∧ (L : Set Λ).Finite ∧
      ∀ g, ∀ᵐ x ∂μ, (h (g • x))⁻¹ * α g x * h x ∈ L

def CocycleEntropyBoundSignedHS : Prop :=
  NoHadamardExpanders →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Γ : Type) [Group Γ] (S : Finset Γ), (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure (S : Set Γ) = ⊤ → HadamardFixedPointProperty Γ →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (Λ Ω : Type) [Group Λ] [Countable Λ] [MeasurableSpace Λ]
        [DiscreteMeasurableSpace Λ] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [MulAction Γ Ω] [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]
        (α : Γ → Ω → Λ), IsSofic Λ → (∀ g, Measurable (α g)) →
        (∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) →
        ∀ HS : ℝ, (∑ s ∈ S, lawEntropy μ (α s)) = ENNReal.ofReal (HS * S.card) →
        (∀ g, lawEntropy μ (α g) ≤
            ENNReal.ofReal (K * (1 + 4 * A ^ 2 * (3 + Real.logb 2 S.card + HS)))) ∧
        (ErgodicSMul Γ Ω μ → ∃ (h : Ω → Λ) (L : Subgroup Λ), Measurable h ∧ (L : Set Λ).Finite ∧
          (∀ g, ∀ᵐ x ∂μ, (h (g • x))⁻¹ * α g x * h x ∈ L) ∧
          lawEntropy μ h ≤ ENNReal.ofReal (K * (1 + 4 * A ^ 2 * (3 + Real.logb 2 S.card + HS))) ∧
          Real.logb 2 (Nat.card L) ≤ K * (1 + 4 * A ^ 2 * (3 + Real.logb 2 S.card + HS)))

noncomputable section

theorem smulInvariantMeasure_dirac_punit (Γ : Type*) [Monoid Γ] :
    SMulInvariantMeasure Γ PUnit (Measure.dirac PUnit.unit) :=
  ⟨fun c s _ => by
    have e : (fun x : PUnit => c • x) = id := funext fun x => Subsingleton.elim _ _
    rw [e, Set.preimage_id]⟩

theorem ergodicSMul_dirac_punit (Γ : Type*) [Monoid Γ] :
    ErgodicSMul Γ PUnit (Measure.dirac PUnit.unit) :=
  { toSMulInvariantMeasure := smulInvariantMeasure_dirac_punit Γ
    aeconst_of_forall_preimage_smul_ae_eq := fun _ _ => EventuallyConst.of_subsingleton_left }

theorem finite_of_cocycleReductionPossiblyEmpty (hR : CocycleReductionPossiblyEmpty) (Γ : Type)
    [Group Γ] (S : Finset Γ) (hS : Subgroup.closure (S : Set Γ) = ⊤)
    (hFP : HadamardFixedPointProperty Γ) : Finite Γ := by
  have : Countable Γ := countable_of_closure_finset S hS
  let : MeasurableSpace Γ := ⊤
  have : CompleteSpace Empty := ⟨fun {f} hf => (hf.1.ne (Filter.empty_mem_iff_bot.1
    (Filter.mem_of_superset Filter.univ_mem fun x => x.elim))).elim⟩
  have : IsHadamard Empty := ⟨fun x => x.elim⟩
  let Y : HadamardSpace := ⟨Empty⟩
  have : Countable Y := inferInstanceAs (Countable Empty)
  have : TopologicalSpace.SeparableSpace Y :=
    TopologicalSpace.Countable.to_separableSpace (α := Y)
  let ρ : Γ →* (Y ≃ᵢ Y) := 1
  have hρ : MetricallyProper ρ := fun x => x.elim
  have : MeasurableConstSMul Γ PUnit := ⟨fun _ => measurable_const⟩
  have := ergodicSMul_dirac_punit Γ
  obtain ⟨h, L, -, hL, hmem⟩ := hR (Λ := Γ) S hS hFP Y ρ hρ (Measure.dirac PUnit.unit)
    (fun g _ => g) (fun g => measurable_const) fun g₁ g₂ => Eventually.of_forall fun x => rfl
  have key : ∀ g : Γ, (h PUnit.unit)⁻¹ * g * h PUnit.unit ∈ L := by
    intro g
    have h1 := (ae_dirac_iff (MeasurableSpace.measurableSet_top)).1 (hmem g)
    rwa [show g • PUnit.unit = PUnit.unit from Subsingleton.elim _ _] at h1
  have := hL.to_subtype
  exact Finite.of_injective (fun g => (⟨_, key g⟩ : (L : Set Γ))) fun a b hab => by
    simpa using congrArg Subtype.val hab

theorem cocycleReductionPossiblyEmpty_of_finite (hC : Statements.CocycleReduction)
    (hF : ∀ (Γ : Type) [Group Γ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
      HadamardFixedPointProperty Γ → Finite Γ) : CocycleReductionPossiblyEmpty := by
  intro Γ Λ Ω _ _ _ _ _ S hS hFP Y _ ρ hρ _ μ _ _ _ _ α hα hc
  by_cases hY : Nonempty Y
  · obtain ⟨h, L, -, hh, hL, -, hmem⟩ := hC S hS hFP Y ρ hρ μ α hα hc
    exact ⟨h, L, hh, hL, hmem⟩
  · have := hF Γ S hS hFP
    exact exists_transfer_of_finite α hα hc

section Uniform

variable (G : Type*) [Group G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [Group G] in
theorem uniform_singleton (x : G) :
    ((Fintype.card G : ENNReal)⁻¹ • (Measure.count : Measure G)) {x} =
      (Fintype.card G : ENNReal)⁻¹ := by
  rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

omit [DiscreteMeasurableSpace G] in
theorem isProbabilityMeasure_uniform :
    IsProbabilityMeasure ((Fintype.card G : ENNReal)⁻¹ • (Measure.count : Measure G)) := ⟨by
  rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, smul_eq_mul,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)⟩

theorem smulInvariantMeasure_uniform :
    SMulInvariantMeasure G G ((Fintype.card G : ENNReal)⁻¹ • (Measure.count : Measure G)) :=
  ⟨fun c s _ => by
    rw [smul_apply, smul_apply, Measure.count_apply MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete,
      Set.encard_preimage_of_bijective (f := fun x => c • x) (MulAction.toPerm c).bijective]⟩

end Uniform

theorem injective_cocycle_single {G : Type*} [Group G] [DecidableEq G] {σ : G} (hσ : σ ≠ 1) :
    Function.Injective fun x : G => Multiplicative.ofAdd (Pi.single (σ * x) 1 : G → ZMod 3) *
      (Multiplicative.ofAdd (Pi.single x 1 : G → ZMod 3))⁻¹ := by
  intro x y hxy
  by_contra hne
  have hσx : x ≠ σ * x := fun h => hσ (mul_eq_right.1 h.symm)
  have h1 := congrArg (fun v : Multiplicative (G → ZMod 3) => Multiplicative.toAdd v x) hxy
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply, Pi.single_apply,
    ite_eq_right hσx, ite_eq_right hne, ite_true] at h1
  revert h1
  split_ifs <;> decide

theorem ofReal_logb_card_le_lawEntropy {Ω Λ : Type*} [Fintype Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} (hμ : ∀ x, μ {x} = (Fintype.card Ω : ENNReal)⁻¹) {U : Ω → Λ}
    (hU : Function.Injective U) :
    ENNReal.ofReal (Real.logb 2 (Fintype.card Ω)) ≤ lawEntropy μ U := by
  classical
  have hpre : ∀ x, U ⁻¹' {U x} = {x} := fun x =>
    Set.ext fun y => ⟨fun hy => hU hy, fun hy => by rw [Set.mem_singleton_iff.1 hy]; exact rfl⟩
  unfold lawEntropy
  refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.univ.image U))
  rw [Finset.sum_image fun x _ y _ h => hU h]
  simp only [hpre, hμ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [h0]
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hpos
  rw [Real.negMulLog, Real.log_inv, Real.logb]
  have h1 : (Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  calc Real.log (Fintype.card Ω) / Real.log 2
      = ((Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ)⁻¹) *
          (Real.log (Fintype.card Ω) / Real.log 2) := by rw [h1, one_mul]
    _ = _ := by ring

theorem not_noHadamardExpanders_of_cocycleEntropyBoundSignedHS (hCE : CocycleEntropyBoundSignedHS) :
    ¬ NoHadamardExpanders := by
  intro hH
  classical
  obtain ⟨K, hK, hall⟩ := hCE hH
  set N : ℕ := ⌈K⌉₊ + 1 with hN
  set n : ℕ := 2 ^ N with hn
  have : NeZero n := ⟨pow_ne_zero _ two_ne_zero⟩
  have : Fact (1 < n) := ⟨Nat.one_lt_two_pow (Nat.succ_ne_zero _)⟩
  let σ : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
  let S : Finset (Multiplicative (ZMod n)) := {σ, σ⁻¹}
  have hsymm : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (inv_inv _)
  have hσS : σ ∈ S := by simp [S]
  have hgen : Subgroup.closure (S : Set (Multiplicative (ZMod n))) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun x => ?_
    have hσ : σ ∈ Subgroup.closure (S : Set (Multiplicative (ZMod n))) :=
      Subgroup.subset_closure hσS
    have e : x = σ ^ (Multiplicative.toAdd x).val := by
      apply Multiplicative.toAdd.injective
      show Multiplicative.toAdd x =
        Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val)
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [e]
    exact Subgroup.pow_mem _ hσ _
  have : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  obtain ⟨A, hA0, hA⟩ := hall (Multiplicative (ZMod n)) S hsymm hgen
    (hadamardFixedPointProperty_of_finite _)
  have hσ1 : σ ≠ 1 := fun h => one_ne_zero (ofAdd_eq_one.1 h)
  rcases hA0.eq_or_lt with hA0 | hApos
  · let : MeasurableSpace (Multiplicative (ZMod n)) := ⊤
    let : MeasurableSpace (Multiplicative (Multiplicative (ZMod n) → ZMod 3)) := ⊤
    let _ : Fintype (Multiplicative (ZMod n)) := Fintype.ofFinite _
    have : Finite (Multiplicative (Multiplicative (ZMod n) → ZMod 3)) :=
      Finite.of_equiv _ Multiplicative.ofAdd
    let _ : Fintype (Multiplicative (Multiplicative (ZMod n) → ZMod 3)) := Fintype.ofFinite _
    have := isProbabilityMeasure_uniform (Multiplicative (ZMod n))
    have := smulInvariantMeasure_uniform (Multiplicative (ZMod n))
    have : MeasurableConstSMul (Multiplicative (ZMod n)) (Multiplicative (ZMod n)) :=
      ⟨fun _ => Measurable.of_discrete⟩
    have hcard : (Fintype.card (Multiplicative (ZMod n)) : ℝ) = n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_zmod]
    let α : Multiplicative (ZMod n) → Multiplicative (ZMod n) →
        Multiplicative (Multiplicative (ZMod n) → ZMod 3) := fun g x =>
      Multiplicative.ofAdd (Pi.single (g • x) 1) * (Multiplicative.ofAdd (Pi.single x 1))⁻¹
    have hαm : ∀ g, Measurable (α g) := fun g => Measurable.of_discrete
    have hcoc : ∀ g₁ g₂, ∀ᵐ x ∂((Fintype.card (Multiplicative (ZMod n)) : ENNReal)⁻¹ •
        (Measure.count : Measure (Multiplicative (ZMod n)))),
        α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x :=
      fun g₁ g₂ => Eventually.of_forall fun x => by
        simp only [α, mul_smul, mul_assoc, inv_mul_cancel_left]
    have hsof : IsSofic (Multiplicative (Multiplicative (ZMod n) → ZMod 3)) :=
      isSofic_of_residuallyFinite _
    set μ : Measure (Multiplicative (ZMod n)) :=
      (Fintype.card (Multiplicative (ZMod n)) : ENNReal)⁻¹ • Measure.count with hμ
    have hfin : ∀ s, lawEntropy μ (α s) ≠ ⊤ := fun s => by
      rw [lawEntropy, tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
    set E : ENNReal := ∑ s ∈ S, lawEntropy μ (α s) with hE
    have hEt : E ≠ ⊤ := ENNReal.sum_ne_top.2 fun s _ => hfin s
    have hS0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨σ, hσS⟩).ne'
    have hHS : E = ENNReal.ofReal (E.toReal / S.card * S.card) := by
      rw [div_mul_cancel₀ _ hS0, ENNReal.ofReal_toReal hEt]
    have key := (hA _ _ μ α hsof hαm hcoc (E.toReal / S.card) hHS).1 σ
    have hb : K * (1 + 4 * A ^ 2 * (3 + Real.logb 2 S.card + E.toReal / S.card)) = K := by
      rw [← hA0]
      ring
    rw [hb] at key
    have hinj : Function.Injective (α σ) := injective_cocycle_single hσ1
    have hlow := ofReal_logb_card_le_lawEntropy (uniform_singleton _) hinj
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (hlow.trans key)
    rw [hcard, hn, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one, hN] at h2
    have h3 : K ≤ ⌈K⌉₊ := Nat.le_ceil K
    push_cast at h2
    linarith
  · have : MeasurableConstSMul (Multiplicative (ZMod n)) PUnit := ⟨fun _ => measurable_const⟩
    have := smulInvariantMeasure_dirac_punit (Multiplicative (ZMod n))
    have hsof : IsSofic PUnit := isSofic_of_residuallyFinite PUnit
    let α : Multiplicative (ZMod n) → PUnit → PUnit := fun _ _ => 1
    have hent : ∀ s, lawEntropy (Measure.dirac PUnit.unit) (α s) = 0 := fun s => by
      rw [lawEntropy, tsum_fintype, Fintype.sum_unique]
      have e : α s ⁻¹' {default} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
      rw [e, measure_univ, ENNReal.toReal_one, Real.negMulLog_one, zero_div, ENNReal.ofReal_zero]
    have hl : 0 ≤ Real.logb 2 S.card :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast Finset.card_pos.2 ⟨σ, hσS⟩)
    set HS : ℝ := -(4 + Real.logb 2 S.card + 1 / (4 * A ^ 2)) with hHSdef
    have hq : 4 * A ^ 2 * (1 / (4 * A ^ 2)) = 1 := mul_one_div_cancel (by positivity)
    have hHS0 : HS < 0 := by
      have : 0 < 1 / (4 * A ^ 2) := by positivity
      linarith
    have hHS : ∑ s ∈ S, lawEntropy (Measure.dirac PUnit.unit) (α s) =
        ENNReal.ofReal (HS * S.card) := by
      rw [Finset.sum_eq_zero fun s _ => hent s, ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hHS0.le (Nat.cast_nonneg _))]
    have := ergodicSMul_dirac_punit (Multiplicative (ZMod n))
    obtain ⟨h, L, -, hL, -, -, hlog⟩ := (hA PUnit PUnit (Measure.dirac PUnit.unit) α hsof
      (fun _ => measurable_const) (fun _ _ => Eventually.of_forall fun _ => rfl) HS hHS).2
        inferInstance
    have e : K * (1 + 4 * A ^ 2 * (3 + Real.logb 2 S.card + HS)) = -(4 * K * A ^ 2) := by
      rw [hHSdef]
      linear_combination (-K) * hq
    rw [e] at hlog
    have : Finite L := hL.to_subtype
    have h0 : 0 ≤ Real.logb 2 (Nat.card L) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.card_pos)
    have h4 : 0 < 4 * K * A ^ 2 := by positivity
    linarith

theorem cocycleEntropyBoundSignedHS_of_not_noHadamardExpanders (h : ¬ NoHadamardExpanders) :
    CocycleEntropyBoundSignedHS := fun hH => absurd hH h

end

end B0108
