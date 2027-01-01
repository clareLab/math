module

public import B0207.Averaging.Equivariant
public import B0207.Block.Primal
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

abbrev BlockSum (I J : Type*) [Fintype I] [Fintype J] (κ : J → ℕ) (δ : J → ℝ) : Type _ :=
  PiLp 2 fun β : I × J => BlockSpace (κ β.2) (δ β.2)

abbrev PairSum (I J : Type*) [Fintype I] [Fintype J] (κ : J → ℕ) : Type _ :=
  PiLp 2 fun β : I × J => WithLp 2 (BlockHilbert (κ β.2) × ℝ)

abbrev BlockLift (I J : Type*) (κ : J → ℕ) : Type _ :=
  ∀ β : I × J, BlockHilbert (κ β.2) × WeightedPoints

section FiniteLevel

variable {I J : Type*} [Fintype I] [Fintype J] {κ : J → ℕ}

def liftValue (δ : J → ℝ) (L : BlockLift I J κ) : BlockSum I J κ δ :=
  WithLp.toLp 2 fun β => toBlockSpace (κ β.2) (δ β.2)
    ((L β).1 + (δ β.2)⁻¹ • blockSynthesis (κ β.2) (L β).2)

def liftPair (L : BlockLift I J κ) : PairSum I J κ :=
  WithLp.toLp 2 fun β => WithLp.toLp 2 ((L β).1, listLOneNorm (L β).2)

def liftAdd (L L' : BlockLift I J κ) : BlockLift I J κ :=
  fun β => ((L β).1 + (L' β).1, (L β).2 ++ (L' β).2)

def liftSmul (c : ℝ) (L : BlockLift I J κ) : BlockLift I J κ :=
  fun β => (c • (L β).1, smulPoints c (L β).2)

def liftPermute (π : I ≃ I) (L : BlockLift I J κ) : BlockLift I J κ :=
  fun β => L (π β.1, β.2)

theorem liftValue_liftAdd (δ : J → ℝ) (L L' : BlockLift I J κ) :
    liftValue δ (liftAdd L L') = liftValue δ L + liftValue δ L' := by
  refine PiLp.ext fun β => ?_
  simp only [liftValue, liftAdd, PiLp.add_apply, PiLp.toLp_apply, blockSynthesis_append,
    smul_add, ← map_add]
  congr 1
  abel

theorem liftPair_liftAdd (L L' : BlockLift I J κ) :
    liftPair (liftAdd L L') = liftPair L + liftPair L' := by
  refine PiLp.ext fun β => ?_
  simp only [liftPair, liftAdd, PiLp.add_apply, PiLp.toLp_apply, listLOneNorm_append]
  rfl

theorem liftValue_liftSmul (δ : J → ℝ) (c : ℝ) (L : BlockLift I J κ) :
    liftValue δ (liftSmul c L) = c • liftValue δ L := by
  refine PiLp.ext fun β => ?_
  simp only [liftValue, liftSmul, PiLp.smul_apply, PiLp.toLp_apply, blockSynthesis_smulPoints,
    ← map_smul, smul_add, smul_comm c (δ β.2)⁻¹]

theorem liftPair_liftSmul {c : ℝ} (hc : 0 ≤ c) (L : BlockLift I J κ) :
    liftPair (liftSmul c L) = c • liftPair L := by
  refine PiLp.ext fun β => ?_
  simp only [liftPair, liftSmul, PiLp.smul_apply, PiLp.toLp_apply, listLOneNorm_smulPoints,
    abs_of_nonneg hc]
  rfl

theorem liftValue_liftPermute (δ : J → ℝ) (π : I ≃ I) (L : BlockLift I J κ) :
    liftValue δ (liftPermute π L) =
      permuteRows (Z := fun j => BlockSpace (κ j) (δ j)) π (liftValue δ L) := rfl

theorem liftPair_liftPermute (π : I ≃ I) (L : BlockLift I J κ) :
    liftPair (liftPermute π L) =
      permuteRows (Z := fun j => WithLp 2 (BlockHilbert (κ j) × ℝ)) π (liftPair L) := rfl

theorem norm_liftPair_apply_sq (L : BlockLift I J κ) (β : I × J) :
    ‖liftPair L β‖ ^ 2 = ‖(L β).1‖ ^ 2 + listLOneNorm (L β).2 ^ 2 := by
  simp only [liftPair, PiLp.toLp_apply]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

theorem norm_liftValue_le (δ : J → ℝ) (L : BlockLift I J κ) :
    ‖liftValue δ L‖ ≤ ‖liftPair L‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [norm_liftPair_apply_sq]
  simp only [liftValue, PiLp.toLp_apply, norm_toBlockSpace]
  have h := blockNorm_le_decompositionCost (D := δ β.2) (L β).1 (L β).2
  have h0 := blockNorm_nonneg (κ β.2) (δ β.2)
    ((L β).1 + (δ β.2)⁻¹ • blockSynthesis (κ β.2) (L β).2)
  have := pow_le_pow_left₀ h0 h 2
  rwa [decompositionCost, Real.sq_sqrt (by positivity)] at this

theorem exists_liftValue_eq (δ : J → ℝ) (y : BlockSum I J κ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : BlockLift I J κ, liftValue δ L = y ∧ ‖liftPair L‖ ^ 2 ≤ ‖y‖ ^ 2 + ε := by
  classical
  set N : ℝ := (Fintype.card (I × J) : ℝ)
  set e : ℝ := min 1 (ε / ((N + 1) * (2 * ‖y‖ + 1)))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e * ((N + 1) * (2 * ‖y‖ + 1)) ≤ ε := by
    have := min_le_right 1 (ε / ((N + 1) * (2 * ‖y‖ + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  choose h w hhw hcost using fun β : I × J =>
    exists_decomposition_blockNorm_lt (D := δ β.2) ((toBlockSpace (κ β.2) (δ β.2)).symm (y β)) he
  refine ⟨fun β => (h β, w β), ?_, ?_⟩
  · refine PiLp.ext fun β => ?_
    simp only [liftValue, PiLp.toLp_apply]
    rw [← hhw β, LinearEquiv.apply_symm_apply]
  · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hb : ∀ β, ‖liftPair (κ := κ) (fun β => (h β, w β)) β‖ ^ 2 ≤
        ‖y β‖ ^ 2 + e * (2 * ‖y‖ + 1) := by
      intro β
      rw [norm_liftPair_apply_sq]
      have hc := hcost β
      have hyβ : blockNorm (κ β.2) (δ β.2) ((toBlockSpace (κ β.2) (δ β.2)).symm (y β)) =
          ‖y β‖ := rfl
      rw [hyβ] at hc
      have hyle : ‖y β‖ ≤ ‖y‖ := PiLp.norm_apply_le y β
      have hc0 : 0 ≤ decompositionCost (h β) (w β) := Real.sqrt_nonneg _
      have hsq : decompositionCost (h β) (w β) ^ 2 = ‖h β‖ ^ 2 + listLOneNorm (w β) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have : decompositionCost (h β) (w β) ^ 2 ≤ (‖y β‖ + e) ^ 2 :=
        pow_le_pow_left₀ hc0 hc.le 2
      have hyn := norm_nonneg (y β)
      nlinarith
    calc ∑ β, ‖liftPair (κ := κ) (fun β => (h β, w β)) β‖ ^ 2 ≤
        ∑ β, (‖y β‖ ^ 2 + e * (2 * ‖y‖ + 1)) := Finset.sum_le_sum fun β _ => hb β
      _ = ∑ β, ‖y β‖ ^ 2 + N * (e * (2 * ‖y‖ + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ β, ‖y β‖ ^ 2 + ε := by
          have : N * (e * (2 * ‖y‖ + 1)) ≤ e * ((N + 1) * (2 * ‖y‖ + 1)) := by
            have : 0 ≤ e * (2 * ‖y‖ + 1) := by positivity
            nlinarith
          linarith

theorem norm_liftPair_sub_sq_le (δ : J → ℝ) (L L' : BlockLift I J κ) :
    ‖liftPair L - liftPair L'‖ ^ 2 ≤ 2 * ‖liftPair L‖ ^ 2 + 2 * ‖liftPair L'‖ ^ 2 -
      ‖liftValue δ L + liftValue δ L'‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ (liftPair L) (liftPair L')
  have hle : ‖liftValue δ L + liftValue δ L'‖ ≤ ‖liftPair L + liftPair L'‖ := by
    rw [← liftValue_liftAdd, ← liftPair_liftAdd]
    exact norm_liftValue_le δ _
  have := pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith

end FiniteLevel

section UltraLevel

variable {J : ℕ → Type} [∀ m, Fintype (J m)] (κ : ∀ m, J m → ℕ) (δ : ∀ m, J m → ℝ)

abbrev BlockUltra : Type :=
  Ultraproduct (fun m => BlockSum (foelnerSet m) (J m) (κ m) (δ m)) hyperfilterNat

abbrev PairUltra : Type :=
  Ultraproduct (fun m => PairSum (foelnerSet m) (J m) (κ m)) hyperfilterNat

abbrev LiftSequence : Type := ∀ m, BlockLift (foelnerSet m) (J m) (κ m)

variable {κ}

abbrev IsBoundedLiftSequence (Ls : LiftSequence κ) : Prop :=
  IsBoundedSequence fun m => liftPair (Ls m)

theorem IsBoundedLiftSequence.liftValue {Ls : LiftSequence κ} (hb : IsBoundedLiftSequence Ls) :
    IsBoundedSequence fun m => liftValue (δ m) (Ls m) := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun m => (norm_liftValue_le _ _).trans (hB m)⟩

theorem IsBoundedLiftSequence.add {Ls Ls' : LiftSequence κ} (hb : IsBoundedLiftSequence Ls)
    (hb' : IsBoundedLiftSequence Ls') :
    IsBoundedLiftSequence fun m => liftAdd (Ls m) (Ls' m) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨B', hB'⟩ := hb'
  exact ⟨B + B', fun m => by
    show ‖liftPair (liftAdd (Ls m) (Ls' m))‖ ≤ B + B'
    rw [liftPair_liftAdd]
    exact (norm_add_le _ _).trans (add_le_add (hB m) (hB' m))⟩

theorem IsBoundedLiftSequence.smul {Ls : LiftSequence κ} (hb : IsBoundedLiftSequence Ls) {c : ℝ}
    (hc : 0 ≤ c) : IsBoundedLiftSequence fun m => liftSmul c (Ls m) := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨c * B, fun m => by
    show ‖liftPair (liftSmul c (Ls m))‖ ≤ c * B
    rw [liftPair_liftSmul hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hB m) hc⟩

theorem IsBoundedLiftSequence.permute {Ls : LiftSequence κ} (hb : IsBoundedLiftSequence Ls)
    (π : ∀ m, foelnerSet m ≃ foelnerSet m) :
    IsBoundedLiftSequence fun m => liftPermute (π m) (Ls m) := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun m => by
    show ‖liftPair (liftPermute (π m) (Ls m))‖ ≤ B
    rw [liftPair_liftPermute, LinearIsometry.norm_map]; exact hB m⟩

def liftSequenceValue (Ls : LiftSequence κ) (hb : IsBoundedLiftSequence Ls) : BlockUltra κ δ :=
  ultraOf (fun m => liftValue (δ m) (Ls m)) (hb.liftValue δ)

def liftSequencePair (Ls : LiftSequence κ) (hb : IsBoundedLiftSequence Ls) : PairUltra κ :=
  ultraOf (fun m => liftPair (Ls m)) hb

theorem liftSequenceValue_add (Ls Ls' : LiftSequence κ) (hb : IsBoundedLiftSequence Ls)
    (hb' : IsBoundedLiftSequence Ls') :
    liftSequenceValue δ (fun m => liftAdd (Ls m) (Ls' m)) (hb.add hb') =
      liftSequenceValue δ Ls hb + liftSequenceValue δ Ls' hb' := by
  rw [liftSequenceValue, liftSequenceValue, liftSequenceValue, ← ultraOf_add]
  exact ultraOf_congr _ _ (funext fun m => liftValue_liftAdd _ _ _)

theorem liftSequencePair_add (Ls Ls' : LiftSequence κ) (hb : IsBoundedLiftSequence Ls)
    (hb' : IsBoundedLiftSequence Ls') :
    liftSequencePair (fun m => liftAdd (Ls m) (Ls' m)) (hb.add hb') =
      liftSequencePair Ls hb + liftSequencePair Ls' hb' := by
  rw [liftSequencePair, liftSequencePair, liftSequencePair, ← ultraOf_add]
  exact ultraOf_congr _ _ (funext fun m => liftPair_liftAdd _ _)

theorem liftSequenceValue_smul (Ls : LiftSequence κ) (hb : IsBoundedLiftSequence Ls) {c : ℝ}
    (hc : 0 ≤ c) :
    liftSequenceValue δ (fun m => liftSmul c (Ls m)) (hb.smul hc) =
      c • liftSequenceValue δ Ls hb := by
  rw [liftSequenceValue, liftSequenceValue, ← ultraOf_smul]
  exact ultraOf_congr _ _ (funext fun m => liftValue_liftSmul _ _ _)

theorem liftSequencePair_smul (Ls : LiftSequence κ) (hb : IsBoundedLiftSequence Ls) {c : ℝ}
    (hc : 0 ≤ c) :
    liftSequencePair (fun m => liftSmul c (Ls m)) (hb.smul hc) = c • liftSequencePair Ls hb := by
  rw [liftSequencePair, liftSequencePair, ← ultraOf_smul]
  exact ultraOf_congr _ _ (funext fun m => liftPair_liftSmul hc _)

theorem norm_liftSequenceValue_le (Ls : LiftSequence κ) (hb : IsBoundedLiftSequence Ls) :
    ‖liftSequenceValue δ Ls hb‖ ≤ ‖liftSequencePair Ls hb‖ :=
  le_of_tendsto_of_tendsto' (tendsto_norm_ultraOf _ _) (tendsto_norm_ultraOf _ _)
    fun _ => norm_liftValue_le _ _

def minimalLifts (y : BlockUltra κ δ) : LiftSequence κ :=
  fun m => (exists_liftValue_eq (δ m) (representative y m)
    (Nat.one_div_pos_of_nat (n := m))).choose

theorem liftValue_minimalLifts (y : BlockUltra κ δ) (m : ℕ) :
    liftValue (δ m) (minimalLifts δ y m) = representative y m :=
  (exists_liftValue_eq (δ m) (representative y m) (Nat.one_div_pos_of_nat (n := m))).choose_spec.1

theorem norm_liftPair_minimalLifts_sq (y : BlockUltra κ δ) (m : ℕ) :
    ‖liftPair (minimalLifts δ y m)‖ ^ 2 ≤ ‖representative y m‖ ^ 2 + 1 / ((m : ℝ) + 1) :=
  (exists_liftValue_eq (δ m) (representative y m) (Nat.one_div_pos_of_nat (n := m))).choose_spec.2

theorem isBoundedLiftSequence_minimalLifts (y : BlockUltra κ δ) :
    IsBoundedLiftSequence (minimalLifts δ y) := by
  obtain ⟨B, hB⟩ := isBoundedSequence_representative y
  refine ⟨B + 1, fun m => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 := norm_liftPair_minimalLifts_sq δ y m
  have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hB m) 2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  nlinarith

def minimalPair (y : BlockUltra κ δ) : PairUltra κ :=
  liftSequencePair (minimalLifts δ y) (isBoundedLiftSequence_minimalLifts δ y)

theorem liftSequenceValue_minimalLifts (y : BlockUltra κ δ) :
    liftSequenceValue δ (minimalLifts δ y) (isBoundedLiftSequence_minimalLifts δ y) = y := by
  conv_rhs => rw [← ultraOf_representative y]
  exact ultraOf_congr _ _ (funext fun m => liftValue_minimalLifts δ y m)

theorem tendsto_norm_liftPair_minimalLifts (y : BlockUltra κ δ) :
    Tendsto (fun m => ‖liftPair (minimalLifts δ y m)‖) (hyperfilterNat : Filter ℕ) (𝓝 ‖y‖) := by
  have hrep := tendsto_norm_ultraOf _ (isBoundedSequence_representative y)
  rw [ultraOf_representative] at hrep
  have hsmall : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) (hyperfilterNat : Filter ℕ) (𝓝 0) :=
    tendsto_hyperfilterNat tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : Tendsto (fun m => Real.sqrt (‖representative y m‖ ^ 2 + 1 / ((m : ℝ) + 1)))
      (hyperfilterNat : Filter ℕ) (𝓝 ‖y‖) := by
    have := ((hrep.pow 2).add hsmall).sqrt
    rwa [add_zero, Real.sqrt_sq (norm_nonneg _)] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hrep hup (fun m => ?_) fun m => ?_
  · have := norm_liftValue_le (δ m) (minimalLifts δ y m)
    rwa [liftValue_minimalLifts] at this
  · exact Real.le_sqrt_of_sq_le (norm_liftPair_minimalLifts_sq δ y m)

theorem norm_minimalPair (y : BlockUltra κ δ) : ‖minimalPair δ y‖ = ‖y‖ :=
  tendsto_nhds_unique (tendsto_norm_ultraOf _ (isBoundedLiftSequence_minimalLifts δ y))
    (tendsto_norm_liftPair_minimalLifts δ y)

theorem norm_sub_minimalPair_sq_le (Ls : LiftSequence κ) (hb : IsBoundedLiftSequence Ls) :
    ‖liftSequencePair Ls hb - minimalPair δ (liftSequenceValue δ Ls hb)‖ ^ 2 ≤
      2 * (‖liftSequencePair Ls hb‖ ^ 2 - ‖liftSequenceValue δ Ls hb‖ ^ 2) := by
  obtain ⟨y, hy⟩ : ∃ y, liftSequenceValue δ Ls hb = y := ⟨_, rfl⟩
  rw [hy]
  have hb' := isBoundedLiftSequence_minimalLifts δ y
  have t1 := tendsto_norm_ultraOf _ (IsBoundedSequence.sub hb hb')
  rw [ultraOf_sub _ _ hb hb'] at t1
  have t2 := tendsto_norm_ultraOf _ hb
  have t3 := tendsto_norm_liftPair_minimalLifts δ y
  have t4 := tendsto_norm_ultraOf _ ((hb.liftValue δ).add (hb'.liftValue δ))
  rw [ultraOf_add _ _ (hb.liftValue δ) (hb'.liftValue δ)] at t4
  change Tendsto _ _ (𝓝 ‖liftSequenceValue δ Ls hb +
    liftSequenceValue δ (minimalLifts δ y) hb'‖) at t4
  rw [liftSequenceValue_minimalLifts, hy, ← two_smul ℝ y, norm_smul, Real.norm_two] at t4
  have hlim := le_of_tendsto_of_tendsto' (t1.pow 2)
    ((((t2.pow 2).const_mul 2).add ((t3.pow 2).const_mul 2)).sub (t4.pow 2))
    fun m => norm_liftPair_sub_sq_le (δ m) (Ls m) (minimalLifts δ y m)
  change ‖liftSequencePair Ls hb - minimalPair δ y‖ ^ 2 ≤
    2 * ‖liftSequencePair Ls hb‖ ^ 2 + 2 * ‖y‖ ^ 2 - (2 * ‖y‖) ^ 2 at hlim
  change ‖liftSequencePair Ls hb - minimalPair δ y‖ ^ 2 ≤ _
  linarith

theorem liftSequencePair_eq_minimalPair (Ls : LiftSequence κ) (hb : IsBoundedLiftSequence Ls)
    (h : ‖liftSequencePair Ls hb‖ ≤ ‖liftSequenceValue δ Ls hb‖) :
    liftSequencePair Ls hb = minimalPair δ (liftSequenceValue δ Ls hb) := by
  have h1 := norm_sub_minimalPair_sq_le δ Ls hb
  have h2 := norm_liftSequenceValue_le δ Ls hb
  have h3 : ‖liftSequencePair Ls hb‖ = ‖liftSequenceValue δ Ls hb‖ := le_antisymm h h2
  rw [h3, sub_self, mul_zero] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h1 (sq_nonneg _))))

theorem minimalPair_add {y y' : BlockUltra κ δ} (h : ‖y + y'‖ = ‖y‖ + ‖y'‖) :
    minimalPair δ (y + y') = minimalPair δ y + minimalPair δ y' := by
  have hb := (isBoundedLiftSequence_minimalLifts δ y).add (isBoundedLiftSequence_minimalLifts δ y')
  have hv := liftSequenceValue_add δ _ _ (isBoundedLiftSequence_minimalLifts δ y)
    (isBoundedLiftSequence_minimalLifts δ y')
  rw [liftSequenceValue_minimalLifts, liftSequenceValue_minimalLifts] at hv
  have hp := liftSequencePair_add _ _ (isBoundedLiftSequence_minimalLifts δ y)
    (isBoundedLiftSequence_minimalLifts δ y')
  have hle : ‖liftSequencePair _ hb‖ ≤ ‖liftSequenceValue δ _ hb‖ := by
    rw [hp, hv, h]
    calc _ ≤ ‖minimalPair δ y‖ + ‖minimalPair δ y'‖ := norm_add_le _ _
      _ = _ := by rw [norm_minimalPair, norm_minimalPair]
  rw [← hv, ← liftSequencePair_eq_minimalPair δ _ hb hle, hp]
  rfl

theorem minimalPair_smul {c : ℝ} (hc : 0 < c) (y : BlockUltra κ δ) :
    minimalPair δ (c • y) = c • minimalPair δ y := by
  have hb := (isBoundedLiftSequence_minimalLifts δ y).smul hc.le
  have hv := liftSequenceValue_smul δ _ (isBoundedLiftSequence_minimalLifts δ y) hc.le
  rw [liftSequenceValue_minimalLifts] at hv
  have hp := liftSequencePair_smul _ (isBoundedLiftSequence_minimalLifts δ y) hc.le
  have hle : ‖liftSequencePair _ hb‖ ≤ ‖liftSequenceValue δ _ hb‖ := by
    rw [hp, hv, norm_smul, norm_smul]
    exact le_of_eq (by rw [← norm_minimalPair δ y]; rfl)
  rw [← hv, ← liftSequencePair_eq_minimalPair δ _ hb hle, hp]
  rfl

def pairTransport (κ : ∀ m, J m → ℕ) (σ : Similarity) : PairUltra κ → PairUltra κ :=
  ultraMap fun m => permuteRows (Z := fun j => WithLp 2 (BlockHilbert (κ m j) × ℝ))
    (AveragingData.permutation m σ)

theorem minimalPair_transport (σ : Similarity) (y : BlockUltra κ δ) :
    minimalPair δ (AveragingData.transport (fun m j => BlockSpace (κ m j) (δ m j)) σ y) =
      pairTransport κ σ (minimalPair δ y) := by
  have hb0 := isBoundedLiftSequence_minimalLifts δ y
  have hb := hb0.permute fun m => AveragingData.permutation m σ
  have hv : liftSequenceValue δ _ hb =
      AveragingData.transport (fun m j => BlockSpace (κ m j) (δ m j)) σ y := by
    conv_rhs => rw [← liftSequenceValue_minimalLifts δ y]
    rw [AveragingData.transport, liftSequenceValue, liftSequenceValue, ultraMap_ultraOf]
    rfl
  have hp : liftSequencePair _ hb = pairTransport κ σ (minimalPair δ y) := by
    rw [minimalPair, pairTransport, liftSequencePair, liftSequencePair, ultraMap_ultraOf]
    rfl
  have hle : ‖liftSequencePair _ hb‖ ≤ ‖liftSequenceValue δ _ hb‖ := by
    rw [hp, hv, pairTransport, norm_ultraMap, AveragingData.transport, norm_ultraMap,
      norm_minimalPair]
  rw [← hv, ← liftSequencePair_eq_minimalPair δ _ hb hle, hp]

theorem norm_minimalPair_sub_le (y y' : BlockUltra κ δ) :
    ‖minimalPair δ y' - minimalPair δ y‖ ≤
      Real.sqrt (2 * ((‖y‖ + ‖y' - y‖) ^ 2 - ‖y'‖ ^ 2)) + ‖y' - y‖ := by
  have hb1 := isBoundedLiftSequence_minimalLifts δ y
  have hb2 := isBoundedLiftSequence_minimalLifts δ (y' - y)
  have hb := hb1.add hb2
  have hv := liftSequenceValue_add δ _ _ hb1 hb2
  rw [liftSequenceValue_minimalLifts, liftSequenceValue_minimalLifts, add_sub_cancel] at hv
  have hp := liftSequencePair_add _ _ hb1 hb2
  have hK := norm_sub_minimalPair_sq_le δ _ hb
  rw [hv, hp] at hK
  change ‖minimalPair δ y + minimalPair δ (y' - y) - minimalPair δ y'‖ ^ 2 ≤
    2 * (‖minimalPair δ y + minimalPair δ (y' - y)‖ ^ 2 - ‖y'‖ ^ 2) at hK
  have hnp : ‖minimalPair δ y + minimalPair δ (y' - y)‖ ≤ ‖y‖ + ‖y' - y‖ := by
    rw [← norm_minimalPair δ y, ← norm_minimalPair δ (y' - y)]
    exact norm_add_le _ _
  have hK' : ‖minimalPair δ y + minimalPair δ (y' - y) - minimalPair δ y'‖ ≤
      Real.sqrt (2 * ((‖y‖ + ‖y' - y‖) ^ 2 - ‖y'‖ ^ 2)) := by
    refine Real.le_sqrt_of_sq_le (hK.trans ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) hnp 2
    linarith
  calc ‖minimalPair δ y' - minimalPair δ y‖ =
      ‖(minimalPair δ y' - (minimalPair δ y + minimalPair δ (y' - y))) +
        minimalPair δ (y' - y)‖ := by congr 1; abel
    _ ≤ ‖minimalPair δ y' - (minimalPair δ y + minimalPair δ (y' - y))‖ +
        ‖minimalPair δ (y' - y)‖ := norm_add_le _ _
    _ ≤ _ := by
        rw [norm_sub_rev, norm_minimalPair]
        exact add_le_add hK' le_rfl

theorem continuous_minimalPair : Continuous (minimalPair (κ := κ) δ) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y' : BlockUltra κ δ =>
      Real.sqrt (2 * ((‖y‖ + ‖y' - y‖) ^ 2 - ‖y'‖ ^ 2)) + ‖y' - y‖ := by fun_prop
  have h0 := hc.tendsto y
  simp only [sub_self, norm_zero, add_zero, mul_zero, Real.sqrt_zero] at h0
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y' => norm_minimalPair_sub_le δ y y') h0

end UltraLevel

end

end B0207
