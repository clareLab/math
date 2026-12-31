module

public import B0195.Equivariance
public import B0135.PartitionEntropy.Refinement
public import B0135.PartitionEntropy.PartitionVersusMicrostates
public import B0135.PartitionEntropy.CoinducedSpace

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter
open scoped Pointwise

theorem infinitePi_two {ι X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measure.infinitePi (fun _ : ι => μ) {x | x i ∈ A ∧ x j ∈ B} = μ A * μ B := by
  classical
  have e : {x : ι → X | x i ∈ A ∧ x j ∈ B} =
      Set.pi (({i, j} : Finset ι) : Set ι) (fun k => if k = i then A else B) := by
    ext x
    simp [hij.symm]
  rw [e, Measure.infinitePi_pi, Finset.prod_pair hij]
  · simp [hij.symm]
  · intro k _
    split_ifs
    · exact hA
    · exact hB

theorem infinitePi_forall {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (t : ι → Set X) (ht : ∀ i, MeasurableSet (t i)) :
    Measure.infinitePi (fun _ : ι => μ) {x | ∀ i, x i ∈ t i} = ∏ i, μ (t i) := by
  have e : {x : ι → X | ∀ i, x i ∈ t i} = Set.pi ((univ : Finset ι) : Set ι) t := by
    ext x
    simp
  rw [e, Measure.infinitePi_pi]
  exact fun i _ => ht i

variable {G : Type*} [Group G] {H : Subgroup G} {Z : Type*} [MulAction H Z] [MeasurableSpace Z]

theorem coinducedSpaceMeasure_apply (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (E : Set (CoinducedSpace H Z)) :
    coinducedSpaceMeasure H μ E =
      Measure.infinitePi (fun _ : G ⧸ H => μ) {x | coinducedSpaceMk x ∈ E} := by
  rw [coinducedSpaceMeasure_eq_map hact, MeasurableEquiv.map_apply]
  rfl

omit [MeasurableSpace Z] in
theorem coinducedSpaceMk_apply (x : G ⧸ H → Z) (g : G) :
    (coinducedSpaceMk x).1 g = (cosetOffset H g)⁻¹ • x (g : G ⧸ H) :=
  rfl

omit [MeasurableSpace Z] in
theorem coinducedSpace_apply_mem (y : CoinducedSpace H Z) (s : H) :
    y.1 s = s⁻¹ • y.1 1 := by
  have := y.2 1 s
  rwa [one_mul] at this

def fiberPartition {L : Type} [Fintype L] [DecidableEq L] (p : Z → L)
    (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ})) : FinitePartition Z where
  ι := L
  cell := p
  measurable := hp

theorem measure_coinduced_eq_smul_le (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] {L : Type*} [Fintype L] [MulAction H L]
    (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ})) (hpe : ∀ (h : H) (z : Z), p (h • z) = h • p z)
    {g : G} (hg : g ∉ H) (h' : H) :
    (coinducedSpaceMeasure H μ {y | p (y.1 g) = h' • p (y.1 1)}).toReal ≤
      ∑ a, (μ (p ⁻¹' {a})).toReal ^ 2 := by
  classical
  set σ : L → L := fun a => (cosetOffset H g * h' * (cosetOffset H 1)⁻¹) • a
  have hσ : Function.Bijective σ := (MulAction.bijective _)
  have hne : ((g : G) : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := by
    intro h
    exact hg (by simpa using QuotientGroup.eq.1 h.symm)
  have e : {x : G ⧸ H → Z | coinducedSpaceMk x ∈ {y : CoinducedSpace H Z |
      p (y.1 g) = h' • p (y.1 1)}} = ⋃ a ∈ (univ : Finset L),
        {x | x ((1 : G) : G ⧸ H) ∈ p ⁻¹' {a} ∧ x ((g : G) : G ⧸ H) ∈ p ⁻¹' {σ a}} := by
    ext x
    simp only [Set.mem_ofPred_eq, coinducedSpaceMk_apply, hpe, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_singleton_iff, mem_univ, exists_true_left, exists_eq_left', σ]
    rw [inv_smul_eq_iff, mul_smul, mul_smul]
  rw [coinducedSpaceMeasure_apply hact, e, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
    have hterm : ∀ a, (Measure.infinitePi (fun _ : G ⧸ H => μ)
        {x | x ((1 : G) : G ⧸ H) ∈ p ⁻¹' {a} ∧ x ((g : G) : G ⧸ H) ∈ p ⁻¹' {σ a}}).toReal =
        (μ (p ⁻¹' {a})).toReal * (μ (p ⁻¹' {σ a})).toReal := by
      intro a
      rw [infinitePi_two μ hne.symm (hp a) (hp (σ a)), ENNReal.toReal_mul]
    simp_rw [hterm]
    have hsq : ∑ a, (μ (p ⁻¹' {σ a})).toReal ^ 2 = ∑ a, (μ (p ⁻¹' {a})).toReal ^ 2 :=
      Function.Bijective.sum_comp hσ (fun a => (μ (p ⁻¹' {a})).toReal ^ 2)
    have : ∀ a, (μ (p ⁻¹' {a})).toReal * (μ (p ⁻¹' {σ a})).toReal ≤
        ((μ (p ⁻¹' {a})).toReal ^ 2 + (μ (p ⁻¹' {σ a})).toReal ^ 2) / 2 := by
      intro a
      nlinarith [sq_nonneg ((μ (p ⁻¹' {a})).toReal - (μ (p ⁻¹' {σ a})).toReal)]
    calc ∑ a, (μ (p ⁻¹' {a})).toReal * (μ (p ⁻¹' {σ a})).toReal
        ≤ ∑ a, ((μ (p ⁻¹' {a})).toReal ^ 2 + (μ (p ⁻¹' {σ a})).toReal ^ 2) / 2 :=
          Finset.sum_le_sum fun a _ => this a
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hsq]; ring
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun x hx hx' => hab ?_
    have h1 := hx.1
    have h2 := hx'.1
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    rw [← h1, ← h2]
  · intro a _
    exact (measurable_pi_apply ((1 : G) : G ⧸ H) (hp a)).inter
      (measurable_pi_apply (X := fun _ : G ⧸ H => Z) ((g : G) : G ⧸ H) (hp (σ a)))

theorem measure_coinduced_forall_eq (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] [Fintype (G ⧸ H)] {L : Type*} (p : Z → L)
    (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ})) (r : G ⧸ H → L) :
    coinducedSpaceMeasure H μ {y | ∀ C : G ⧸ H, p (y.1 C.out) = r C} =
      ∏ C, μ (p ⁻¹' {r C}) := by
  have e : {x : G ⧸ H → Z | coinducedSpaceMk x ∈
      {y : CoinducedSpace H Z | ∀ C : G ⧸ H, p (y.1 C.out) = r C}} =
      {x | ∀ C, x C ∈ p ⁻¹' {r C}} := by
    ext x
    simp only [Set.mem_ofPred_eq, coinducedSpaceMk_apply, cosetOffset_out, inv_one, one_smul,
      QuotientGroup.out_eq', Set.mem_preimage, Set.mem_singleton_iff]
  rw [coinducedSpaceMeasure_apply hact, e, infinitePi_forall μ _ fun C => hp (r C)]

theorem partitionEntropy_coinduced_eq_bot (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (c : ℕ → Subgroup G)
    (hc : ∀ j, (c j).FiniteIndex) (ζ : FinitePartition Z) (W : Finset G) {ε : ℝ} (hε : 0 < ε)
    (hempty : ∀ᶠ j in atTop, measureMicrostatesOn (G ⧸ c j)
      ((coinducedSpaceMeasure H μ).map (partitionName (Γ := G) (liftPartition ζ))) W ε = ∅) :
    partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) = ⊥ := by
  classical
  have := isProbabilityMeasure_coinducedSpaceMeasure hact μ
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc j
    infer_instance
  rw [partitionEntropy, iSup_eq_bot]
  intro ξ
  refine le_bot_iff.1 ((iInf_le _ (FinitePartition.join ξ (liftPartition ζ))).trans
    ((iInf_le _ Prod.fst).trans ((iInf_le _ rfl).trans ?_)))
  rw [relPartitionEntropy_eq_relMeasureEntropyOn measurable_coinducedSpace_smul]
  set K : ℝ := (Nat.card (W → (FinitePartition.join ξ (liftPartition ζ)).ι) : ℝ)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  refine (iInf_le _ W).trans ((iInf_le _ (ε / (2 * (K + 1)))).trans
    ((iInf_le _ (by positivity)).trans ?_))
  refine le_of_eq ((limsup_congr ?_).trans (limsup_const (⊥ : EReal)))
  filter_upwards [hempty] with j hj
  have := hfin j
  convert logCard_zero_div (Nat.card (G ⧸ c j)) Nat.card_pos.ne' using 3
  rw [Set.ncard_eq_zero, Set.image_eq_empty]
  refine Set.eq_empty_of_forall_notMem fun ψ hψ => ?_
  have hmem := mem_measureMicrostatesOn_comp (Γ := G) measurable_coinducedSpace_smul
    (coinducedSpaceMeasure H μ) (liftPartition ζ) (FinitePartition.join ξ (liftPartition ζ))
    Prod.snd rfl (subset_refl W) (ε := ε / (2 * (K + 1))) (ε' := ε) (by positivity) (by
      rw [Fintype.card_eq_nat_card, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith) hψ
  rw [hj] at hmem
  exact hmem

end B0195
