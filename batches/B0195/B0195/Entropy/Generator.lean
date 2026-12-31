module

public import B0135.PartitionEntropy.CoinducedEquality
public import Mathlib.MeasureTheory.Measure.MeasuredSets

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter
open scoped symmDiff

variable {X : Type*} [MeasurableSpace X]

def codeCylinders (Γ : Type*) [Group Γ] [MulAction Γ X] (α : FinitePartition X) : Set (Set X) :=
  {t | ∃ (K : Finset Γ) (P : Set (K → α.ι)), t = partCode α.cell K ⁻¹' P}

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

theorem univ_mem_codeCylinders (α : FinitePartition X) : Set.univ ∈ codeCylinders Γ α :=
  ⟨∅, Set.univ, Set.preimage_univ.symm⟩

theorem isSetRing_codeCylinders [DecidableEq Γ] (α : FinitePartition X) :
    IsSetRing (codeCylinders Γ α) where
  empty_mem := ⟨∅, ∅, Set.preimage_empty.symm⟩
  union_mem := by
    rintro _ _ ⟨K, P, rfl⟩ ⟨K', P', rfl⟩
    refine ⟨K ∪ K', (fun a => fun k : K => a ⟨k, subset_union_left k.2⟩) ⁻¹' P ∪
      (fun a => fun k : K' => a ⟨k, subset_union_right k.2⟩) ⁻¹' P', ?_⟩
    ext x
    exact Iff.rfl
  sdiff_mem := by
    rintro _ _ ⟨K, P, rfl⟩ ⟨K', P', rfl⟩
    refine ⟨K ∪ K', (fun a => fun k : K => a ⟨k, subset_union_left k.2⟩) ⁻¹' P \
      (fun a => fun k : K' => a ⟨k, subset_union_right k.2⟩) ⁻¹' P', ?_⟩
    ext x
    exact Iff.rfl

theorem exists_partCode_approx (μ : Measure X) [IsProbabilityMeasure μ] (α : FinitePartition X)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom (codeCylinders Γ α))
    (γ : FinitePartition X) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ (K₀ : Finset Γ) (σ : (K₀ → α.ι) → γ.ι),
      (μ {x | γ.cell x ≠ σ (partCode α.cell K₀ x)}).toReal ≤ ϱ := by
  classical
  obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  set ε : ENNReal := ENNReal.ofReal (ϱ / ((Fintype.card γ.ι : ℕ) + 1))
  have hε : 0 < ε := ENNReal.ofReal_pos.2 (by positivity)
  have hgen' : ∀ i : γ.ι, ∃ t ∈ codeCylinders Γ α, μ (t ∆ (γ.cell ⁻¹' {i})) < ε := fun i =>
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (isSetRing_codeCylinders α)
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 (univ_mem_codeCylinders α), by simp⟩
      hgen (γ.measurable i) hε
  choose t ht hts using hgen'
  choose K P hP using ht
  have hK : ∀ i, K i ⊆ univ.biUnion K := fun i => subset_biUnion_of_mem K (mem_univ i)
  let r : (i : γ.ι) → (univ.biUnion K → α.ι) → (K i → α.ι) :=
    fun i u k => u ⟨k, hK i k.2⟩
  have hmem : ∀ i x, x ∈ t i ↔ r i (partCode α.cell (univ.biUnion K) x) ∈ P i := by
    intro i x
    rw [hP i]
    exact Iff.rfl
  let σ : (univ.biUnion K → α.ι) → γ.ι :=
    fun u => if h : ∃ i, r i u ∈ P i then h.choose else γ.cell x₀
  refine ⟨univ.biUnion K, σ, ?_⟩
  have hsub : {x | γ.cell x ≠ σ (partCode α.cell (univ.biUnion K) x)} ⊆
      ⋃ i, t i ∆ (γ.cell ⁻¹' {i}) := by
    intro x hx
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    have hin : ∀ i, x ∈ t i ↔ γ.cell x = i := fun i => by
      have h := hno i
      rw [Set.mem_symmDiff] at h
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
      tauto
    have hex : ∃ i, r i (partCode α.cell (univ.biUnion K) x) ∈ P i :=
      ⟨γ.cell x, (hmem _ x).1 ((hin _).2 rfl)⟩
    have hσ : σ (partCode α.cell (univ.biUnion K) x) = hex.choose := dite_eq_left hex
    exact hx (hσ.trans ((hin _).1 ((hmem _ x).2 hex.choose_spec)).symm).symm
  have hsum : ∑ i, μ (t i ∆ (γ.cell ⁻¹' {i})) ≤ ((Fintype.card γ.ι : ℕ) : ENNReal) * ε :=
    (sum_le_sum fun i _ => (hts i).le).trans (by rw [sum_const, card_univ, nsmul_eq_mul])
  have hcard : ((Fintype.card γ.ι : ℕ) : ENNReal) * ε ≤ ENNReal.ofReal ϱ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact ENNReal.toReal_le_of_le_ofReal hϱ.le ((measure_mono hsub).trans
    ((measure_iUnion_fintype_le _ _).trans (hsum.trans hcard)))

theorem partitionEntropy_eq_of_generator (hact : ∀ g : Γ, Measurable (g • · : X → X))
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : ∀ g : Γ, μ.map (g • ·) = μ)
    (α : FinitePartition X)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom (codeCylinders Γ α)) :
    partitionEntropy (Γ := Γ) V μ =
      relMeasureEntropyOn V (μ.map (partitionName (Γ := Γ) α)) id := by
  refine le_antisymm ?_ ?_
  · unfold partitionEntropy
    refine iSup_le fun γ => ereal_le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨κ, hκ0, -, hκ1, hκη⟩ :=
      exists_small_parameter (Real.log (Nat.card γ.ι)) 1 η one_pos hη
    obtain ⟨K₀, σ, hσ⟩ := exists_partCode_approx (Γ := Γ) μ α hgen γ (half_pos hκ0)
    refine (iInf_le _ (FinitePartition.join γ α)).trans ((iInf_le _ Prod.fst).trans
      ((iInf_le _ rfl).trans ?_))
    rw [relPartitionEntropy_eq_relMeasureEntropyOn hact]
    exact relMeasureEntropyOn_le_add_of_coding hact V μ α α (FinitePartition.join γ α) γ id
      Prod.snd rfl Prod.fst rfl rfl K₀ σ hκ0 hκ1 hκη hσ
  · unfold partitionEntropy
    refine le_trans ?_ (le_iSup _ α)
    refine le_iInf fun β => le_iInf fun fβ => le_iInf fun hβ => ?_
    rw [relPartitionEntropy_eq_relMeasureEntropyOn hact]
    refine ereal_le_of_forall_pos_le_add fun η hη => ?_
    rw [relMeasureEntropyOn_add_eq_iInf]
    refine le_iInf fun W' => le_iInf fun ε' => le_iInf fun hε' => ?_
    obtain ⟨κ, hκ0, -, hκ1, hκη⟩ :=
      exists_small_parameter (Real.log (Nat.card α.ι)) 1 η one_pos hη
    set ϱ : ℝ := min (κ / 2) (ε' / (2 * (W'.card + 1)))
    have hϱ : 0 < ϱ := lt_min (by positivity) (by positivity)
    obtain ⟨E, τ, hτ⟩ := exists_partCode_approx (Γ := Γ) μ α hgen β hϱ
    refine relMeasureEntropyOn_le_add_of_blockCode hact V μ hμ α β α fβ hβ id rfl E τ W'
      (ϱ := ϱ) hε' hκ0 hκ1 hκη hτ (min_le_left _ _) ?_
    have h1 : (W'.card : ℝ) * ϱ ≤ W'.card * (ε' / (2 * (W'.card + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
    have h2 : (W'.card : ℝ) * (ε' / (2 * (W'.card + 1))) ≤ ε' / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

end B0195
