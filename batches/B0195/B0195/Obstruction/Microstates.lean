module

public import B0195.Obstruction.Events

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter
open scoped Pointwise

theorem ncard_pattern_le {Γ V A : Type*} [Group Γ] [Finite V] [MulAction Γ V] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (m : Measure (Γ → A)) [IsFiniteMeasure m]
    (W : Finset Γ) {ε : ℝ} (hε : 0 ≤ ε) {φ : V → A} (hφ : φ ∈ measureMicrostatesOn V m W ε)
    (P : (W → A) → Prop) :
    ({v | P (restrictPattern W (nameOn φ v))}.ncard : ℝ) ≤
      ((m (restrictPattern W ⁻¹' {a | P a})).toReal + Nat.card (W → A) * ε) * Nat.card V := by
  classical
  have h := abs_frequency_sub_measure_le m W ε hφ (univ.filter P)
  have e1 : {v | restrictPattern W (nameOn φ v) ∈ univ.filter P} =
      {v | P (restrictPattern W (nameOn φ v))} := by
    ext v
    simp
  have e2 : ((univ.filter P : Finset (W → A)) : Set (W → A)) = {a | P a} := by
    ext a
    simp
  rw [e1, e2] at h
  have hc : ((univ.filter P).card : ℝ) * ε ≤ Nat.card (W → A) * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_le_univ _
  rcases Nat.eq_zero_or_pos (Nat.card V) with h0 | h0
  · have : IsEmpty V := by
      rcases Nat.card_eq_zero.1 h0 with h | h
      · exact h
      · exact (not_finite V).elim
    simp [Set.eq_empty_of_isEmpty]
  · have hn : (0 : ℝ) < Nat.card V := by exact_mod_cast h0
    have h2 := (abs_le.1 h).2
    rw [← div_le_iff₀ hn]
    linarith

variable {G : Type*} [Group G] {H : Subgroup G} {Z : Type*} [MulAction H Z] [MeasurableSpace Z]

theorem map_fiber_restrict_apply (μ : Measure Z) [IsProbabilityMeasure μ] {L : Type} [Fintype L]
    [DecidableEq L]
    (p : Z → L) (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ})) (W : Finset G)
    (P : (W → (liftPartition (H := H) (fiberPartition p hp)).ι) → Prop) :
    (coinducedSpaceMeasure H μ).map (partitionName (Γ := G) (liftPartition (fiberPartition p hp)))
      (restrictPattern W ⁻¹' {a | P a}) =
      coinducedSpaceMeasure H μ {y | P (fun w => p (y.1 w))} := by
  rw [map_partitionName_apply measurable_coinducedSpace_smul]
  congr 1
  ext y
  exact Iff.of_eq (congrArg P (funext fun w => partitionName_liftPartition _ y w))

omit [Group G] in
theorem natCard_fun_le_of_subset {A : Type*} [Fintype A] [Nonempty A] {W₀ W : Finset G}
    (h : W₀ ⊆ W) : Nat.card (W₀ → A) ≤ Nat.card (W → A) := by
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard]
  refine Nat.pow_le_pow_right Nat.card_pos ?_
  exact card_le_card h

theorem smul_eq_smul_of_mem_sup {N : Subgroup G} [N.Normal] {g : G} (hg : g ∈ H ⊔ N) :
    ∃ h' : H, ∀ v : G ⧸ N, g • v = h' • v := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  refine ⟨⟨y, hy⟩, fun v => ?_⟩
  induction v using QuotientGroup.induction_on with
  | H a =>
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
      smul_eq_mul, QuotientGroup.eq, ← hyz]
    have := ‹N.Normal›.conj_mem z⁻¹ (inv_mem hz) a⁻¹
    convert this using 1
    group

def fiberValue {L : Type} [Fintype L] [DecidableEq L] (p : Z → L)
    (hp : ∀ ℓ, MeasurableSet (p ⁻¹' {ℓ})) :
    (liftPartition (H := H) (fiberPartition p hp)).ι → L :=
  fun x => x

end B0195
