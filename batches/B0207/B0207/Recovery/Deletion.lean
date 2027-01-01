module

public import B0207.Recovery.Functionals

@[expose] public section

namespace B0207

noncomputable section

open scoped RealInnerProductSpace

theorem IsNormingFunctional.abs_div_le_one {K : ℕ} {D : ℝ} {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (x : ℝ × ℝ × ℝ) (j : Fin 2) :
    |⟪a, blockVector K x j⟫ / D| ≤ 1 := by
  have h := ha x
  have hs : (⟪a, blockVector K x j⟫ / D) ^ 2 ≤ ∑ i : Fin 2, (⟪a, blockVector K x i⟫ / D) ^ 2 :=
    Finset.single_le_sum (f := fun i => (⟪a, blockVector K x i⟫ / D) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg ‖a‖]

variable {ι : Type*} [Fintype ι] (κ : ι → ℕ) (δ : ι → ℝ)

theorem exists_truncated_functionals (W : ι → WeightedPoints) {t e : ι → ℝ}
    (ht : ∀ β, 0 ≤ t β) {C M ε : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hε : 0 < ε)
    (hW : ∀ β, listLOneNorm (W β) ≤ C * t β + |e β|) :
    ∃ a : ∀ β, BlockHilbert (κ β), (∀ β, ‖a β‖ ≤ M) ∧
      (∀ β x j, |⟪a β, blockVector (κ β) x j⟫ / δ β| ≤ M) ∧
      yNorm κ δ W - ε - C / M - Real.sqrt (∑ β, e β ^ 2) ≤
        ∑ β, t β * ⟪a β, synthesisVector κ δ W β⟫ := by
  classical
  obtain ⟨a, s, hs0, hs1, ha, hsum⟩ := exists_norming_family κ δ W hε
  have hkeep : ∀ β, s β ≤ M * t β ∧ 0 < t β → s β / t β ≤ M := fun β hk =>
    (div_le_iff₀ hk.2).mpr (by linarith [hk.1])
  refine ⟨fun β => if s β ≤ M * t β ∧ 0 < t β then (s β / t β) • a β else 0,
    fun β => ?_, fun β x j => ?_, ?_⟩
  · by_cases hk : s β ≤ M * t β ∧ 0 < t β
    · beta_reduce
      rw [ite_eq_left hk, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hs0 β) (ht β))]
      calc s β / t β * ‖a β‖ ≤ M * 1 :=
            mul_le_mul (hkeep β hk) (ha β).norm_le_one (norm_nonneg _) hM.le
        _ = M := mul_one M
    · beta_reduce
      rw [ite_eq_right hk, norm_zero]
      exact hM.le
  · by_cases hk : s β ≤ M * t β ∧ 0 < t β
    · beta_reduce
      rw [ite_eq_left hk, inner_smul_left, conj_trivial, mul_div_assoc, abs_mul,
        abs_of_nonneg (div_nonneg (hs0 β) (ht β))]
      calc s β / t β * |⟪a β, blockVector (κ β) x j⟫ / δ β| ≤ M * 1 :=
            mul_le_mul (hkeep β hk) ((ha β).abs_div_le_one x j) (abs_nonneg _) hM.le
        _ = M := mul_one M
    · beta_reduce
      rw [ite_eq_right hk, inner_zero_left, zero_div, abs_zero]
      exact hM.le
  · have hterm : ∀ β, s β * ⟪a β, synthesisVector κ δ W β⟫ ≤
        t β * ⟪(if s β ≤ M * t β ∧ 0 < t β then (s β / t β) • a β else 0),
          synthesisVector κ δ W β⟫ + (C / M * s β ^ 2 + s β * |e β|) := by
      intro β
      have hu : |⟪a β, synthesisVector κ δ W β⟫| ≤ listLOneNorm (W β) :=
        abs_inner_synthesis_le (ha β) (W β)
      have hx : 0 ≤ C / M * s β ^ 2 + s β * |e β| := by
        have := hs0 β
        positivity
      by_cases hk : s β ≤ M * t β ∧ 0 < t β
      · rw [ite_eq_left hk, inner_smul_left, conj_trivial, ← mul_assoc,
          mul_div_cancel₀ _ hk.2.ne']
        linarith
      · rw [ite_eq_right hk, inner_zero_left, mul_zero, zero_add]
        have htle : t β ≤ s β / M := by
          rw [le_div_iff₀ hM]
          by_cases h0 : 0 < t β
          · have : ¬ s β ≤ M * t β := fun h => hk ⟨h, h0⟩
            push Not at this
            linarith
          · have : t β = 0 := le_antisymm (not_lt.mp h0) (ht β)
            rw [this, zero_mul]
            exact hs0 β
        have h1 : s β * ⟪a β, synthesisVector κ δ W β⟫ ≤ s β * listLOneNorm (W β) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (hs0 β)
        have h2 : listLOneNorm (W β) ≤ C * (s β / M) + |e β| := by
          have := mul_le_mul_of_nonneg_left htle hC
          linarith [hW β]
        have h3 : s β * listLOneNorm (W β) ≤ s β * (C * (s β / M) + |e β|) :=
          mul_le_mul_of_nonneg_left h2 (hs0 β)
        have h4 : s β * (C * (s β / M) + |e β|) = C / M * s β ^ 2 + s β * |e β| := by ring
        linarith
    have hsum2 := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => hterm β
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum2
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ s fun β => |e β|
    simp only [sq_abs] at hcs
    have hsq : Real.sqrt (∑ β, s β ^ 2) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hs1
    have he0 : 0 ≤ Real.sqrt (∑ β, e β ^ 2) := Real.sqrt_nonneg _
    have hCM : 0 ≤ C / M := div_nonneg hC hM.le
    have h4 : C / M * ∑ β, s β ^ 2 ≤ C / M := by nlinarith
    have h5 : Real.sqrt (∑ β, s β ^ 2) * Real.sqrt (∑ β, e β ^ 2) ≤
        Real.sqrt (∑ β, e β ^ 2) := by nlinarith
    linarith

end

end B0207
