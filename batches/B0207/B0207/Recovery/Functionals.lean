module

public import B0207.Block.Primal

@[expose] public section

namespace B0207

noncomputable section

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] (κ : ι → ℕ) (δ : ι → ℝ)

def synthesisVector (W : ι → WeightedPoints) (β : ι) : BlockHilbert (κ β) :=
  (δ β)⁻¹ • blockSynthesis (κ β) (W β)

def yNorm (W : ι → WeightedPoints) : ℝ :=
  Real.sqrt (∑ β, blockNorm (κ β) (δ β) (synthesisVector κ δ W β) ^ 2)

def weightedEll (t : ι → ℝ) (W : ι → WeightedPoints) : ℝ :=
  ∑ β, t β * listLOneNorm (W β)

theorem exists_norming_lt (K : ℕ) (D : ℝ) (u : BlockHilbert K) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, IsNormingFunctional K D a ∧ blockNorm K D u - ε < ⟪a, u⟫ := by
  have hne : ((fun a => ⟪a, u⟫) '' {a | IsNormingFunctional K D a}).Nonempty :=
    ⟨_, 0, isNormingFunctional_zero K D, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (by linarith :
    blockNorm K D u - ε < blockNorm K D u)
  exact ⟨a, ha, hlt⟩

theorem abs_inner_synthesis_le {K : ℕ} {D : ℝ} {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (w : WeightedPoints) :
    |⟪a, D⁻¹ • blockSynthesis K w⟫| ≤ listLOneNorm w := by
  rw [inner_smul_blockSynthesis]
  have hF : ∀ x, ‖pairingVector K D a x‖ ≤ 1 := by
    intro x
    have h := (isNormingFunctional_iff K D a).mp ha x
    nlinarith [norm_nonneg (pairingVector K D a x), norm_nonneg a]
  induction w with
  | nil => simp [listLOneNorm]
  | cons q w ih =>
    simp only [List.map_cons, List.sum_cons, listLOneNorm] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    exact (abs_real_inner_le_norm _ _).trans
      (by nlinarith [hF q.1, norm_nonneg q.2, norm_nonneg (pairingVector K D a q.1)])

theorem exists_norming_family (W : ι → WeightedPoints) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ∀ β, BlockHilbert (κ β)) (s : ι → ℝ), (∀ β, 0 ≤ s β) ∧ ∑ β, s β ^ 2 ≤ 1 ∧
      (∀ β, IsNormingFunctional (κ β) (δ β) (a β)) ∧
        yNorm κ δ W - ε ≤ ∑ β, s β * ⟪a β, synthesisVector κ δ W β⟫ := by
  classical
  set n : ℝ := Fintype.card ι + 1
  have hn : 0 < n := by positivity
  choose a ha hlt using fun β => exists_norming_lt (κ β) (δ β) (synthesisVector κ δ W β)
    (div_pos hε hn)
  set b : ι → ℝ := fun β => blockNorm (κ β) (δ β) (synthesisVector κ δ W β)
  have hb : ∀ β, 0 ≤ b β := fun β => blockNorm_nonneg _ _ _
  set N := yNorm κ δ W
  have hN : N = Real.sqrt (∑ β, b β ^ 2) := rfl
  by_cases hN0 : N = 0
  · refine ⟨a, fun _ => 0, fun _ => le_rfl, by simp, ha, ?_⟩
    simp only [zero_mul, Finset.sum_const_zero]
    linarith
  have hNpos : 0 < N := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hN0)
  have hN2 : N ^ 2 = ∑ β, b β ^ 2 := by
    rw [hN, Real.sq_sqrt (Finset.sum_nonneg fun β _ => sq_nonneg _)]
  refine ⟨a, fun β => b β / N, fun β => div_nonneg (hb β) hNpos.le, ?_, ha, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, ← hN2]
    rw [div_self (by positivity)]
  · have hs1 : ∀ β, b β / N ≤ 1 := by
      intro β
      rw [div_le_one hNpos, hN]
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun β => b β ^ 2) (fun β _ => sq_nonneg _)
        (Finset.mem_univ β)
    have hterm : ∀ β, b β / N * b β - ε / n ≤ b β / N * ⟪a β, synthesisVector κ δ W β⟫ := by
      intro β
      have h1 := hlt β
      have h2 : b β / N * (b β - ε / n) ≤ b β / N * ⟪a β, synthesisVector κ δ W β⟫ :=
        mul_le_mul_of_nonneg_left h1.le (div_nonneg (hb β) hNpos.le)
      have h3 : b β / N * (ε / n) ≤ ε / n := by
        have := hs1 β
        have : 0 ≤ ε / n := by positivity
        nlinarith
      nlinarith
    have hsum : ∑ β, b β / N * b β = N := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← sq]
      rw [← hN2]
      field_simp
    calc N - ε ≤ ∑ β, b β / N * b β - (Fintype.card ι : ℝ) * (ε / n) := by
          rw [hsum]
          have : (Fintype.card ι : ℝ) * (ε / n) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hn]
            nlinarith
          linarith
      _ = ∑ β, (b β / N * b β - ε / n) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun β _ => hterm β

end

end B0207
