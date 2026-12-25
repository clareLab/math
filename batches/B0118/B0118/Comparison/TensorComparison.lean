module

public import B0118.Comparison.Averaging
public import B0118.Laplacian.VectorComparison
public import B0118.Laplacian.KronReduction

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n p : ℕ}

theorem sum_restrictWeight_frobeniusSq_le_sum (hkron : KronReductionInequality p)
    {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v) (hw : IsWeight w)
    (h : (laplacian w - laplacian v).PosSemidef) (ψ : (Fin n → Fin p) → ℂ)
    (S : Finset (Fin n)) :
    ∑ x, ∑ y, restrictWeight v S.toList x y *
      frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) ≤
      4 * mergeMultiplicity (Fin n) p * ∑ x, ∑ y, w x y * swapEnergy p ψ x y := by
  refine (sum_restrictWeight_frobeniusSq_le hv hw h S.toList (sqrtReducedDensity ψ S)).trans ?_
  have hwe := isWeight_eliminateList hw S.toList
  have hterm : ∀ x y, eliminateList w S.toList x y *
      frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) ≤
      4 * mergeMultiplicity (Fin n) p * (eliminateList w S.toList x y * swapEnergy p ψ x y) := by
    intro x y
    by_cases hS : x ∈ S.toList ∨ y ∈ S.toList
    · rw [eliminateList_eq_zero_of_mem hw S.toList hS]
      simp
    · by_cases hxy : x = y
      · subst hxy
        rw [hwe.2.1 x]
        simp
      · rw [not_or, Finset.mem_toList, Finset.mem_toList] at hS
        have hb := frobeniusSq_sqrtReducedDensity_sub_le ψ S hS.1 hS.2 hxy
        have h0 := hwe.2.2 x y
        nlinarith [mul_le_mul_of_nonneg_left hb h0]
  calc _ ≤ ∑ x, ∑ y, 4 * (mergeMultiplicity (Fin n) p : ℝ) *
        (eliminateList w S.toList x y * swapEnergy p ψ x y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ = 4 * mergeMultiplicity (Fin n) p *
        ∑ x, ∑ y, eliminateList w S.toList x y * swapEnergy p ψ x y := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_eliminateList_le hkron ψ S.toList w hw)
      (by positivity)

theorem sum_mul_sum_filter_eq (v : Matrix (Fin n) (Fin n) ℝ)
    (Φ : Finset (Fin n) → Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, v x y * ∑ S ∈ univ.powerset.filter (fun S => x ∉ S ∧ y ∉ S), Φ S x y =
      ∑ S ∈ univ.powerset, ∑ x, ∑ y, restrictWeight v S.toList x y * Φ S x y := by
  simp only [Finset.sum_filter, Finset.mul_sum, restrictWeight, Finset.mem_toList, mul_ite,
    ite_mul, mul_zero, zero_mul]
  calc ∑ x, ∑ y, ∑ S ∈ univ.powerset, (if x ∉ S ∧ y ∉ S then v x y * Φ S x y else 0)
      = ∑ x, ∑ S ∈ univ.powerset, ∑ y, (if x ∉ S ∧ y ∉ S then v x y * Φ S x y else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_mul_swapEnergy_le (hkron : KronReductionInequality p) (hp : 1 ≤ p)
    {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v) (hw : IsWeight w)
    (h : (laplacian w - laplacian v).PosSemidef) (ψ : (Fin n → Fin p) → ℂ) :
    ∑ x, ∑ y, v x y * swapEnergy p ψ x y ≤ 146 * ∑ x, ∑ y, w x y * swapEnergy p ψ x y := by
  have hd : ∀ x y, 0 ≤ swapEnergy p ψ x y := swapEnergy_nonneg ψ
  have hQw : 0 ≤ ∑ x, ∑ y, w x y * swapEnergy p ψ x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hw.2.2 x y) (hd x y)
  by_cases hn : n < 2
  · have hv0 : ∀ x y : Fin n, v x y = 0 := by
      intro x y
      have hxy : x = y := Fin.ext (by omega)
      subst hxy
      exact hv.2.1 x
    simp only [hv0, zero_mul, Finset.sum_const_zero]
    linarith
  push Not at hn
  obtain ⟨z, hz⟩ := exists_nearest hn (swapEnergy p ψ)
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hK : (0 : ℝ) < mergeMultiplicity (Fin n) p := by
    have : 0 < mergeMultiplicity (Fin n) p := Nat.mul_pos Fintype.card_pos hp
    exact_mod_cast this
  set K : ℝ := (mergeMultiplicity (Fin n) p : ℝ) with hKdef
  set D : Fin n → Fin n → ℝ := fun x y => if x ≠ y ∧ y ≠ z x then
    (Real.sqrt (swapEnergy p ψ x (z x)) - Real.sqrt (swapEnergy p ψ y (z x))) ^ 2 else 0 with hDdef
  have hD0 : ∀ x y, 0 ≤ D x y := by
    intro x y
    simp only [hDdef]
    split_ifs
    · positivity
    · exact le_rfl
  have hpair : ∀ x y, swapEnergy p ψ x y ≤ 18 * swapEnergy p ψ x (z x) + 2 * D x y := by
    intro x y
    have h1 := hd x (z x)
    have h2 := hD0 x y
    by_cases hxy : x = y
    · subst hxy
      rw [swapEnergy_self]
      linarith
    by_cases hyz : y = z x
    · rw [hyz]
      linarith [hD0 x (z x)]
    have hDxy : D x y = (Real.sqrt (swapEnergy p ψ x (z x)) -
        Real.sqrt (swapEnergy p ψ y (z x))) ^ 2 := by
      simp only [hDdef]
      rw [ite_eq_left ⟨hxy, hyz⟩]
    have ht := swapEnergy_le_of_triangle ψ hxy hyz
    rw [hDxy]
    nlinarith [ht]
  have hD : ∀ x y, (2 : ℝ) ^ n * (K / 2 * D x y) ≤
      8 * ∑ S ∈ univ.powerset.filter (fun S => x ∉ S ∧ y ∉ S),
        frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) := by
    intro x y
    by_cases hc : x ≠ y ∧ y ≠ z x
    · have e : D x y = (Real.sqrt (swapEnergy p ψ x (z x)) -
          Real.sqrt (swapEnergy p ψ y (z x))) ^ 2 := by
        simp only [hDdef]
        rw [ite_eq_left hc]
      rw [e]
      exact pow_mul_sq_le_sum ψ hc.1 (hz x).1 (Ne.symm hc.2)
    · have e : D x y = 0 := by
        simp only [hDdef]
        rw [ite_eq_right hc]
      rw [e, mul_zero, mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun S _ => frobeniusSq_nonneg _)
  have hVD : (2 : ℝ) ^ n * (K / 2) * ∑ x, ∑ y, v x y * D x y ≤
      8 * ((2 : ℝ) ^ n * (4 * K * ∑ x, ∑ y, w x y * swapEnergy p ψ x y)) := by
    have step1 : (2 : ℝ) ^ n * (K / 2) * ∑ x, ∑ y, v x y * D x y ≤
        ∑ x, ∑ y, v x y * (8 * ∑ S ∈ univ.powerset.filter (fun S => x ∉ S ∧ y ∉ S),
          frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (hD x y) (hv.2.2 x y)
      nlinarith [this]
    have step2 : ∑ x, ∑ y, v x y * (8 * ∑ S ∈ univ.powerset.filter (fun S => x ∉ S ∧ y ∉ S),
        frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y)) =
        8 * ∑ S ∈ univ.powerset, ∑ x, ∑ y, restrictWeight v S.toList x y *
          frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) := by
      rw [← sum_mul_sum_filter_eq v (fun S x y =>
        frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    have step3 : ∑ S ∈ (univ : Finset (Fin n)).powerset, ∑ x, ∑ y,
        restrictWeight v S.toList x y *
          frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) ≤
        (2 : ℝ) ^ n * (4 * K * ∑ x, ∑ y, w x y * swapEnergy p ψ x y) := by
      have h3 := Finset.sum_le_sum fun S (_ : S ∈ (univ : Finset (Fin n)).powerset) =>
        sum_restrictWeight_frobeniusSq_le_sum hkron hv hw h ψ S
      rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h3
      refine h3.trans_eq ?_
      rw [hKdef]
      push_cast
      ring
    rw [step2] at step1
    linarith
  have hVD' : ∑ x, ∑ y, v x y * D x y ≤ 64 * ∑ x, ∑ y, w x y * swapEnergy p ψ x y := by
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hpos : 0 < (2 : ℝ) ^ n * (K / 2) := by positivity
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon hpos
    nlinarith [this, hVD]
  have hdeg : ∑ x, ∑ y, v x y * swapEnergy p ψ x (z x) ≤
      ∑ x, ∑ y, w x y * swapEnergy p ψ x y := by
    calc ∑ x, ∑ y, v x y * swapEnergy p ψ x (z x)
        = ∑ x, (∑ y, v x y) * swapEnergy p ψ x (z x) := by simp only [Finset.sum_mul]
      _ ≤ ∑ x, (∑ y, w x y) * swapEnergy p ψ x (z x) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (degree_le_of_posSemidef hv hw h x) (hd x (z x))
      _ = ∑ x, ∑ y, w x y * swapEnergy p ψ x (z x) := by simp only [Finset.sum_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases hxy : y = x
        · subst hxy
          rw [hw.2.1 y, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left ((hz x).2 y hxy) (hw.2.2 x y)
  calc ∑ x, ∑ y, v x y * swapEnergy p ψ x y
      ≤ ∑ x, ∑ y, v x y * (18 * swapEnergy p ψ x (z x) + 2 * D x y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hpair x y) (hv.2.2 x y)
    _ = 18 * ∑ x, ∑ y, v x y * swapEnergy p ψ x (z x) + 2 * ∑ x, ∑ y, v x y * D x y := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_ <;>
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 146 * ∑ x, ∑ y, w x y * swapEnergy p ψ x y := by linarith

end

end B0118
