module

public import B0206.Statements.Auxiliary
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base

theorem one_lt_conj {a : ℝ} (ha : 1 < a) : 1 < conj a := by
  rw [conj, lt_div_iff₀ (by linarith)]
  linarith

theorem two_lt_conj {a : ℝ} (ha : 1 < a) (ha2 : a < 2) : 2 < conj a := by
  rw [conj, lt_div_iff₀ (by linarith)]
  linarith

theorem conj_lt_two {b : ℝ} (hb : 2 < b) : conj b < 2 := by
  rw [conj, div_lt_iff₀ (by linarith)]
  linarith

theorem conj_two : conj 2 = 2 := by norm_num [conj]

theorem conj_four : conj 4 = 4 / 3 := by norm_num [conj]

theorem conj_four_thirds : conj (4 / 3) = 4 := by norm_num [conj]

theorem typeConst_one (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : TypeConst X 1 1 := by
  intro n x
  have hS : 0 ≤ ∑ i, ‖x i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hterm : ∀ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • x i‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 := by
    intro ε
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) 2
    rw [norm_smul]
    have : ‖sgn (ε i)‖ = 1 := by cases ε i <;> simp [sgn]
    rw [this, one_mul]
  have hsum : ∑ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • x i‖ ^ 2 ≤
      (2 : ℝ) ^ n * (∑ i, ‖x i‖) ^ 2 := by
    calc ∑ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • x i‖ ^ 2
        ≤ ∑ _ε : Fin n → Bool, (∑ i, ‖x i‖) ^ 2 := Finset.sum_le_sum fun ε _ => hterm ε
      _ = (2 : ℝ) ^ n * (∑ i, ‖x i‖) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          simp
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  unfold rademacherMean
  simp only [div_one, Real.rpow_one, one_mul]
  calc Real.sqrt ((∑ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • x i‖ ^ 2) / 2 ^ n)
      ≤ Real.sqrt ((∑ i, ‖x i‖) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ h2n]
        linarith
    _ = ∑ i, ‖x i‖ := Real.sqrt_sq hS

theorem LocalEuclideanLE.mono {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {D D' : ℝ} (h : LocalEuclideanLE X n D) (hD : D ≤ D') : LocalEuclideanLE X n D' := by
  intro F h1 hn
  obtain ⟨T, hT⟩ := h F h1 hn
  exact ⟨T, fun x => ⟨(hT x).1, (hT x).2.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))⟩⟩

theorem logb_bound (n : ℕ) :
    2 * 2.31e7 * Real.logb 2 (n + 1) ≤ 10 ^ 8 * Real.log (n + 1) := by
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have h2 := Real.log_two_gt_d9
  have h2p : 0 < Real.log 2 := by linarith
  rw [Real.logb, mul_div_assoc', div_le_iff₀ h2p]
  norm_num
  nlinarith

end

end B0206.Embedding
