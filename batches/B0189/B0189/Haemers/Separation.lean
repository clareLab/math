module

public import B0189.Haemers.Rate

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

theorem quadratic_le_pow (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + k * x + k * ((k : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    have hn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ k => simp; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + x))
    linarith [mul_nonneg hn (pow_nonneg hx 3)]

theorem pow_gt_linear_mul_pow {m w : ℕ} (hw : 0 < w) (hm : w < m) (h : ℕ) :
    let k : ℕ := 2 * h * w ^ 2 + 1
    (h * (k : ℝ) + 1) * (w : ℝ) ^ k < (m : ℝ) ^ k := by
  intro k
  have hw' : 0 < (w : ℝ) := by positivity
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  have hx : 1 + (w : ℝ)⁻¹ ≤ (m : ℝ) / w := by
    rw [le_div_iff₀ hw', add_mul, inv_mul_cancel₀ hw'.ne', one_mul]
    exact_mod_cast hm
  have he : (k : ℝ) - 1 = 2 * h * (w : ℝ) ^ 2 := by
    unfold k
    push_cast
    ring
  rw [← lt_div_iff₀ (pow_pos hw' k), ← div_pow]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hx k)
  refine lt_of_lt_of_le ?_ (quadratic_le_pow k (inv_nonneg.mpr hw'.le))
  rw [he]
  have hid : (k : ℝ) * (2 * h * (w : ℝ) ^ 2) / 2 * (w : ℝ)⁻¹ ^ 2 = h * (k : ℝ) := by
    field_simp
  rw [hid]
  linarith [mul_pos hk (inv_pos.mpr hw')]

theorem capacitySeparation_of_degeneration {G H : Graph} {m n h : ℕ}
    (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m h)
    (hH : 0 < H.n) (ht : haemersBound H ≤ 5)
    (hGH : MaximallyEntangledInDimension 6 G H) :
    CapacitySeparation ∧
    let k := 2 * h * (5 * n) ^ 2 + 1
    ∃ C : Graph, C.n = m ^ k ∧
      MaximallyEntangledInDimension (6 ^ k) (edgeless (m ^ k)) (strongProduct (strongPower H k) C) ∧
      haemersBound (strongProduct (strongPower H k) C) < (↑(m ^ k) : ℝ) := by
  let k := 2 * h * (5 * n) ^ 2 + 1
  have hk : 0 < k := Nat.succ_pos _
  have hm' := lt_trans (show 0 < 5 * n by positivity) hm
  obtain ⟨C, hc, hu, _, hf⟩ := (auxiliaryGraphs G n m h hn hm' hd).2 k
  have hp : 0 < (strongProduct (strongPower H k) C).n := by
    simp only [strongProduct, ofRelation, Fintype.card_prod, Fintype.card_fin,
      order_strongPower, hc]
    positivity
  suffices hs : haemersBound (strongProduct (strongPower H k) C) < (↑(m ^ k) : ℝ) from
    ⟨capacitySeparation_of_code hk hp (hf H 6 hGH) hs, C, hc, hf H 6 hGH, hs⟩
  have hle := (haemersBound_strongPower_le H k).trans
    (pow_le_pow_left₀ (haemersBound_nonneg _) ht k)
  have he := pow_gt_linear_mul_pow (by positivity) hm h
  change (h * (k : ℝ) + 1) * ((↑(5 * n : ℕ) : ℝ) ^ k) < (m : ℝ) ^ k at he
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow] at he
  rw [Nat.cast_pow]
  refine (haemersBound_strongProduct_le _ _).trans_lt ?_
  refine lt_of_le_of_lt (mul_le_mul hle hu (haemersBound_nonneg C) (by positivity)) ?_
  convert he using 1
  ring

end B0189

end
