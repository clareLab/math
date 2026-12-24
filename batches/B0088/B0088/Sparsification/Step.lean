module

public import B0088.Convex.Minimax
public import B0088.Convex.PartialColoring

@[expose] public section

namespace B0088

open MeasureTheory Finset

theorem exists_step {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ} (hm : 2 ≤ m)
    (s : Fin m → G) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hN : 1 < Fintype.card G) :
    ∃ x : Fin m → ℝ, (∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) ∧
      (m : ℝ) / 128 ≤ ((univ : Finset (Fin m)).filter fun i => x i = -1).card ∧
      ∀ d : G → ℝ, IsNegativeType d →
        |∑ i, x i * (w i * d (s i))| ≤
          2 ^ 27 * √(Real.log (Fintype.card G) / m) * ∑ i, w i * d (s i) := by
  have hm0 : 0 < m := by omega
  set K := discrepancyBody (energyCone s w)
    (fun _ => 4 * (2 ^ 16 * Real.exp 1 ^ 2) * √(Real.log (Fintype.card G) / m))
  have hvol := volume_discrepancyBody_ge hm0 s hw hN
  obtain ⟨x, hx, hxK, hxcount⟩ := exists_partialColoring hm (isClosed_discrepancyBody _ _)
    (convex_discrepancyBody _ _) (fun y hy => neg_mem_discrepancyBody hy)
    (fun y hy => hy.1) (ϑ := 63 / 64 * (31 / 32) * (100 / 103)) (by norm_num) hvol
  refine ⟨x, hx, hxcount, fun d hd => ?_⟩
  have h := hxK.2 (fun i => w i * d (s i)) ⟨d, hd, rfl⟩
  have e1 : ∑ i, x i / 64 * (w i * d (s i)) = (∑ i, x i * (w i * d (s i))) / 64 := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, 4 * (2 ^ 16 * Real.exp 1 ^ 2) * √(Real.log (Fintype.card G) / m) *
      (w i * d (s i)) = 4 * (2 ^ 16 * Real.exp 1 ^ 2) * √(Real.log (Fintype.card G) / m) *
        ∑ i, w i * d (s i) := by rw [mul_sum]
  simp only at h
  rw [e1, e2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), div_le_iff₀ (by norm_num)] at h
  have hE : 0 ≤ ∑ i, w i * d (s i) := sum_nonneg fun i _ => mul_nonneg (hw i).le (hd.nonneg _)
  have he : Real.exp 1 ^ 2 < 8 := by
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_pos 1
    calc Real.exp 1 ^ 2 = Real.exp 1 * Real.exp 1 := sq _
      _ < 2.7182818286 * 2.7182818286 := mul_lt_mul'' h1 h1 h2.le h2.le
      _ < 8 := by norm_num
  have hsq : 0 ≤ √(Real.log (Fintype.card G) / m) := Real.sqrt_nonneg _
  have hb : 4 * (2 ^ 16 * Real.exp 1 ^ 2) * √(Real.log (Fintype.card G) / m) *
      (∑ i, w i * d (s i)) * 64 ≤ 2 ^ 27 * √(Real.log (Fintype.card G) / m) *
        ∑ i, w i * d (s i) := by
    have : 0 ≤ √(Real.log (Fintype.card G) / m) * ∑ i, w i * d (s i) := mul_nonneg hsq hE
    nlinarith [mul_le_mul_of_nonneg_right he.le this]
  linarith

end B0088
