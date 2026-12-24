module

public import B0033.Core.Moment

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

theorem dim_le_of_isUnit {n r N : ℕ} (hN : Odd N) (f : ℕ → Mat n) (h1 : f 1 = 0)
    (hfN : IsUnit (f N)) (hdef : ∀ a b, a ≤ N → b ≤ N → (f (a + b) - f a - f b).rank ≤ r) :
    n ≤ 19997 * r := by
  by_contra hle
  have hlt : 19997 * r < n := Nat.lt_of_not_le hle
  have hn : 0 < n := by omega
  have hN1 : N ≠ 1 := by
    rintro rfl
    rw [h1] at hfN
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact not_isUnit_zero hfN
  have hN2 : 2 ≤ N := by
    obtain ⟨k, hk⟩ := hN
    omega
  have : NeZero N := ⟨by omega⟩
  obtain ⟨B⟩ := ScaledMap.nonempty hn hN2 f h1 hfN hdef
  have hkey := two_add_hs_dev_le hN hn (pa B.F) (pa_isStarProjection B.F)
  have hsl := B.slack hN
  obtain ⟨⟨ta, qa⟩, ⟨tb, qb⟩⟩ := B.dev_bounds hN
  have hsigb := sig_nonneg (pb_isStarProjection B.F)
  have hha := hs_nonneg (dev (pa B.F))
  have hhb := hs_nonneg (dev (pb B.F))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrn : (r : ℝ) / n < 1 / 19997 := by
    rw [div_lt_div_iff₀ hn' (by norm_num)]
    have : (19997 : ℝ) * r < n := by exact_mod_cast hlt
    linarith
  have hrn0 : 0 ≤ (r : ℝ) / n := by positivity
  rw [abs_le] at ta tb
  obtain ⟨ta1, ta2⟩ := ta
  obtain ⟨tb1, tb2⟩ := tb
  unfold δ at ta1 ta2 tb1 tb2 qa qb
  linarith

end

end B0033
