module

public import B0184.Alphabet.Geometric

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {k : ℕ} {a ε : ℝ}

theorem overlap_ge (hk : 0 < k) (ha : 0 < a) (he : 0 < ε) (b c : Bool) :
    ε * (log a + log k) ≤
      overlap (fun i => ε * uniform k i) (fun i => ε * a * fill (increasing a) b i) +
      overlap (fun i => ε * uniform k i) (fun i => ε * a * fill decreasing c i) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold overlap
  rw [← sum_add_distrib, Fintype.sum_sum_type]
  simp only [uniform, Sum.elim_inr, mul_zero, loss_zero, add_zero, sum_const_zero, Sum.elim_inl]
  have e : ε * (log a + log k) =
      ∑ _ : Fin k, ε * (1 / (k : ℝ)) * (log a + log k) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e]
  refine sum_le_sum fun i _ => ?_
  let x := ε * (1 / (k : ℝ))
  let y := ε * a * increasing a i
  let z := ε * a * decreasing i
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y increasing; positivity
  have hz : 0 < z := by unfold z decreasing; positivity
  change x * _ ≤ loss x y + loss x z
  have h : y * z = a * (k : ℝ) * (x * x) := by
    unfold y z increasing decreasing x
    field_simp
  have hl := congrArg log h
  rw [Real.log_mul hy.ne' hz.ne', Real.log_mul (mul_pos ha hk').ne' (mul_pos hx hx).ne',
    Real.log_mul ha.ne' hk'.ne', Real.log_mul hx.ne' hx.ne'] at hl
  linarith only [congrArg (fun t => x * t) hl, loss_ge hx hy, loss_ge hx hz]

def forward (ε a : ℝ) : Table (Letter k) (Letter k) :=
  product (ε * a) (fill (increasing a) true) (fill decreasing true)

def backward (ε a : ℝ) : Table (Letter k) (Letter k) :=
  product (ε * a) (fill decreasing false) (fill (increasing a) false)

def cellLoss (ε a : ℝ) (i j : Letter k) :=
  jointLoss (diagonal ε (i, j)) (forward ε a (i, j)) (backward ε a (i, j))

theorem cellLoss_bound (ha : 0 < a) (he : 0 < ε) (i j : Fin k) :
    cellLoss ε a (.inl i) (.inl j) ≤
      6 * (ε / k) * (1 / 16 : ℝ) ^ ((i.val : ℤ) - j.val).natAbs := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  let x := ε / k
  have hx : 0 < x := by unfold x; positivity
  have hf : ∀ i j : Fin k, forward ε a (.inl i, .inl j) = x * 256 ^ i.val / 256 ^ j.val := by
    intro i j
    simp only [forward, product, fill, Sum.elim_inl, increasing, decreasing, x]
    field_simp
  have hb : backward ε a (.inl i, .inl j) = forward ε a (.inl j, .inl i) := by
    simp only [backward, forward, product, fill, Sum.elim_inl, mul_comm]
  unfold cellLoss
  rw [hb, hf, hf]
  have hd : diagonal ε (.inl i, .inl j) = if i = j then x else 0 := by
    simp [diagonal, uniform, x, div_eq_mul_inv]
  rw [hd]
  split_ifs with h
  · subst j
    simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one, mul_div_cancel_right₀ _
      (by positivity : (256 : ℝ) ^ i.val ≠ 0)]
    exact jointLoss_diag hx
  have step : ∀ l n : ℕ, n ≤ l →
      jointLoss 0 (x * 256 ^ l / 256 ^ n) (x * 256 ^ n / 256 ^ l) ≤
        6 * x * (1 / 16 : ℝ) ^ (l - n) := by
    intro l n hnl
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnl
    have e : (256 : ℝ) ^ r = ((16 : ℝ) ^ r) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_add, Nat.add_sub_cancel_left, e, div_pow, one_pow,
      show x * (256 ^ n * (16 ^ r) ^ 2) / 256 ^ n = x * (16 ^ r) ^ 2 by field_simp,
      show x * 256 ^ n / (256 ^ n * (16 ^ r) ^ 2) = x / (16 ^ r) ^ 2 by field_simp]
    refine (jointLoss_zero hx (one_le_pow₀ (by norm_num))).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rcases le_total j.val i.val with h' | h'
  · rw [show ((i.val : ℤ) - j.val).natAbs = i.val - j.val by omega]
    exact step _ _ h'
  · rw [show ((i.val : ℤ) - j.val).natAbs = j.val - i.val by omega, jointLoss_comm]
    exact step _ _ h'

end Alphabet

end B0184
