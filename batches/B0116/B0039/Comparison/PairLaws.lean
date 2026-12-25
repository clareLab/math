module

public import B0039.Comparison.LogObstruction
public import B0039.Proper

@[expose] public section

namespace B0039

open Real

noncomputable section

def kEnt {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ) (K : Matrix Ω Ω ℝ) : ℝ := ∑ x, ν x * entropy (K x)

def KernelEntropyComparison (C : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (ν : Ω → ℝ) (P D : Matrix Ω Ω ℝ) (β : ℝ),
    IsLaw ν → IsStoch P → IsStoch D → IsStat ν P → IsStat ν D → 1 ≤ β →
    (∀ (X : HadamardSpace) (f : Ω → X), kEnergy ν D f ≤ β * kEnergy ν P f) →
    kEnt ν D ≤ C * β * (1 + kEnt ν P)

section LogSum

def phiL (x X : ℝ) : ℝ := negMulLog x + x * log X

theorem phiL_zero (X : ℝ) : phiL 0 X = 0 := by simp [phiL]

theorem phiL_eq (x X : ℝ) : phiL x X = x * (log X - log x) := by
  unfold phiL negMulLog
  ring

theorem phiL_half {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) :
    phiL (x / 2) (X / 2) = phiL x X / 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [phiL_zero]
  have hX : 0 < X := lt_of_lt_of_le hx hxX
  rw [phiL_eq, phiL_eq, log_div hx.ne' two_ne_zero, log_div hX.ne' two_ne_zero]
  ring

theorem phiL_add_le {x₁ x₂ X₁ X₂ : ℝ} (h1 : 0 ≤ x₁) (h1' : x₁ ≤ X₁) (h2 : 0 ≤ x₂)
    (h2' : x₂ ≤ X₂) : phiL x₁ X₁ + phiL x₂ X₂ ≤ phiL (x₁ + x₂) (X₁ + X₂) := by
  rcases h1.eq_or_lt with rfl | h1p
  · rw [phiL_zero, zero_add, zero_add]
    rcases h2.eq_or_lt with rfl | h2p
    · simp [phiL_zero]
    have hX2 : 0 < X₂ := lt_of_lt_of_le h2p h2'
    rw [phiL_eq, phiL_eq]
    have h3 : log X₂ ≤ log (X₁ + X₂) := log_le_log hX2 (by linarith)
    nlinarith
  rcases h2.eq_or_lt with rfl | h2p
  · rw [phiL_zero, add_zero, add_zero]
    have hX1 : 0 < X₁ := lt_of_lt_of_le h1p h1'
    rw [phiL_eq, phiL_eq]
    have h3 : log X₁ ≤ log (X₁ + X₂) := log_le_log hX1 (by linarith)
    nlinarith
  have hX1 : 0 < X₁ := lt_of_lt_of_le h1p h1'
  have hX2 : 0 < X₂ := lt_of_lt_of_le h2p h2'
  have hs : 0 < x₁ + x₂ := by positivity
  have hX : 0 < X₁ + X₂ := by positivity
  rw [phiL_eq, phiL_eq, phiL_eq]
  have k1 := log_le_sub_one_of_pos
    (show 0 < X₁ * (x₁ + x₂) / (x₁ * (X₁ + X₂)) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul hX1.ne' hs.ne',
    log_mul h1p.ne' hX.ne'] at k1
  have m1 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ x₁ * (X₁ + X₂))
  have e1 : x₁ * (X₁ + X₂) * (X₁ * (x₁ + x₂) / (x₁ * (X₁ + X₂)) - 1) =
      X₁ * (x₁ + x₂) - x₁ * (X₁ + X₂) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : x₁ * (X₁ + X₂) ≠ 0)]
  rw [e1] at m1
  have k2 := log_le_sub_one_of_pos
    (show 0 < X₂ * (x₁ + x₂) / (x₂ * (X₁ + X₂)) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul hX2.ne' hs.ne',
    log_mul h2p.ne' hX.ne'] at k2
  have m2 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ x₂ * (X₁ + X₂))
  have e2 : x₂ * (X₁ + X₂) * (X₂ * (x₁ + x₂) / (x₂ * (X₁ + X₂)) - 1) =
      X₂ * (x₁ + x₂) - x₂ * (X₁ + X₂) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : x₂ * (X₁ + X₂) ≠ 0)]
  rw [e2] at m2
  have hmain : (X₁ + X₂) * (x₁ * (log X₁ - log x₁) + x₂ * (log X₂ - log x₂)) ≤
      (X₁ + X₂) * ((x₁ + x₂) * (log (X₁ + X₂) - log (x₁ + x₂))) := by
    linarith
  exact le_of_mul_le_mul_left hmain hX

theorem log_ratio_le {X₁ X₂ : ℝ} (hX1 : 0 < X₁) (hX2 : 0 ≤ X₂) :
    log (X₁ + X₂) - log X₁ ≤ X₂ / X₁ := by
  have k := log_le_sub_one_of_pos (show 0 < (X₁ + X₂) / X₁ by positivity)
  rw [log_div (by positivity) hX1.ne', add_div, div_self hX1.ne', add_sub_cancel_left] at k
  exact k

theorem phiL_add_le_add {x₁ x₂ X₁ X₂ : ℝ} (h1 : 0 ≤ x₁) (h1' : x₁ ≤ X₁) (h2 : 0 ≤ x₂)
    (h2' : x₂ ≤ X₂) :
    phiL (x₁ + x₂) (X₁ + X₂) ≤ phiL x₁ X₁ + phiL x₂ X₂ + (x₁ * X₂ / X₁ + x₂ * X₁ / X₂) := by
  have hX1n : 0 ≤ X₁ := le_trans h1 h1'
  have hX2n : 0 ≤ X₂ := le_trans h2 h2'
  rcases h1.eq_or_lt with rfl | h1p
  · rw [phiL_zero, zero_add, zero_add, zero_mul, zero_div, zero_add]
    rcases h2.eq_or_lt with rfl | h2p
    · simp [phiL_zero]
    have hX2 : 0 < X₂ := lt_of_lt_of_le h2p h2'
    rw [phiL_eq, phiL_eq]
    have k := log_ratio_le hX2 hX1n
    rw [add_comm X₂ X₁] at k
    have m := mul_le_mul_of_nonneg_left k h2p.le
    have e : x₂ * (X₁ / X₂) = x₂ * X₁ / X₂ := (mul_div_assoc _ _ _).symm
    linarith
  rcases h2.eq_or_lt with rfl | h2p
  · rw [phiL_zero, add_zero, add_zero, zero_mul, zero_div, add_zero]
    have hX1 : 0 < X₁ := lt_of_lt_of_le h1p h1'
    rw [phiL_eq, phiL_eq]
    have k := log_ratio_le hX1 hX2n
    have m := mul_le_mul_of_nonneg_left k h1p.le
    have e : x₁ * (X₂ / X₁) = x₁ * X₂ / X₁ := (mul_div_assoc _ _ _).symm
    linarith
  have hX1 : 0 < X₁ := lt_of_lt_of_le h1p h1'
  have hX2 : 0 < X₂ := lt_of_lt_of_le h2p h2'
  rw [phiL_eq, phiL_eq, phiL_eq]
  have a1 : log x₁ ≤ log (x₁ + x₂) := log_le_log h1p (by linarith)
  have a2 : log x₂ ≤ log (x₁ + x₂) := log_le_log h2p (by linarith)
  have b1 := log_ratio_le hX1 hX2n
  have b2 := log_ratio_le hX2 hX1n
  rw [add_comm X₂ X₁] at b2
  have m1 := mul_le_mul_of_nonneg_left a1 h1p.le
  have m2 := mul_le_mul_of_nonneg_left a2 h2p.le
  have m3 := mul_le_mul_of_nonneg_left b1 h1p.le
  have m4 := mul_le_mul_of_nonneg_left b2 h2p.le
  have e3 : x₁ * (X₂ / X₁) = x₁ * X₂ / X₁ := (mul_div_assoc _ _ _).symm
  have e4 : x₂ * (X₁ / X₂) = x₂ * X₁ / X₂ := (mul_div_assoc _ _ _).symm
  linarith

end LogSum

section Rows

variable {V : Type*} [Fintype V]

def rowG (a : V → ℝ) : ℝ := ∑ y, phiL (a y) (∑ y', a y')

theorem condEntropy_eq_rowG {μ : V × V → ℝ} (hμ : ∀ p, 0 ≤ μ p) :
    condEntropy μ = ∑ x, rowG (fun y => μ (x, y)) / log 2 := by
  unfold condEntropy
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [rowG]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · have hy : μ (x, y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hμ _)).1 h y (Finset.mem_univ y)
    rw [hy, phiL_zero, zero_div]
  · have hM : 0 < ∑ y', μ (x, y') :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => hμ _) (Ne.symm h)
    congr 1
    rcases (hμ (x, y)).eq_or_lt with h0 | h0
    · rw [← h0, zero_div, negMulLog_zero, mul_zero, phiL_zero]
    · rw [negMulLog, phiL_eq, log_div h0.ne' hM.ne']
      have e : (∑ y', μ (x, y')) * (μ (x, y) / ∑ y', μ (x, y')) = μ (x, y) :=
        mul_div_cancel₀ _ hM.ne'
      calc (∑ y', μ (x, y')) * (-(μ (x, y) / ∑ y', μ (x, y')) *
            (log (μ (x, y)) - log (∑ y', μ (x, y'))))
          = -((∑ y', μ (x, y')) * (μ (x, y) / ∑ y', μ (x, y'))) *
            (log (μ (x, y)) - log (∑ y', μ (x, y'))) := by ring
        _ = μ (x, y) * (log (∑ y', μ (x, y')) - log (μ (x, y))) := by rw [e]; ring

theorem sum_half_add (a b : V → ℝ) :
    ∑ y, (a y + b y) / 2 = (∑ y, a y) / 2 + (∑ y, b y) / 2 := by
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => add_div _ _ _

theorem rowG_concave {a b : V → ℝ} (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    rowG a / 2 + rowG b / 2 ≤ rowG (fun y => (a y + b y) / 2) := by
  simp only [rowG]
  have hstep : ∀ y, phiL (a y) (∑ y', a y') / 2 + phiL (b y) (∑ y', b y') / 2 ≤
      phiL ((a y + b y) / 2) ((∑ y', a y') / 2 + (∑ y', b y') / 2) := by
    intro y
    have hay : a y ≤ ∑ y', a y' :=
      Finset.single_le_sum (fun y' _ => ha y') (Finset.mem_univ y)
    have hby : b y ≤ ∑ y', b y' :=
      Finset.single_le_sum (fun y' _ => hb y') (Finset.mem_univ y)
    rw [← phiL_half (ha y) hay, ← phiL_half (hb y) hby, add_div]
    have h1 := ha y
    have h2 := hb y
    exact phiL_add_le (by positivity) (by linarith) (by positivity) (by linarith)
  calc (∑ y, phiL (a y) (∑ y', a y')) / 2 + (∑ y, phiL (b y) (∑ y', b y')) / 2
      = ∑ y, (phiL (a y) (∑ y', a y') / 2 + phiL (b y) (∑ y', b y') / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ ∑ y, phiL ((a y + b y) / 2) ((∑ y', a y') / 2 + (∑ y', b y') / 2) :=
        Finset.sum_le_sum fun y _ => hstep y
    _ = ∑ y, phiL ((a y + b y) / 2) (∑ y', (a y' + b y') / 2) := by rw [sum_half_add]

theorem sum_mul_div_le {x : V → ℝ} (hx : ∀ y, 0 ≤ x y) {c : ℝ} (hc : 0 ≤ c) :
    ∑ y, x y * c / (∑ y', x y') ≤ c := by
  rcases (Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => hx y).eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [div_zero, Finset.sum_const_zero]
    exact hc
  · have e : ∑ y, x y * c / (∑ y', x y') = c := by
      rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ h0.ne']
    exact e.le

theorem rowG_mix_le {a b : V → ℝ} (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    rowG (fun y => (a y + b y) / 2) ≤
      rowG a / 2 + rowG b / 2 + ((∑ y, a y) / 2 + (∑ y, b y) / 2) := by
  simp only [rowG]
  have hA : ∀ y, a y / 2 ≤ (∑ y', a y') / 2 := fun y => by
    have := Finset.single_le_sum (fun y' (_ : y' ∈ Finset.univ) => ha y') (Finset.mem_univ y)
    linarith
  have hB : ∀ y, b y / 2 ≤ (∑ y', b y') / 2 := fun y => by
    have := Finset.single_le_sum (fun y' (_ : y' ∈ Finset.univ) => hb y') (Finset.mem_univ y)
    linarith
  have hstep : ∀ y, phiL ((a y + b y) / 2) ((∑ y', a y') / 2 + (∑ y', b y') / 2) ≤
      phiL (a y) (∑ y', a y') / 2 + phiL (b y) (∑ y', b y') / 2 +
        (a y / 2 * ((∑ y', b y') / 2) / ((∑ y', a y') / 2) +
          b y / 2 * ((∑ y', a y') / 2) / ((∑ y', b y') / 2)) := by
    intro y
    have h1 := ha y
    have h2 := hb y
    have hay : a y ≤ ∑ y', a y' :=
      Finset.single_le_sum (fun y' _ => ha y') (Finset.mem_univ y)
    have hby : b y ≤ ∑ y', b y' :=
      Finset.single_le_sum (fun y' _ => hb y') (Finset.mem_univ y)
    rw [← phiL_half h1 hay, ← phiL_half h2 hby, add_div]
    exact phiL_add_le_add (by positivity) (hA y) (by positivity) (hB y)
  have hsum1 : ∑ y, a y / 2 * ((∑ y', b y') / 2) / ((∑ y', a y') / 2) ≤ (∑ y', b y') / 2 := by
    have hcb : 0 ≤ (∑ y', b y') / 2 := by
      have := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => hb y
      linarith
    have e : (∑ y', a y') / 2 = ∑ y', a y' / 2 := Finset.sum_div _ _ _
    rw [e]
    exact sum_mul_div_le (fun y => by have := ha y; linarith) hcb
  have hsum2 : ∑ y, b y / 2 * ((∑ y', a y') / 2) / ((∑ y', b y') / 2) ≤ (∑ y', a y') / 2 := by
    have hca : 0 ≤ (∑ y', a y') / 2 := by
      have := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => ha y
      linarith
    have e : (∑ y', b y') / 2 = ∑ y', b y' / 2 := Finset.sum_div _ _ _
    rw [e]
    exact sum_mul_div_le (fun y => by have := hb y; linarith) hca
  calc ∑ y, phiL ((a y + b y) / 2) (∑ y', (a y' + b y') / 2)
      = ∑ y, phiL ((a y + b y) / 2) ((∑ y', a y') / 2 + (∑ y', b y') / 2) := by
        rw [sum_half_add]
    _ ≤ ∑ y, (phiL (a y) (∑ y', a y') / 2 + phiL (b y) (∑ y', b y') / 2 +
        (a y / 2 * ((∑ y', b y') / 2) / ((∑ y', a y') / 2) +
          b y / 2 * ((∑ y', a y') / 2) / ((∑ y', b y') / 2))) :=
        Finset.sum_le_sum fun y _ => hstep y
    _ = (∑ y, phiL (a y) (∑ y', a y')) / 2 + (∑ y, phiL (b y) (∑ y', b y')) / 2 +
        (∑ y, a y / 2 * ((∑ y', b y') / 2) / ((∑ y', a y') / 2) +
          ∑ y, b y / 2 * ((∑ y', a y') / 2) / ((∑ y', b y') / 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ _ := by linarith

end Rows

end

end B0039
