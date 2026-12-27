module

public import B0073.Construction.Counting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem pow_le_fiberSize (hk : 2 ≤ k) : fieldOrder p k ^ (k - 1) ≤ fiberSize p k := by
  have h0 : 0 < fieldOrder p k := fieldOrder_pos
  let φ : (Fin (k - 1) → codingField p k) → RightFiber p k ⟨0, h0⟩ := fun z =>
    ⟨⟨fun i => if h0 : (i : ℕ) = 0 then label p k ⟨0, fieldOrder_pos⟩
      else if h1 : (i : ℕ) = 1 then 0 else z ⟨i - 2, by have := i.isLt; omega⟩,
      by simp [coordinate]⟩, by
        show (label p k).symm (coordinate _ 0) = _
        simp [coordinate]⟩
  have hφ : Function.Injective φ := by
    intro z z' h
    funext j
    have := congrArg (fun x : RightFiber p k ⟨0, h0⟩ => x.1.1 ⟨j.val + 2, by omega⟩) h
    simpa [φ] using this
  have := Fintype.card_le_of_injective φ hφ
  rwa [Fintype.card_fun, Fintype.card_fin, card_codingField] at this

theorem card_vertex (hk : 2 ≤ k) : Fintype.card (network p k).V =
    2 * (fieldOrder p k * fiberSize p k) + 1 + Fintype.card (PathIndex p k) * (pathLength k - 1) +
      Fintype.card (Demand p k) * 2 := by
  show Fintype.card (Vertex p k) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, card_leftVertex hk,
    Fintype.card_unit, Fintype.card_prod (PathIndex p k), Fintype.card_fin,
    Fintype.card_prod (Demand p k), Fintype.card_bool]
  rw [show Fintype.card (RightVertex p k) = fieldOrder p k * fiberSize p k by
    rw [← Fintype.card_congr
        (Equiv.sigmaFiberEquiv fun r : RightVertex p k => colorIndex p k (.inr r)),
      Fintype.card_sigma]
    simp only [fun j => card_rightFiber hk j]
    simp]
  ring

theorem pow_le_card_vertex (hk : 2 ≤ k) : fieldOrder p k ^ k ≤ Fintype.card (network p k).V := by
  rw [card_vertex hk]
  have h := pow_le_fiberSize (p := p) hk
  have : fieldOrder p k ^ k = fieldOrder p k * fieldOrder p k ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [this]
  nlinarith [Nat.mul_le_mul_left (fieldOrder p k) h]

theorem fiberSize_le (hk : 2 ≤ k) : fiberSize p k ≤ fieldOrder p k ^ k := by
  have h1 := card_leftVertex (p := p) hk
  have h2 : Fintype.card (LeftVertex p k) ≤ fieldOrder p k ^ (k + 1) := by
    have := Fintype.card_subtype_le fun l : Fin (k + 1) → codingField p k =>
      coordinate l 1 = coordinate l 2
    rwa [Fintype.card_fun, Fintype.card_fin, card_codingField] at this
  rw [h1, pow_succ'] at h2
  exact Nat.le_of_mul_le_mul_left h2 fieldOrder_pos

theorem card_vertex_le (hk : 2 ≤ k) :
    Fintype.card (network p k).V ≤ 10 * k * fieldOrder p k ^ (k + 2) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [card_vertex hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have hh := fiberSize_le (p := p) hk
  have hq := sixtyfour_le_fieldOrder hp hk
  have hA : earlyCount p k ≤ fieldOrder p k := by
    have := earlyCount_add_degreeBound hp hk; omega
  have hM : middleCount p k ≤ fieldOrder p k := by unfold middleCount lateStart; omega
  have hL : pathLength k - 1 ≤ k + 2 := by unfold pathLength; omega
  set q := fieldOrder p k
  set h := fiberSize p k
  have hq2 : q ^ (k + 2) = q * q * q ^ k := by ring
  rw [hq2]
  have e1 : h ≤ q ^ k := hh
  have e2 : middleCount p k * (2 * h) * 2 * earlyCount p k ≤ 4 * (q * q * q ^ k) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hM hA) e1
    nlinarith
  have e3 : earlyCount p k * (earlyCount p k - 1) * h ≤ q * q * q ^ k :=
    Nat.mul_le_mul (Nat.mul_le_mul hA ((Nat.sub_le _ 1).trans hA)) e1
  have e4 : 2 * (q * h) + 1 ≤ q * q * q ^ k := by
    have h1 : 1 ≤ q ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 := Nat.mul_le_mul_left q e1
    have h3 : 64 * (q * q ^ k) ≤ q * (q * q ^ k) := Nat.mul_le_mul_right _ hq
    nlinarith
  have e5 := Nat.mul_le_mul e2 hL
  have e6 : (4 * k + 11) * (q * q * q ^ k) ≤ 10 * k * (q * q * q ^ k) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem card_coreEdge_le_mul_card_demand (hk : 2 ≤ k) :
    ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) ≤
      (3 + 1152 / k) * Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hAD := earlyCount_add_degreeBound hp hk
  have hM := middleCount_le hp hk
  have hDs := degreeBound_add_one_le hp hk
  have hs := cube_le_baseOrder (k := k) hp
  have hL := le_two_mul_pathLength (k := k)
  have hL' : 2 * pathLength k ≤ k + 5 := by unfold pathLength; omega
  have hqe := fieldOrder_eq (p := p) (k := k)
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    unfold middleCount lateStart; omega
  have hA1 : 1 ≤ earlyCount p k := by omega
  have hdel : earlyCount p k * (earlyCount p k - 1) * fiberSize p k ≤
      fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  push_cast [Nat.cast_sub hdel, Nat.cast_sub hA1]
  have hκ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have r8 : (fieldOrder p k : ℝ) + 8 ≤ 8 * (earlyCount p k : ℝ) := by exact_mod_cast h8
  have rM : (middleCount p k : ℝ) ≤ 2 * (degreeBound p k : ℝ) + 1 := by exact_mod_cast hM
  have rDs : (degreeBound p k : ℝ) + 1 ≤ (k : ℝ) * (baseOrder p k : ℝ) := by exact_mod_cast hDs
  have rs : (k : ℝ) ^ 3 ≤ (baseOrder p k : ℝ) := by exact_mod_cast hs
  have rL : 2 * (pathLength k : ℝ) ≤ (k : ℝ) + 5 := by exact_mod_cast hL'
  have rq : (fieldOrder p k : ℝ) = (baseOrder p k : ℝ) * (baseOrder p k : ℝ) := by
    exact_mod_cast hqe
  have rMq : (middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ) = (fieldOrder p k : ℝ) := by
    exact_mod_cast hMq
  set q : ℝ := (fieldOrder p k : ℝ)
  set a : ℝ := (earlyCount p k : ℝ)
  set m : ℝ := (middleCount p k : ℝ)
  set l : ℝ := (pathLength k : ℝ)
  set d : ℝ := (degreeBound p k : ℝ)
  set s : ℝ := (baseOrder p k : ℝ)
  set h : ℝ := (fiberSize p k : ℝ)
  set κ : ℝ := (k : ℝ)
  have hm0 : 0 ≤ m := by positivity
  have hl0 : 0 ≤ l := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hq0 : 0 ≤ q := by positivity
  have S1 : q * q + 4 * m * a * l ≤ 4 * (a * (a - 1)) + 2 * q * (m + 1) * (l + 1) := by
    have e : q * q = 4 * (a * (a - 1)) + m * (q + 2 * a) + 4 * a := by
      rw [← rMq]; ring
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * a ≤ q by linarith) hm0,
      mul_le_mul_of_nonneg_left (show 2 * a ≤ q by linarith) (mul_nonneg hm0 hl0),
      mul_nonneg hq0 hl0]
  have S5 : m + 1 ≤ 2 * κ * s := by linarith
  have S6 : l + 1 ≤ 3 * κ := by linarith
  have S7 : κ * (2 * q * (m + 1) * (l + 1)) ≤ 12 * (q * q) := by
    have h1 : (m + 1) * (l + 1) ≤ (2 * κ * s) * (3 * κ) :=
      mul_le_mul S5 S6 (by linarith) (by positivity)
    have h2 : κ * (2 * q * ((2 * κ * s) * (3 * κ))) = 12 * (κ ^ 3 * s * q) := by ring
    have h3 : κ ^ 3 * s * q ≤ s * s * q := by
      have := mul_le_mul_of_nonneg_right rs (mul_nonneg hs0 hq0)
      nlinarith
    calc κ * (2 * q * (m + 1) * (l + 1)) = κ * (2 * q * ((m + 1) * (l + 1))) := by ring
      _ ≤ κ * (2 * q * ((2 * κ * s) * (3 * κ))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 12 * (κ ^ 3 * s * q) := h2
      _ ≤ 12 * (s * s * q) := by linarith
      _ = 12 * (q * q) := by rw [rq]
  have S8 : q * q ≤ 64 * (a * (a - 1)) := by
    have h1 : q ≤ 8 * (a - 1) := by linarith
    have h2 : q ≤ 8 * a := by linarith
    nlinarith [mul_le_mul h2 h1 hq0 (by linarith)]
  have key : κ * (q * q + 4 * m * a * l) ≤ (4 * κ + 1152) * (a * (a - 1)) := by
    have := mul_le_mul_of_nonneg_left S1 (show (0 : ℝ) ≤ κ by linarith)
    nlinarith
  have hpos : 0 < κ := by linarith
  have goal' : q * (q * h) - a * (a - 1) * h + m * (2 * h) * 2 * a * l ≤
      (3 + 1152 / κ) * (a * (a - 1) * h) := by
    have e : (3 + 1152 / κ) * (a * (a - 1) * h) =
        ((4 * κ + 1152) * (a * (a - 1))) / κ * h - a * (a - 1) * h := by
      field_simp
      ring
    rw [e]
    have : q * (q * h) + m * (2 * h) * 2 * a * l = (q * q + 4 * m * a * l) * h := by ring
    have hdiv : q * q + 4 * m * a * l ≤ ((4 * κ + 1152) * (a * (a - 1))) / κ := by
      rw [le_div_iff₀ hpos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv hh0]
  linarith

theorem fieldOrder_le (hk : 2 ≤ k) : fieldOrder p k ≤ p ^ 2 * k ^ 6 := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := baseOrder_lt hp hk
  rw [fieldOrder_eq]
  have : p ^ 2 * k ^ 6 = (p * k ^ 3) * (p * k ^ 3) := by ring
  rw [this]
  exact Nat.mul_le_mul h.le h.le

omit [Fact p.Prime] in
theorem le_fieldOrder (hp : 1 < p) : k ^ 6 ≤ fieldOrder p k := by
  have h := cube_le_baseOrder (k := k) hp
  rw [fieldOrder_eq]
  have : k ^ 6 = k ^ 3 * k ^ 3 := by ring
  rw [this]
  exact Nat.mul_le_mul h h

theorem log_card_vertex_ge (hk : 2 ≤ k) :
    6 * (k * Real.log k) ≤ Real.log (Fintype.card (network p k).V) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h1 : ((k : ℝ) ^ 6) ^ k ≤ (Fintype.card (network p k).V : ℝ) := by
    have := (Nat.pow_le_pow_left (le_fieldOrder (k := k) hp) k).trans (pow_le_card_vertex hk)
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by positivity
  have := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

theorem log_card_vertex_le (hk : 2 ≤ k) :
    Real.log (Fintype.card (network p k).V) ≤
      (15 + 4 * Real.log p / Real.log 2) * (k * Real.log k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h1 : (Fintype.card (network p k).V : ℝ) ≤
      10 * k * ((p : ℝ) ^ 2 * (k : ℝ) ^ 6) ^ (k + 2) := by
    have := (card_vertex_le (p := p) hk).trans
      (Nat.mul_le_mul_left (10 * k) (Nat.pow_le_pow_left (fieldOrder_le hk) (k + 2)))
    exact_mod_cast this
  have hV : (0 : ℝ) < Fintype.card (network p k).V := by
    have := pow_le_card_vertex (p := p) hk
    have : 0 < fieldOrder p k ^ k := by have := fieldOrder_pos (p := p) (k := k); positivity
    exact_mod_cast (by omega : 0 < Fintype.card (network p k).V)
  have hk0 : (0 : ℝ) < k := by positivity
  have hp0 : (0 : ℝ) < p := by positivity
  have h2 := Real.log_le_log hV h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.le)
  have hκ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog10 : Real.log 10 ≤ 2 * (k * Real.log k) := by
    have : Real.log 10 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    nlinarith
  have hlogk : Real.log k ≤ k * Real.log k := by nlinarith
  have hp' : (k + 2 : ℝ) * (2 * Real.log p) ≤ 4 * Real.log p / Real.log 2 * (k * Real.log k) := by
    have e : 4 * Real.log p / Real.log 2 * (k * Real.log k) =
        4 * k * Real.log p * (Real.log k / Real.log 2) := by ring
    rw [e]
    have : 1 ≤ Real.log k / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * k) hlp)
      (by linarith : (0 : ℝ) ≤ Real.log k / Real.log 2 - 1)]
  have hk' : (k + 2 : ℝ) * (6 * Real.log k) ≤ 12 * (k * Real.log k) := by nlinarith
  push_cast at h2
  nlinarith

end

end Construction

end B0073
