module

public import B0126.LogRatio.Construction.Counting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import B0126.LogRatio.Ratio

@[expose] public section

namespace B0126.LogRatio

open B0073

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
      (3 + 88 / Real.log k) * Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hAD := earlyCount_add_degreeBound hp hk
  have hM := middleCount_le hp hk
  have hs4 := four_mul_le_baseOrder hp hk
  have hst := sq_mul_log_le_baseOrder (k := k) hp
  have hD3 : 2 * degreeBound p k + 3 ≤ 2 * k * baseOrder p k := by
    unfold degreeBound
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, baseOrder p (a + 1) = b + 1 := ⟨baseOrder p (a + 1) - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    nlinarith
  have hM2 : middleCount p k + 2 ≤ 2 * k * baseOrder p k := by omega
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
  have rM2 : (middleCount p k : ℝ) + 2 ≤ 2 * (k : ℝ) * (baseOrder p k : ℝ) := by
    exact_mod_cast hM2
  have rs4 : 4 * (k : ℝ) ≤ (baseOrder p k : ℝ) := by exact_mod_cast hs4
  have rst : (k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2) ≤ (baseOrder p k : ℝ) := by
    exact_mod_cast hst
  have rL : 2 * (pathLength k : ℝ) ≤ (k : ℝ) + 5 := by exact_mod_cast hL'
  have rq : (fieldOrder p k : ℝ) = (baseOrder p k : ℝ) * (baseOrder p k : ℝ) := by
    exact_mod_cast hqe
  have rMq : (middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ) = (fieldOrder p k : ℝ) := by
    exact_mod_cast hMq
  have rA1 : (1 : ℝ) ≤ (earlyCount p k : ℝ) := by exact_mod_cast hA1
  have hlogk := log_le_natLog_add_two k (by omega)
  have hF0 : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) := by positivity
  set q : ℝ := (fieldOrder p k : ℝ)
  set a : ℝ := (earlyCount p k : ℝ)
  set m : ℝ := (middleCount p k : ℝ)
  set l : ℝ := (pathLength k : ℝ)
  set s : ℝ := (baseOrder p k : ℝ)
  set h : ℝ := (fiberSize p k : ℝ)
  set κ : ℝ := (k : ℝ)
  have hl0 : 0 ≤ l := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hs0 : 0 < s := by linarith
  have hA : 0 ≤ a * (a - 1) := mul_nonneg (by linarith) (by linarith)
  have hratio := ratio_bound hκ rs4 rq rMq rM2 rL hl0
  have heps := epsilon_bound hκ hlogk hF0 rst
  have key : s * (q * q + 4 * m * a * l) ≤ s * ((4 + 88 / Real.log κ) * (a * (a - 1))) := by
    have := mul_le_mul_of_nonneg_right heps hA
    linarith
  have key' : q * q + 4 * m * a * l ≤ (4 + 88 / Real.log κ) * (a * (a - 1)) :=
    le_of_mul_le_mul_left key hs0
  have goal' : q * (q * h) - a * (a - 1) * h + m * (2 * h) * 2 * a * l ≤
      (3 + 88 / Real.log κ) * (a * (a - 1) * h) := by
    have e : q * (q * h) - a * (a - 1) * h + m * (2 * h) * 2 * a * l =
        (q * q + 4 * m * a * l) * h - a * (a - 1) * h := by ring
    have e2 : (3 + 88 / Real.log κ) * (a * (a - 1) * h) =
        (4 + 88 / Real.log κ) * (a * (a - 1)) * h - a * (a - 1) * h := by ring
    rw [e, e2]
    have := mul_le_mul_of_nonneg_right key' hh0
    linarith
  linarith

theorem fieldOrder_le (hk : 2 ≤ k) : fieldOrder p k ≤ (p * (k ^ 2 * (Nat.log 2 k + 2))) ^ 2 := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := baseOrder_lt hp hk
  rw [fieldOrder_eq, sq]
  exact Nat.mul_le_mul h.le h.le

omit [Fact p.Prime] in
theorem pow_four_le_fieldOrder (hp : 1 < p) : k ^ 4 ≤ fieldOrder p k := by
  have h := sq_mul_log_le_baseOrder (k := k) hp
  have h2 : k ^ 2 ≤ baseOrder p k := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h
  rw [fieldOrder_eq]
  have : k ^ 4 = k ^ 2 * k ^ 2 := by ring
  rw [this]
  exact Nat.mul_le_mul h2 h2

theorem card_vertex_pos (hk : 2 ≤ k) : 0 < Fintype.card (network p k).V := by
  have := pow_le_card_vertex (p := p) hk
  have : 0 < fieldOrder p k ^ k := by have := fieldOrder_pos (p := p) (k := k); positivity
  omega

theorem log_card_vertex_ge (hk : 2 ≤ k) :
    4 * (k * Real.log k) ≤ Real.log (Fintype.card (network p k).V) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h1 : ((k : ℝ) ^ 4) ^ k ≤ (Fintype.card (network p k).V : ℝ) := by
    have := (Nat.pow_le_pow_left (pow_four_le_fieldOrder (k := k) hp) k).trans
      (pow_le_card_vertex hk)
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

theorem log_card_vertex_le (hk : 2 ≤ k) :
    Real.log (Fintype.card (network p k).V) ≤ Real.log (10 * k) +
      (k + 2) * (2 * (Real.log p + (2 * Real.log k + Real.log ((Nat.log 2 k : ℝ) + 2)))) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hF0 : (0 : ℝ) < (Nat.log 2 k : ℝ) + 2 := by positivity
  have hY0 : (0 : ℝ) < p * ((k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2)) :=
    mul_pos hp0 (mul_pos (pow_pos hk0 2) hF0)
  have h1 : (Fintype.card (network p k).V : ℝ) ≤
      10 * k * (((p : ℝ) * ((k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2))) ^ 2) ^ (k + 2) := by
    have := (card_vertex_le (p := p) hk).trans
      (Nat.mul_le_mul_left (10 * k) (Nat.pow_le_pow_left (fieldOrder_le hk) (k + 2)))
    exact_mod_cast this
  have hV : (0 : ℝ) < Fintype.card (network p k).V := by exact_mod_cast card_vertex_pos hk
  calc Real.log (Fintype.card (network p k).V)
      ≤ Real.log (10 * k * (((p : ℝ) * ((k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2))) ^ 2) ^ (k + 2)) :=
        Real.log_le_log hV h1
    _ = Real.log (10 * k) +
        (k + 2) * (2 * (Real.log p + (2 * Real.log k + Real.log ((Nat.log 2 k : ℝ) + 2)))) := by
        rw [Real.log_mul (mul_pos (by norm_num) hk0).ne' (pow_pos (pow_pos hY0 2) _).ne',
          Real.log_pow, Real.log_pow, Real.log_mul hp0.ne' (mul_pos (pow_pos hk0 2) hF0).ne',
          Real.log_mul (pow_pos hk0 2).ne' hF0.ne', Real.log_pow]
        push_cast
        ring

end

end Construction

end B0126.LogRatio
