module

public import B0039.Info.EntropyMix
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace B0116

open Real

noncomputable section

section Gap

variable {ι : Type*}

def entropyGap (T : Finset ι) (u : ι → ℝ) : ℝ :=
  ∑ r ∈ T, negMulLog (u r) - negMulLog (∑ r ∈ T, u r)

theorem entropyGap_nonneg {T : Finset ι} {u : ι → ℝ} (hu : ∀ r ∈ T, 0 ≤ u r) :
    0 ≤ entropyGap T u := by
  unfold entropyGap
  linarith [B0039.negMulLog_sum_le T hu]

theorem entropyGap_mul (T : Finset ι) (c : ℝ) (u : ι → ℝ) :
    entropyGap T (fun r => c * u r) = c * entropyGap T u := by
  unfold entropyGap
  rw [← Finset.mul_sum, negMulLog_mul]
  simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem entropyGap_eq_mul_sum {T : Finset ι} {u : ι → ℝ} (hU : ∑ r ∈ T, u r ≠ 0) :
    entropyGap T u = (∑ r ∈ T, u r) * ∑ r ∈ T, negMulLog (u r / ∑ s ∈ T, u s) := by
  set U := ∑ r ∈ T, u r with hUdef
  have h : ∀ r, negMulLog (u r) = u r / U * negMulLog U + U * negMulLog (u r / U) := by
    intro r
    have e := negMulLog_mul U (u r / U)
    have e2 : U * (u r / U) = u r := by field_simp
    rw [e2] at e
    exact e
  unfold entropyGap
  simp only [h]
  rw [← hUdef, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, div_self hU, one_mul,
    ← Finset.mul_sum]
  ring

theorem entropyGap_eq_of_eq_zero {T : Finset ι} {u v : ι → ℝ} (hz : ∀ r ∈ T, u r = 0) :
    entropyGap T (fun r => u r + v r) = entropyGap T v := by
  unfold entropyGap
  rw [Finset.sum_congr rfl fun r hr => (by rw [hz r hr, zero_add] :
      negMulLog (u r + v r) = negMulLog (v r)),
    Finset.sum_congr rfl fun r hr => (by rw [hz r hr, zero_add] : u r + v r = v r)]

theorem entropyGap_zero_of {T : Finset ι} {u : ι → ℝ} (hz : ∀ r ∈ T, u r = 0) :
    entropyGap T u = 0 := by
  have h := entropyGap_eq_of_eq_zero (v := fun _ => (0 : ℝ)) hz
  simp only [add_zero] at h
  rw [h]
  simp [entropyGap]

theorem entropyGap_add_ge {T : Finset ι} {u v : ι → ℝ} (hu : ∀ r ∈ T, 0 ≤ u r)
    (hv : ∀ r ∈ T, 0 ≤ v r) :
    entropyGap T u + entropyGap T v ≤ entropyGap T (fun r => u r + v r) := by
  have hU0 : 0 ≤ ∑ r ∈ T, u r := Finset.sum_nonneg hu
  have hV0 : 0 ≤ ∑ r ∈ T, v r := Finset.sum_nonneg hv
  rcases hU0.eq_or_lt with hU | hU
  · have hz : ∀ r ∈ T, u r = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).1 hU.symm
    rw [entropyGap_zero_of hz, entropyGap_eq_of_eq_zero hz, zero_add]
  rcases hV0.eq_or_lt with hV | hV
  · have hz : ∀ r ∈ T, v r = 0 := (Finset.sum_eq_zero_iff_of_nonneg hv).1 hV.symm
    have e : (fun r => u r + v r) = fun r => v r + u r := funext fun r => add_comm _ _
    rw [entropyGap_zero_of hz, e, entropyGap_eq_of_eq_zero hz, add_zero]
  set U := ∑ r ∈ T, u r with hUdef
  set V := ∑ r ∈ T, v r with hVdef
  have hW : ∑ r ∈ T, (u r + v r) = U + V := Finset.sum_add_distrib
  have hUV : 0 < U + V := add_pos hU hV
  rw [entropyGap_eq_mul_sum hU.ne', entropyGap_eq_mul_sum hV.ne',
    entropyGap_eq_mul_sum (by rw [hW]; exact hUV.ne'), hW, ← hUdef, ← hVdef, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r hr => ?_
  have hc := concaveOn_negMulLog.2 (Set.mem_Ici.2 (div_nonneg (hu r hr) hU.le))
    (Set.mem_Ici.2 (div_nonneg (hv r hr) hV.le)) (div_nonneg hU.le hUV.le)
    (div_nonneg hV.le hUV.le) (by field_simp)
  have e : U / (U + V) * (u r / U) + V / (U + V) * (v r / V) = (u r + v r) / (U + V) := by
    field_simp
  simp only [smul_eq_mul, e] at hc
  have h2 := mul_le_mul_of_nonneg_left hc hUV.le
  have e2 : (U + V) * (U / (U + V) * negMulLog (u r / U) + V / (U + V) * negMulLog (v r / V)) =
      U * negMulLog (u r / U) + V * negMulLog (v r / V) := by
    field_simp
  linarith

theorem entropyGap_combo_ge {T : Finset ι} {u v : ι → ℝ} (hu : ∀ r ∈ T, 0 ≤ u r)
    (hv : ∀ r ∈ T, 0 ≤ v r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * entropyGap T u + b * entropyGap T v ≤ entropyGap T (fun r => a * u r + b * v r) := by
  rw [← entropyGap_mul, ← entropyGap_mul]
  exact entropyGap_add_ge (fun r hr => mul_nonneg ha (hu r hr)) fun r hr => mul_nonneg hb (hv r hr)

end Gap

end

end B0116
