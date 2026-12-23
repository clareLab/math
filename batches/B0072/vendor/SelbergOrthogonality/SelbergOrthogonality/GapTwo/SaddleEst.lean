module

public import SelbergOrthogonality.GapTwo.SaddleScale
public import SelbergOrthogonality.GapTwo.Smooth

@[expose] public section

noncomputable section
open Real Complex Filter Asymptotics
open scoped Topology

namespace Selberg.GapTwo

variable {d q : ℝ} {f : Phase}

theorem bc_lead_close (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∀ τ > 0, ∀ᶠ ξ in atTop, |bc d q f ξ f.lexp - 1 / (d * f.lexp)| ≤ τ ∧
      ∀ e ∈ f.low, |bc d q f ξ e| ≤ τ := by
  intro τ hτ
  have hκ := hf.lexp_pos
  set S := ∑ e ∈ f.low, e
  have hS : 0 ≤ S := Finset.sum_nonneg fun e he => (hf.mem_low he).1.le
  set τ' := min τ (τ * f.lexp / (S + 1))
  have hτ' : 0 < τ' := lt_min hτ (by positivity)
  have hall : ∀ᶠ ξ in atTop, ∀ e ∈ f.low, |bc d q f ξ e| ≤ τ' :=
    (Finset.eventually_all _).mpr fun e he => bc_low_tendsto hq hd hf he τ' hτ'
  filter_upwards [hall, crit_sum hq hd hf] with ξ hb hc
  refine ⟨?_, fun e he => (hb e he).trans (min_le_left _ _)⟩
  obtain ⟨hsum, -⟩ := hc
  rw [Phase.sum_split hf.lexp_mem] at hsum
  have hd0 : d ≠ 0 := by linarith
  have h2 : d * f.lexp * bc d q f ξ f.lexp + d * ∑ e ∈ f.low, e * bc d q f ξ e = 1 := by
    have := congrArg (fun x => d * x) hsum
    rw [mul_add, ← mul_assoc] at this
    rw [this]
    field_simp
  have hk : bc d q f ξ f.lexp - 1 / (d * f.lexp) =
      -(∑ e ∈ f.low, e * bc d q f ξ e) / f.lexp := by
    field_simp
    linarith
  rw [hk, abs_div, abs_neg, abs_of_pos hκ, div_le_iff₀ hκ]
  calc |∑ e ∈ f.low, e * bc d q f ξ e| ≤ ∑ e ∈ f.low, e * |bc d q f ξ e| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun e he => ?_
        rw [abs_mul, abs_of_pos (hf.mem_low he).1]
    _ ≤ ∑ e ∈ f.low, e * τ' := by
        gcongr with e he
        · exact (hf.mem_low he).1.le
        · exact hb e he
    _ = S * τ' := by rw [← Finset.sum_mul]
    _ ≤ (S + 1) * (τ * f.lexp / (S + 1)) := by
        gcongr
        · linarith
        · exact min_le_right _ _
    _ = τ * f.lexp := by field_simp

theorem bc_eq_unscaled (hd : 1 < d) (hf : f.Good d) {ξ : ℝ} (hξ : 0 < ξ)
    (hx : 0 < critPt d q f ξ) (_hq : 0 < q) (e : ℝ) :
    bc d q f ξ e = 2 * π * f e * q ^ e * critPt d q f ξ ^ (e - 1 / d) * ξ ^ (-e) := by
  have hdk : 1 < d * f.lexp := hf.2.1
  have hk : 0 < d * f.lexp - 1 := by linarith
  set x := critPt d q f ξ
  set ε := epsX d f ξ
  have hε : 0 < ε := epsX_pos hξ
  have hεξ : ε ^ (d * f.lexp - 1) = ξ ^ (-(1 : ℝ)) := by
    unfold ε epsX
    rw [← Real.rpow_mul hξ.le]
    congr 1
    field_simp
  unfold bc ycr
  rw [Real.mul_rpow hx.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
  have : ε ^ (f.lexp - e) * ε ^ (d * f.lexp * (e - 1 / d)) = ξ ^ (-e) := by
    rw [← Real.rpow_add hε, show f.lexp - e + d * f.lexp * (e - 1 / d) = (d * f.lexp - 1) * e by
      field_simp; ring, Real.rpow_mul hε.le, hεξ, ← Real.rpow_mul hξ.le]
    ring_nf
  calc 2 * π * f e * q ^ e * ε ^ (f.lexp - e) * (x ^ (e - 1 / d) * ε ^ (d * f.lexp * (e - 1 / d)))
      = 2 * π * f e * q ^ e * x ^ (e - 1 / d) *
          (ε ^ (f.lexp - e) * ε ^ (d * f.lexp * (e - 1 / d))) := by ring
    _ = _ := by rw [this]

end Selberg.GapTwo
