module

public import B0073.Statements.Main

@[expose] public section

namespace B0073

open Finset

namespace Network

variable (N : Network)

theorem sum_mul_netOutflow (f : N.E → Bool → ℝ) (φ : N.V → ℝ) :
    ∑ v, φ v * N.netOutflow f v =
      ∑ e, (f e true - f e false) * (φ (N.ends e).1 - φ (N.ends e).2) := by
  unfold netOutflow
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h : ∀ v, φ v * ((f e true - f e false) *
      ((if (N.ends e).1 = v then 1 else 0) - (if (N.ends e).2 = v then 1 else 0))) =
      (f e true - f e false) * (if (N.ends e).1 = v then φ v else 0) -
        (f e true - f e false) * (if (N.ends e).2 = v then φ v else 0) := by
    intro v
    split_ifs <;> ring
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq, sum_ite_eq]
  simp only [mem_univ, ↓reduceIte]
  ring

theorem flow_le_of_potential {r : ℝ} {f : N.S → N.E → Bool → ℝ}
    (hf : N.IsMulticommodityFlow r f) (ℓ : N.E → ℝ) (φ : N.S → N.V → ℝ)
    (hφ : ∀ i e, |φ i (N.ends e).1 - φ i (N.ends e).2| ≤ ℓ e) (i : N.S) :
    r * (φ i (N.snk i) - φ i (N.src i)) ≤ ∑ e, (f i e true + f i e false) * ℓ e := by
  have h1 : ∑ v, φ i v * N.netOutflow (f i) v = r * (φ i (N.src i) - φ i (N.snk i)) := by
    simp_rw [hf.2.2 i]
    simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  rw [sum_mul_netOutflow] at h1
  have h2 : ∀ e, -((f i e true + f i e false) * ℓ e) ≤
      (f i e true - f i e false) * (φ i (N.ends e).1 - φ i (N.ends e).2) := by
    intro e
    have ha := hf.1 i e true
    have hb := hf.1 i e false
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hφ i e)
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ ℓ e + (φ i (N.ends e).1 - φ i (N.ends e).2)),
      mul_nonneg hb (by linarith : 0 ≤ ℓ e - (φ i (N.ends e).1 - φ i (N.ends e).2))]
  have h3 := sum_le_sum fun e (_ : e ∈ univ) => h2 e
  rw [sum_neg_distrib, h1] at h3
  linarith

theorem flow_weak_duality_of_nonneg {r : ℝ} {f : N.S → N.E → Bool → ℝ}
    (hf : N.IsMulticommodityFlow r f) (ℓ : N.E → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e) (φ : N.S → N.V → ℝ)
    (hφ : ∀ i e, |φ i (N.ends e).1 - φ i (N.ends e).2| ≤ ℓ e) :
    r * ∑ i, (φ i (N.snk i) - φ i (N.src i)) ≤ ∑ e, ℓ e * N.cap e := by
  calc r * ∑ i, (φ i (N.snk i) - φ i (N.src i))
      = ∑ i, r * (φ i (N.snk i) - φ i (N.src i)) := mul_sum _ _ _
    _ ≤ ∑ i, ∑ e, (f i e true + f i e false) * ℓ e :=
        sum_le_sum fun i _ => N.flow_le_of_potential hf ℓ φ hφ i
    _ = ∑ e, (∑ i, (f i e true + f i e false)) * ℓ e := by
        rw [sum_comm]
        simp_rw [sum_mul]
    _ ≤ ∑ e, ℓ e * N.cap e := sum_le_sum fun e _ => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hf.2.1 e) (hℓ e)

end Network

end B0073
