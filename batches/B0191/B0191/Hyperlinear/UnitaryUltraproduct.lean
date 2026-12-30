module

public import B0191.Hyperlinear.UnitaryModels
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {m : ℕ}

def unitaryDistance (u v : UnitaryMatrix m) : ℝ :=
  ‖matrixVector (u.val - v.val)‖

theorem unitaryDistance_symm (u v : UnitaryMatrix m) :
    unitaryDistance u v = unitaryDistance v u := by
  rw [unitaryDistance, unitaryDistance, matrixVector_sub, matrixVector_sub, norm_sub_rev]

theorem unitaryDistance_mul_left (w u v : UnitaryMatrix m) :
    unitaryDistance (w * u) (w * v) = unitaryDistance u v := by
  change ‖matrixVector (w.val * u.val - w.val * v.val)‖ = _
  rw [← mul_sub, matrixVector_mul_left_norm]
  rfl

theorem unitaryDistance_mul_right (w u v : UnitaryMatrix m) :
    unitaryDistance (u * w) (v * w) = unitaryDistance u v := by
  change ‖matrixVector (u.val * w.val - v.val * w.val)‖ = _
  rw [← sub_mul, matrixVector_mul_right_norm]
  rfl

theorem unitaryDistance_triangle (u v w : UnitaryMatrix m) :
    unitaryDistance u w ≤ unitaryDistance u v + unitaryDistance v w := by
  simp only [unitaryDistance, matrixVector_sub]
  simpa only [dist_eq_norm] using
    dist_triangle (matrixVector u.val) (matrixVector v.val) (matrixVector w.val)

abbrev UnitarySequence (d : ℕ → ℕ) := ∀ n, UnitaryMatrix (d n)

def unitaryNullSubgroup (d : ℕ → ℕ) : Subgroup (UnitarySequence d) where
  carrier := {u | Tendsto (fun n => unitaryDistance (u n) 1) (hyperfilter ℕ) (𝓝 0)}
  one_mem' := by
    have he (n) : unitaryDistance (1 : UnitaryMatrix (d n)) 1 = 0 := by
      rw [unitaryDistance, matrixVector_sub, sub_self, norm_zero]
    change Tendsto (fun n => unitaryDistance (1 : UnitaryMatrix (d n)) 1)
      (hyperfilter ℕ) (𝓝 0)
    simp only [he]
    exact tendsto_const_nhds
  inv_mem' := by
    intro x hx
    refine Tendsto.congr (fun n => ?_) hx
    change unitaryDistance (x n) 1 = unitaryDistance (x n)⁻¹ 1
    rw [← unitaryDistance_mul_left (x n) (x n)⁻¹, mul_inv_cancel, mul_one,
      unitaryDistance_symm]
  mul_mem' := by
    intro x y hx hy
    change Tendsto (fun n => unitaryDistance (x n) 1) _ _ at hx
    change Tendsto (fun n => unitaryDistance (y n) 1) _ _ at hy
    have hh := hy.add hx
    rw [add_zero] at hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
    change unitaryDistance (x n * y n) 1 ≤ unitaryDistance (y n) 1 + unitaryDistance (x n) 1
    have ht := unitaryDistance_triangle (x n * y n) (x n * 1) 1
    rwa [unitaryDistance_mul_left, mul_one] at ht

instance (d : ℕ → ℕ) : (unitaryNullSubgroup d).Normal where
  conj_mem x hx y := by
    refine Tendsto.congr (fun n => ?_) hx
    change unitaryDistance (x n) 1 = unitaryDistance (y n * x n * (y n)⁻¹) 1
    rw [← unitaryDistance_mul_right (y n) (y n * x n * (y n)⁻¹), inv_mul_cancel_right,
      one_mul, ← unitaryDistance_mul_left (y n) (x n), mul_one]

abbrev UnitaryUltraproduct (d : ℕ → ℕ) := UnitarySequence d ⧸ unitaryNullSubgroup d

def unitaryClass {d : ℕ → ℕ} : UnitarySequence d →* UnitaryUltraproduct d :=
  QuotientGroup.mk' _

theorem unitaryClass_eq_iff {d : ℕ → ℕ} (u v : UnitarySequence d) :
    unitaryClass u = unitaryClass v ↔
      Tendsto (fun n => unitaryDistance (u n) (v n)) (hyperfilter ℕ) (𝓝 0) := by
  change (u : UnitaryUltraproduct d) = ↑v ↔ _
  rw [QuotientGroup.eq]
  change Tendsto (fun n => unitaryDistance ((u n)⁻¹ * v n) 1) _ _ ↔ _
  have he (n) : unitaryDistance ((u n)⁻¹ * v n) 1 = unitaryDistance (u n) (v n) := by
    rw [← unitaryDistance_mul_left (u n) ((u n)⁻¹ * v n), mul_inv_cancel_left,
      mul_one, unitaryDistance_symm]
  simp only [he]

variable {G : Type} [Group G]

def UnitaryModel.toMonoidHom (U : UnitaryModel G) : G →* UnitaryUltraproduct U.size where
  toFun g := unitaryClass (fun n => U.unitary n g)
  map_one' := by
    have h : (fun n => U.unitary n 1) = (1 : UnitarySequence U.size) :=
      funext U.identity
    rw [h, map_one]
  map_mul' x y := by
    rw [← map_mul, unitaryClass_eq_iff]
    exact U.multiplicative x y

end

end B0191
