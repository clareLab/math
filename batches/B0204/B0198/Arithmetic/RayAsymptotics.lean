module

public import B0198.Arithmetic.SquarefreeLimit
public import B0198.Arithmetic.RayFibers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace B0198.Arithmetic

open Filter
open scoped Topology

theorem limit_of_power_saving {f : ℝ → ℝ} {a C δ : ℝ} (hd : 0 < δ)
    (h : ∀ Y : ℝ, 1 ≤ Y → |f Y - a * Y| ≤ C * Y ^ (1 - δ)) :
    Tendsto (fun Y => f Y / Y) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := (tendsto_rpow_neg_atTop hd).const_mul C
  rw [mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hy
  have hp := one_pos.trans_le hy
  rw [Real.norm_eq_abs, div_sub' hp.ne', abs_div, abs_of_pos hp, mul_comm Y a]
  refine (div_le_div_of_nonneg_right (h Y hy) hp.le).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub_one hp.ne', sub_right_comm, sub_self, zero_sub]

universe u

theorem rayClassCount_of_power_saving
    (h : ∀ (K : Type u) [Field K] [NumberField K] (m : IntegralIdeal K),
      ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ J : IntegralIdeal K, IsCoprime J.val m.val →
        ∀ Y : ℝ, 1 ≤ Y → |rayCount m J (fun _ => True) Y - κ * Y| ≤
          C * Y ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) :
    Statements.RayClassCount.{u} := by
  intro K _ _ m
  obtain ⟨κ, C, hk, hc, hl⟩ := h K m
  have hd : 0 < 1 / (Module.finrank ℚ K : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  obtain ⟨d, hd, he⟩ := rayCount_squarefree_limit (m := m) hk
    (fun J hj => limit_of_power_saving hd (hl J hj))
  exact ⟨κ, d, C, hk, hd, hc, fun J hj => ⟨hl J hj, he J hj⟩⟩

theorem localMass_of_ray_limit
    (h : ∀ (K : Type u) [Field K] [NumberField K] (m : IntegralIdeal K),
      ∃ κ : ℝ, 0 < κ ∧ ∀ I : IntegralIdeal K, IsCoprime I.val m.val →
        Tendsto (fun Y => rayCount m I (fun _ => True) Y / Y) atTop (𝓝 κ)) :
    Statements.LocalMass.{u} := by
  intro K _ _
  refine ⟨finiteDiscriminantSublevels K, fun S => ⟨finiteLocalClasses K S, ?_⟩⟩
  intro Ω hΩ
  refine localMass_of_ideal_limit ?_ Ω hΩ
  intro T hT _
  obtain ⟨κ, hk, hl⟩ := h K (finiteModulus T)
  obtain ⟨c, hc, he⟩ := rayCount_squarefree_limit hk hl
  exact idealsWithLocalClass_limit hT hc he

end B0198.Arithmetic
