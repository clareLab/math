module

public import B0198.Arithmetic.RayCoefficient
public import B0198.Arithmetic.RayAsymptotics

@[expose] public section

namespace B0198.Arithmetic

open NumberField NumberField.Units Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K]

noncomputable def rayCoefficient (m : IntegralIdeal K) : ℝ :=
  Nat.card (UnitResidue m) * sectorCoefficient m / torsionOrder K

theorem rayCoefficient_pos (m : IntegralIdeal K) : 0 < rayCoefficient m := by
  have := unitResidue_finite m
  have : Nonempty (UnitResidue m) := ⟨⟨_, 1, rfl⟩⟩
  exact div_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (sectorCoefficient_pos m))
    (Nat.cast_pos.mpr (torsionOrder_pos K))

theorem rayCount_limit (m J : IntegralIdeal K) (hj : IsCoprime J.val m.val) :
    Tendsto (fun Y => rayCount m J (fun _ => True) Y / Y) atTop (𝓝 (rayCoefficient m)) := by
  have := unitResidue_finite m
  let _ := Fintype.ofFinite (UnitResidue m)
  obtain ⟨L, hl, he⟩ := exists_inverse_class hj
  obtain ⟨w, _, hw⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp
    (eq_inv_iff_mul_eq_one.mpr he)
  have ht := tendsto_finsetSum Finset.univ fun u : UnitResidue m =>
    fun _ => raySector_limit L w u
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at ht
  rw [rayCoefficient, Nat.card_eq_fintype_card]
  apply (ht.div_const (torsionOrder K : ℝ)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hy
  rw [← Finset.sum_div, ← rayCount_eq_sum hj hl hw hy, div_right_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K))]

theorem squarefree_rayCount_limit (m : IntegralIdeal K) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : IntegralIdeal K, IsCoprime J.val m.val →
      Tendsto (fun Y => rayCount m J (fun I => Squarefree I.val) Y / Y) atTop (𝓝 c) :=
  rayCount_squarefree_limit (rayCoefficient_pos m) (rayCount_limit m)

theorem localMass : Statements.LocalMass :=
  localMass_of_ray_limit fun _ _ _ m => ⟨_, rayCoefficient_pos m, rayCount_limit m⟩

end B0198.Arithmetic
