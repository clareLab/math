module

public import B0193.Statements.Main

public section

namespace B0193

theorem plane_reduction : Statements.PlaneReduction := by
  intro p hp m _ _ f
  let t := fun x : PadicInt p => Multiplicative.ofAdd (PadicInt.toZModPow m x)
  have ht : Continuous t := by
    apply continuous_def.mpr
    intro s _
    apply Metric.isOpen_iff.mpr
    intro x hx
    have hr : 0 < (p : ℝ) ^ (-m : ℤ) := zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
    refine ⟨_, hr, ?_⟩
    intro y hy
    have h : dist y x ≤ (p : ℝ) ^ (-m : ℤ) := (Metric.mem_ball.mp hy).le
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero] at h
    change t y ∈ s
    rw [show t y = t x from congrArg Multiplicative.ofAdd h]
    exact hx
  refine ⟨continuous_fst.prodMk (ht.comp continuous_snd), ?_, ?_⟩
  · rintro ⟨x, y⟩
    refine ⟨(x, .ofAdd (y.toAdd.val : PadicInt p)), Prod.ext rfl ?_⟩
    change Multiplicative.ofAdd (PadicInt.toZModPow m (y.toAdd.val : PadicInt p)) = y
    rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · intro x
    rw [MonoidHom.mem_ker, Prod.ext_iff, ← Ideal.mem_span_singleton,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    rfl

end B0193
